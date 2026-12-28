"""One serial writer, append-only ref history, no mutable head cache."""
from contextlib import contextmanager
from pathlib import Path
import re
import sqlite3
import struct

from .kernel import Batch
from .objects import KINDS, Damage, Objects, address, encode, valid_id


class Conflict(Exception):
    pass


def check_ref(ref):
    if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._/-]{0,127}", ref):
        raise ValueError(f"invalid ref {ref!r}")


@contextmanager
def repository(path, *, create=False):
    mode = "rwc" if create else "rw"
    url = Path(path).resolve().as_uri() + "?mode=" + mode
    db = sqlite3.connect(url, uri=True, isolation_level=None, timeout=120)
    try:
        db.execute("PRAGMA synchronous=EXTRA")
        if db.execute("PRAGMA journal_mode").fetchone() != ("delete",):
            raise Damage("expected SQLite rollback journal")
        repo = Repository(db)
        if create:
            repo.genesis = repo.initialize()
        if db.execute("PRAGMA application_id").fetchone() != (0x54494702,):
            raise Damage("unknown repository format")
        yield repo
    finally:
        db.close()


class Repository:
    def __init__(self, db):
        self.db = db
        self.objects = Objects(db)

    def initialize(self):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            if self.db.execute("SELECT 1 FROM sqlite_schema").fetchone():
                raise ValueError("database is not empty")
            self.db.execute("PRAGMA application_id=0x54494702")
            self.objects.create()
            self.db.execute("""CREATE TABLE events(
                seq INTEGER PRIMARY KEY, ref TEXT NOT NULL, expected TEXT,
                tip TEXT NOT NULL, seal TEXT NOT NULL) STRICT""")
            self.db.execute("CREATE INDEX by_ref ON events(ref,seq)")
            self.db.execute("CREATE INDEX by_tip ON events(tip)")
            self.db.execute("""CREATE TABLE tail(
                singleton INTEGER PRIMARY KEY CHECK(singleton=1),
                seq INTEGER NOT NULL, seal TEXT) STRICT""")
            self.db.execute("INSERT INTO tail VALUES(1,0,NULL)")
            root = self.objects.edit([], {})
            self.append("main", None, root)
        return root

    def head(self, ref):
        check_ref(ref)
        row = self.db.execute(
            "SELECT tip FROM events WHERE ref=? ORDER BY seq DESC LIMIT 1", (ref,)
        ).fetchone()
        return row[0] if row else None

    def _seen(self, oid):
        row = self.db.execute("SELECT tip FROM events WHERE tip=? LIMIT 1", (oid,)).fetchone()
        return row[0] if row else None

    def _entry(self, b, prior, seq, ref, expected, tip, seal):
        check_ref(ref)
        target = self.objects.lookup(tip)
        kind = KINDS.get(target[0], 0) if target else 0
        parents, tree = self.objects.snapshot(tip) if kind == 3 else ([], {})
        first, second = (parents + [None, None])[:2]
        digest = address("event", encode([prior, ref, expected, tip]))
        b.words(b.token(ref), b.token(expected), b.token(tip),
                kind, b.token(first), b.token(second), len(tree),
                seq, b.token(prior), b.token(seal), b.token(digest))
        return second

    def append(self, ref, expected, tip, *, require=None):
        if not self.db.in_transaction:
            raise RuntimeError("publication outside transaction")
        seq, prior = self.db.execute("SELECT seq,seal FROM tail").fetchone()
        seal = address("event", encode([prior, ref, expected, tip]))
        event = seq + 1, ref, expected, tip, seal
        b = Batch()
        b.words(2, seq, b.token(prior))
        second = self._entry(b, prior, *event)
        b.words(b.token(self.head(ref)), b.token(self._seen(tip)),
                b.token(self._seen(second)), b.token(require))
        status, = b.execute(1)
        if status == 2:
            raise Conflict(f"{ref} expected {expected}")
        if status == 3:
            raise Conflict(f"merge result {tip} differs from required snapshot {require}")
        if status != 1:
            raise Damage(f"invalid publication for {tip}")
        self.db.execute("INSERT INTO events VALUES(?,?,?,?,?)", event)
        self.db.execute("UPDATE tail SET seq=?,seal=?", (seq + 1, seal))

    @contextmanager
    def transaction(self, ref, expected):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            actual = self.head(ref)
            last = self.db.execute(
                "SELECT seq,seal FROM events ORDER BY seq DESC LIMIT 1").fetchone()
            tail = self.db.execute("SELECT seq,seal FROM tail").fetchone()
            if not last or not tail:
                raise Damage("missing journal or tail")
            b = Batch()
            b.words(5, last[0], b.token(last[1]), tail[0], b.token(tail[1]),
                    b.token(actual), b.token(expected))
            status, = b.execute(1)
            if status == 2:
                raise Conflict(f"{ref} expected {expected}, found {actual}")
            if status != 1:
                raise Damage("log disagrees with durable tail")
            yield

    def branch(self, ref, start):
        with self.transaction(ref, None):
            self.append(ref, None, start)
        return start

    def commit(self, ref, expected, edits):
        if not valid_id(expected):
            raise ValueError("commit requires a snapshot ID")
        with self.transaction(ref, expected):
            with self.objects.batch():
                changes = {path: None if value is None else self.objects.save("blob", value)
                           for path, value in edits.items()}
                tip = self.objects.edit([expected], changes)
            self.append(ref, expected, tip)
        return tip

    def recover(self):
        """Check a consistent view, reconstruct refs and verify all historical data."""
        with self.db:
            self.db.execute("BEGIN")
            if list(self.db.execute("PRAGMA integrity_check")) != [("ok",)]:
                raise Damage("SQLite integrity check failed")
            tail = self.db.execute("SELECT seq,seal FROM tail").fetchone()
            if not tail:
                raise Damage("missing durable tail")
            objects = list(self.db.execute("SELECT id,kind,data FROM objects"))
            self.objects.install(objects, audit=True)
            snapshots = [oid for oid, kind, _ in objects if kind == "snapshot"]
            events = list(self.db.execute(
                "SELECT seq,ref,expected,tip,seal FROM events ORDER BY seq DESC"))
            names = sorted({row[1] for row in events})
            b = Batch()
            b.words(3, tail[0], b.token(tail[1]), len(events))
            for i, row in enumerate(events):
                prior = events[i + 1][4] if i + 1 < len(events) else None
                self._entry(b, prior, *row)
            b.words(len(snapshots), *map(b.token, snapshots))
            b.words(len(names), *map(b.token, names))
            reply = b.execute(1 + 8 * len(names))
            if reply[0] != 1:
                raise Damage("invalid journal, tail or unpublished snapshot")
            ids = {b.token(oid): oid for oid in snapshots}
            refs = {}
            for name, (token,) in zip(names, struct.iter_unpack("<Q", reply[1:])):
                if token not in ids or self.head(name) != ids[token]:
                    raise Damage("ref index disagrees with replay")
                refs[name] = ids[token]
            return refs

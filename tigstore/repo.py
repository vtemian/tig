"""One serial writer, append-only ref history, no mutable head cache."""
from contextlib import contextmanager
from pathlib import Path
import re
import sqlite3
import struct

from .kernel import Batch
from .objects import KINDS, Damage, Objects, address, decode_snapshot, encode, valid_id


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
            with self.objects.collect() as rows:
                root = self.objects.edit([], {})
            self._publish(Batch(), rows, "main", None, root, None, genesis=True)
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

    def _entry(self, b, prior, seq, ref, expected, tip, seal, *, staged=None):
        check_ref(ref)
        target = (staged and staged.get(tip)) or self.objects.lookup(tip)
        kind = KINDS.get(target[0], 0) if target else 0
        if kind == 3 and address(*target) != tip:
            raise Damage(f"invalid snapshot {tip}")
        parents, tree = decode_snapshot(target[1]) if kind == 3 else ([], {})
        first, second = (parents + [None, None])[:2]
        digest = address("event", encode([prior, ref, expected, tip]))
        b.words(b.token(ref), b.token(expected), b.token(tip),
                kind, b.token(first), b.token(second), len(tree),
                seq, b.token(prior), b.token(seal), b.token(digest))
        return second

    @staticmethod
    def _preflight(status, ref, expected):
        if status == 2:
            raise Conflict(f"{ref} expected {expected}")
        if status != 1:
            raise Damage("log disagrees with durable tail")

    def _publish(self, b, rows, ref, expected, tip, require, *, genesis=False, slots=None):
        if not self.db.in_transaction:
            raise RuntimeError("publication outside transaction")
        # Graph.Writes permits only the published tip as a staged snapshot.
        if any(kind == "snapshot" and oid != tip for oid, kind, _ in rows):
            raise Damage("unpublished snapshot in transaction")
        # Dispatch the unchanged Rattle operations in order. Resolve the event
        # against the same candidate bytes the object checks will authorize.
        staged, missing = self.objects.prepare(b, rows, slots)
        seq, prior = self.db.execute("SELECT seq,seal FROM tail").fetchone()
        seal = address("event", encode([prior, ref, expected, tip]))
        event = seq + 1, ref, expected, tip, seal
        b.words(2, seq, b.token(prior))
        second = self._entry(b, prior, *event, staged=staged)
        b.words(b.token(self.head(ref)), b.token(self._seen(tip)),
                b.token(self._seen(second)), b.token(require))
        first = 0 if genesis else 1
        reply = b.execute(first + len(rows) + 1)
        if not genesis:
            self._preflight(reply[0], ref, expected)
        status = reply[-1]
        if status == 2:
            raise Conflict(f"{ref} expected {expected}")
        if status == 3:
            raise Conflict(f"merge result {tip} differs from required snapshot {require}")
        if status != 1:
            raise Damage(f"invalid publication for {tip}")
        self.objects.apply(rows, reply[first:-1], missing)
        self.db.execute("INSERT INTO events VALUES(?,?,?,?,?)", event)
        self.db.execute("UPDATE tail SET seq=?,seal=?", (seq + 1, seal))

    def transaction(self, ref, expected, build, *, require=None):
        with Batch().started() as b, self.db:
            slots = self.objects.slots(expected)
            self.db.execute("BEGIN IMMEDIATE")
            actual = self.head(ref)
            last = self.db.execute(
                "SELECT seq,seal FROM events ORDER BY seq DESC LIMIT 1").fetchone()
            tail = self.db.execute("SELECT seq,seal FROM tail").fetchone()
            if not last or not tail:
                raise Damage("missing journal or tail")
            b.words(5, last[0], b.token(last[1]), tail[0], b.token(tail[1]),
                    b.token(actual), b.token(expected))
            # A stale request must conflict even if preparing its edits would
            # fail (e.g. unknown parent). Only the kernel authorizes success.
            if actual != expected or last != tail:
                self._preflight(b.execute(1)[0], ref, expected)
                raise Damage("inconsistent preflight")
            with self.objects.collect() as rows:
                tip = build()
            self._publish(b, rows, ref, expected, tip, require, slots=slots)
        return tip

    def branch(self, ref, start):
        return self.transaction(ref, None, lambda: start)

    def commit(self, ref, expected, edits):
        if not valid_id(expected):
            raise ValueError("commit requires a snapshot ID")

        def build():
            changes = {path: None if value is None else self.objects.save("blob", value)
                       for path, value in edits.items()}
            return self.objects.edit([expected], changes)

        return self.transaction(ref, expected, build)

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

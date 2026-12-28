"""One serial writer, append-only ref history, no mutable head cache."""
from contextlib import contextmanager
from pathlib import Path
import re
import sqlite3

from . import policy
from .objects import Damage, Objects, address, encode, valid_id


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
            repo.initialize()
        if db.execute("PRAGMA application_id").fetchone() != (0x54494701,):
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
            self.db.execute("PRAGMA application_id=0x54494701")
            self.objects.create()
            self.db.execute("""CREATE TABLE events(
                seq INTEGER PRIMARY KEY, ref TEXT NOT NULL, expected TEXT,
                tip TEXT NOT NULL, seal TEXT NOT NULL) STRICT""")
            self.db.execute("CREATE INDEX by_ref ON events(ref,seq)")
            self.append("main", None, self.objects.edit([], {}))

    def head(self, ref):
        check_ref(ref)
        row = self.db.execute(
            "SELECT tip FROM events WHERE ref=? ORDER BY seq DESC LIMIT 1", (ref,)
        ).fetchone()
        return row[0] if row else None

    def append(self, ref, expected, tip):
        prior = self.db.execute("SELECT seal FROM events ORDER BY seq DESC LIMIT 1").fetchone()
        seal = address("event", encode([prior[0] if prior else None, ref, expected, tip]))
        self.db.execute("INSERT INTO events(ref,expected,tip,seal) VALUES(?,?,?,?)",
                        (ref, expected, tip, seal))

    @contextmanager
    def transaction(self, ref, expected):
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            actual = self.head(ref)
            if not policy.publish(actual, expected):
                raise Conflict(f"{ref} expected {expected}, found {actual}")
            yield

    def branch(self, ref, start):
        with self.transaction(ref, None):
            self.objects.snapshot(start)
            self.append(ref, None, start)
        return start

    def commit(self, ref, expected, edits):
        if not valid_id(expected):
            raise ValueError("commit requires a snapshot ID")
        with self.transaction(ref, expected):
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
            refs, known, buckets, blobs = {}, set(), set(), set()
            previous = None
            rows = self.db.execute("SELECT seq,ref,expected,tip,seal FROM events ORDER BY seq")
            for number, (seq, ref, expected, tip, seal) in enumerate(rows, 1):
                check_ref(ref)
                digest = address("event", encode([previous, ref, expected, tip]))
                if seq != number or seal != digest or not policy.publish(refs.get(ref), expected):
                    raise Damage(f"invalid event {number}")
                previous = seal
                parents, tree = self.objects.snapshot(tip)
                if number == 1:
                    if ref != "main" or parents or tree:
                        raise Damage("invalid genesis")
                elif expected is None:
                    if tip not in known:
                        raise Damage(f"unknown branch origin {tip}")
                elif parents[:1] != [expected] or not known.issuperset(parents):
                    raise Damage(f"invalid parents for {tip}")
                for slot, bucket in tree.items():
                    if (slot, bucket) in buckets:
                        continue
                    blobs.update(self.objects.bucket(tree, slot).values())
                    buckets.add((slot, bucket))
                refs[ref] = tip
                known.add(tip)
            if not refs:
                raise Damage("missing genesis")
            for oid in sorted(blobs):
                self.objects.read("blob", oid)
            if any(self.head(ref) != tip for ref, tip in refs.items()):
                raise Damage("ref index disagrees with replay")
            return refs

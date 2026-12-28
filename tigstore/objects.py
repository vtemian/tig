"""Immutable objects over a caller-owned SQLite transaction."""
from collections import defaultdict
from contextlib import contextmanager
from hashlib import sha256
import json
import re

from .kernel import Batch, Damage

KINDS = {"blob": 1, "bucket": 2, "snapshot": 3}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def address(kind, data):
    return sha256(kind.encode() + b"\0" + data).hexdigest()


def key(path):
    if (not path or "\0" in path or
            any(part in ("", ".", "..") for part in path.split("/"))):
        raise ValueError(f"invalid key {path!r}")
    return sha256(path.encode()).hexdigest()[:2]


def valid_id(name):
    return isinstance(name, str) and re.fullmatch("[0-9a-f]{64}", name)


def decode_snapshot(raw):
    try:
        parents, buckets = json.loads(raw)
    except (ValueError, TypeError) as exc:
        raise Damage("malformed snapshot") from exc
    if (encode([parents, buckets]) != raw or not isinstance(parents, list)
            or len(parents) > 2 or not all(map(valid_id, parents))
            or not isinstance(buckets, dict)
            or not all(re.fullmatch("[0-9a-f]{2}", k) and valid_id(v)
                       for k, v in buckets.items())):
        raise Damage("malformed snapshot")
    return parents, buckets


def decode_bucket(raw):
    try:
        values = json.loads(raw)
    except ValueError as exc:
        raise Damage("malformed bucket") from exc
    if (not isinstance(values, dict) or encode(values) != raw
            or not all(map(valid_id, values.values()))):
        raise Damage("malformed bucket")
    return values


def links(kind, raw):
    if kind == "blob":
        return 0, []
    if kind == "bucket":
        try:
            edges = [(int(key(k), 16), v) for k, v in decode_bucket(raw).items()]
        except ValueError as exc:
            raise Damage("malformed bucket key") from exc
        return edges[0][0] if edges else 0, edges
    if kind == "snapshot":
        return 0, [(int(k, 16), v) for k, v in decode_snapshot(raw)[1].items()]
    raise Damage(f"unknown object kind {kind!r}")


class Objects:
    def __init__(self, db):
        self.db = db
        self.pending = None

    def create(self):
        self.db.execute("""CREATE TABLE objects(
            id TEXT PRIMARY KEY, kind TEXT NOT NULL, data BLOB NOT NULL) STRICT""")

    def lookup(self, oid):
        return self.db.execute("SELECT kind, data FROM objects WHERE id=?", (oid,)).fetchone()

    @contextmanager
    def collect(self):
        """Collect child-before-parent candidates without making them visible."""
        if self.pending is not None:
            raise RuntimeError("nested object batch")
        self.pending = []
        try:
            yield self.pending
        finally:
            self.pending = None

    @contextmanager
    def batch(self):
        with self.collect() as rows:
            yield
        if rows:
            self.install(rows)

    def save(self, kind, data):
        oid = address(kind, data)
        if self.pending is None:
            self.install([(oid, kind, data)])
        else:
            self.pending.append((oid, kind, data))
        return oid

    def _children(self, ids):
        # A decoded snapshot has at most 256 slots. Materialize the rows
        # before decoding so no read cursor spans a wait for a write lock.
        if not ids:
            return {}
        marks = ",".join("?" for _ in ids)
        rows = self.db.execute(
            f"SELECT id,kind,data FROM objects WHERE id IN ({marks})", tuple(ids)).fetchall()
        return {oid: (kind, data) for oid, kind, data in rows}

    def slots(self, parent):
        """Speculative CPU work only. Map exact bucket bytes to their slot."""
        if parent is None:
            return {}
        try:
            _, tree = self.snapshot(parent)
            children = self._children(set(tree.values()))
            return {raw: links(kind, raw)[0] for kind, raw in children.values()
                    if kind == "bucket"}
        except Damage:
            # Leave stale-parent precedence and validation to the locked path.
            return {}

    def prepare(self, batch, rows, slots=None):
        staged, missing = {}, []
        if slots is None:
            slots = {}
        for oid, kind, data in rows:
            proposed = kind, data
            prior = staged.get(oid) or self.lookup(oid)
            slot, children = links(kind, data)
            batch.words(1, batch.token(oid), batch.token(address(kind, data)),
                        batch.token(prior), batch.token(proposed), KINDS[kind],
                        slot, len(children))
            if kind == "snapshot":
                # Never reuse speculative existence, kind or address mappings.
                current = self._children({oid for _, oid in children if oid not in staged})
            for tag, child in children:
                row = staged.get(child)
                if row is None:
                    row = current.get(child) if kind == "snapshot" else self.lookup(child)
                if row is None:
                    missing.append(("blob" if kind == "bucket" else "bucket", child))
                    batch.words(tag, 0, 0)
                else:
                    child_kind, raw = row
                    child_slot = 0
                    if child_kind == "bucket":
                        child_slot = slots.get(raw)
                        if child_slot is None:
                            child_slot = links(child_kind, raw)[0]
                    batch.words(tag, KINDS.get(child_kind, 0), child_slot)
            staged.setdefault(oid, proposed)

        return staged, missing

    def apply(self, rows, actions, missing, *, audit=False):
        for (oid, kind, _), action in zip(rows, actions, strict=True):
            if action != 1 and (audit or action != 2):
                if missing:
                    kind, oid = missing[0]
                raise Damage(f"missing or invalid {kind} {oid}")
        if rows and not audit:
            self.db.executemany("INSERT INTO objects VALUES(?,?,?)",
                                (r for r, action in zip(rows, actions) if action == 2))

    def install(self, rows, *, audit=False):
        batch = Batch()
        _, missing = self.prepare(batch, rows)
        self.apply(rows, batch.execute(len(rows)), missing, audit=audit)

    def read(self, kind, oid):
        row = self.lookup(oid)
        if not row or row[0] != kind or address(kind, row[1]) != oid:
            raise Damage(f"missing or invalid {kind} {oid}")
        return row[1]

    def snapshot(self, oid):
        return decode_snapshot(self.read("snapshot", oid))

    def bucket(self, tree, slot):
        if slot not in tree:
            return {}
        values = decode_bucket(self.read("bucket", tree[slot]))
        if not values or any(key(k) != slot for k in values):
            raise Damage(f"malformed bucket {tree[slot]}")
        return values

    def entries(self, oid):
        _, tree = self.snapshot(oid)
        return {k: v for slot in tree for k, v in self.bucket(tree, slot).items()}

    def cat(self, oid, path):
        _, tree = self.snapshot(oid)
        return self.read("blob", self.bucket(tree, key(path))[path])

    def edit(self, parents, changes):
        """Apply path -> blob ID or None to the first parent's bucket map."""
        tree = self.snapshot(parents[0])[1] if parents else {}
        groups = defaultdict(dict)
        for path, oid in changes.items():
            groups[key(path)][path] = oid
        for slot, edits in groups.items():
            values = self.bucket(tree, slot)
            for path, oid in edits.items():
                if oid is None:
                    del values[path]
                else:
                    values[path] = oid
            if values:
                tree[slot] = self.save("bucket", encode(values))
            else:
                del tree[slot]
        return self.save("snapshot", encode([parents, tree]))

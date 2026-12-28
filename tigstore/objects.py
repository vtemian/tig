"""Immutable objects over a caller-owned SQLite transaction."""
from collections import defaultdict
from hashlib import sha256
import json
import re

from . import policy


class Damage(Exception):
    pass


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


class Objects:
    def __init__(self, db):
        self.db = db

    def create(self):
        self.db.execute("""CREATE TABLE objects(
            id TEXT PRIMARY KEY, kind TEXT NOT NULL, data BLOB NOT NULL) STRICT""")

    def lookup(self, oid):
        return self.db.execute("SELECT kind, data FROM objects WHERE id=?", (oid,)).fetchone()

    def save(self, kind, data):
        oid = address(kind, data)
        action = policy.insert(self.lookup(oid), (kind, data))
        if action == 0:
            raise Damage(f"object collision or corruption at {oid}")
        if action == 2:
            self.db.execute("INSERT INTO objects VALUES(?,?,?)", (oid, kind, data))
        return oid

    def read(self, kind, oid):
        row = self.lookup(oid)
        if not row or row[0] != kind or address(kind, row[1]) != oid:
            raise Damage(f"missing or invalid {kind} {oid}")
        return row[1]

    def snapshot(self, oid):
        raw = self.read("snapshot", oid)
        parents, buckets = json.loads(raw)
        if (encode([parents, buckets]) != raw or not isinstance(parents, list)
                or len(parents) > 2 or not all(map(valid_id, parents))
                or not isinstance(buckets, dict)
                or not all(re.fullmatch("[0-9a-f]{2}", k) and valid_id(v)
                           for k, v in buckets.items())):
            raise Damage(f"malformed snapshot {oid}")
        return parents, buckets

    def bucket(self, tree, slot):
        if slot not in tree:
            return {}
        raw = self.read("bucket", tree[slot])
        values = json.loads(raw)
        if (not isinstance(values, dict) or not values or encode(values) != raw
                or not all(key(k) == slot and valid_id(v) for k, v in values.items())):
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

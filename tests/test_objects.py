from itertools import product
import sqlite3
import unittest

from tigstore import policy
from tigstore.objects import Damage, Objects


class Decisions(unittest.TestCase):
    def test_all_equality_patterns(self):
        for base, left, right in product((None, "a", "b", "c"), repeat=3):
            result = policy.resolve(base, left, right)
            if left == base:
                self.assertEqual(result, 2)
            elif right in (base, left):
                self.assertEqual(result, 1)
            else:
                self.assertEqual(result, 0)
            for clean in (True, False):
                self.assertEqual(policy.publish(left, right, clean), left == right and clean)


class Store(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.store = Objects(self.db)
        self.store.create()

    def test_sharing_and_replayable_ids(self):
        s = self.store
        a = s.save("blob", b"\x00")
        b = s.save("blob", b"")
        root = s.edit([], {})
        first = s.edit([root], {"a": a, "folder/b": b})
        self.assertEqual(first, s.edit([root], {"folder/b": b, "a": a}))
        second = s.edit([first], {"a": b})
        self.assertEqual(s.cat(first, "a"), b"\x00")
        self.assertEqual(s.cat(second, "a"), b"")
        self.assertEqual(s.entries(s.edit([second], {"a": None})), {"folder/b": b})
        counts = dict(self.db.execute("SELECT kind,count(*) FROM objects GROUP BY kind"))
        self.assertEqual(counts, {"blob": 2, "bucket": 3, "snapshot": 4})

    def test_rejects_substitution_and_repair_by_overwrite(self):
        name = self.store.save("blob", b"data")
        with self.assertRaises(Damage):
            self.store.read("bucket", name)
        self.db.execute("UPDATE objects SET data=?", (b"other",))
        with self.assertRaises(Damage):
            self.store.read("blob", name)
        with self.assertRaises(Damage):
            self.store.save("blob", b"data")

    def test_invalid_key(self):
        for path in ("../x", ".", "/abs", "a//b", "a/..", "x\0y", ""):
            with self.assertRaises(ValueError):
                self.store.edit([], {path: None})

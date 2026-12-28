from itertools import product
import sqlite3
import unittest

from tigstore.kernel import Batch
from tigstore.objects import Damage, Objects


class Decisions(unittest.TestCase):
    def test_all_equality_patterns(self):
        batch = Batch()
        triples = list(product((None, "a", "b", "c"), repeat=3))
        for values in triples:
            batch.words(4, *map(batch.token, values))
        for (base, left, right), result in zip(triples, batch.execute(len(triples))):
            if left == base:
                self.assertEqual(result, 2)
            elif right in (base, left):
                self.assertEqual(result, 1)
            else:
                self.assertEqual(result, 0)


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

    def test_bad_links_abort_whole_batch(self):
        from tigstore.objects import encode

        for kind, raw in [("bucket", encode({})), ("bucket", encode({"x": "1" * 64})),
                          ("snapshot", encode([[], {"00": "0" * 64}]))]:
            with self.subTest(kind=kind, raw=raw), self.assertRaises(Damage):
                with self.store.batch():
                    self.store.save("blob", b"unpublished")
                    self.store.save(kind, raw)
            self.assertEqual(self.db.execute("SELECT COUNT(*) FROM objects").fetchone(), (0,))

    def test_collision_and_misplaced_bucket(self):
        from tigstore.objects import encode, key

        with self.store.batch():
            a = self.store.save("blob", b"a")
            self.store.save("blob", b"a")
            bucket = self.store.save("bucket", encode({"x": a}))
        self.assertEqual(self.db.execute("SELECT COUNT(*) FROM objects").fetchone(), (2,))
        wrong = f"{int(key('x'), 16) ^ 1:02x}"
        with self.assertRaises(Damage):
            self.store.save("snapshot", encode([[], {wrong: bucket}]))
        with self.assertRaises(Damage):
            self.store.save("bucket", encode({"x": a, "y": a}))

    def test_kernel_failure_does_not_insert(self):
        from unittest.mock import patch

        with patch.dict("os.environ", TIG_KERNEL="/nonexistent"):
            with self.assertRaises(Damage):
                self.store.save("blob", b"data")
        self.assertEqual(self.db.execute("SELECT COUNT(*) FROM objects").fetchone(), (0,))

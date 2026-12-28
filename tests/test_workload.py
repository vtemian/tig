import tempfile
import unittest

from bench.workload import Workload


class Baselines(unittest.TestCase):
    def test_isolation_and_sharing(self):
        for engine in ("git", "tig"):
            with self.subTest(engine=engine), tempfile.TemporaryDirectory() as path:
                w = Workload(path, engine, 100, 256)
                current = w.seed()
                objects = w.footprint()["objects"]
                w.refs(10)
                w.checkout(3)
                self.assertEqual(w.footprint()["objects"], objects)
                edits = [w.edit(i) for i in range(3)]
                merges = []
                for tip in edits:
                    current = w.merge(current, tip)
                    merges.append(current)
                w.verify(10, edits, merges)
                self.assertEqual(w.footprint()["objects"]["blob"], 103)
                with self.assertRaises(RuntimeError):
                    w.verify(10, edits[::-1], merges)

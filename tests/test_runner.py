import unittest

from bench.run import case


class ConcurrentWorkload(unittest.TestCase):
    def test_measurement(self):
        for engine in ("tig", "git"):
            with self.subTest(engine=engine):
                data = case(engine, 3, 5, 64, 256)
                self.assertTrue(data["verified"])
                self.assertEqual(len(data["edits"]), 3)
                self.assertEqual(len(data["merges"]), 3)
                self.assertGreater(data["baseline_rss"], 0)
                self.assertGreater(data["rate"], 0)
                for edit in data["edits"]:
                    self.assertLessEqual(edit["start_ns"] + edit["latency_ns"], data["wall_ns"])

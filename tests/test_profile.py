import tempfile
import unittest

from bench.profile import Profile, breakdown


class Profiling(unittest.TestCase):
    def test_accounting(self):
        with tempfile.TemporaryDirectory() as folder:
            p = Profile(folder, "tig", 32, 128)
            p.seed()
            p.refs(4)
            rows = p.burst(4, 3)["edits"]
            self.assertEqual(len(rows), 3)
            for row in rows:
                spans = row["ns"]
                self.assertEqual(row["hold"], sum(spans[k] for k in
                                 ("sql", "links", "other", "kernel", "commit")))
                self.assertGreater(spans["sql"], 0)
                self.assertGreater(spans["kernel"], 0)
                self.assertGreater(spans["links"], 0)
                self.assertEqual(len(row["calls"]), len(p.capture))

    def test_overlap_rejected(self):
        marks = dict(entered=1, opening=2, begin=3, acquired=4, commit=5, released=6, finished=7)
        with self.assertRaises(RuntimeError):
            breakdown(dict(marks=marks, calls=[], cost=dict(sql=1, links=1)), 0, 8)

    def test_replay_checks_all_replies(self):
        from bench.launch import measure

        frames = [(b"a", b"a"), (b"b", b"b")]
        wall, cpu = measure(["/bin/cat"], frames)
        self.assertGreater(wall, 0)
        self.assertGreaterEqual(cpu, 0)
        with self.assertRaises(RuntimeError):
            measure(["/bin/cat"], frames + [(b"c", b"wrong")])

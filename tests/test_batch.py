from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tigstore.kernel import Batch
from tigstore.repo import Conflict, Damage, repository


class PublicationBatch(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo_path = Path(tmp.name) / "tig.db"
        self.repo = self.enterContext(repository(self.repo_path, create=True))

    def test_exact_checked_frames(self):
        r = self.repo
        frames = []
        execute = Batch.execute

        def inspect(batch, size):
            # Replay the preflight, object set and decision independently.
            payload = batch.payload
            split = [payload[:56], payload[56:-144], payload[-144:]]
            expected = bytearray()
            for chunk, length in zip(split, [1, size - 2, 1]):
                if length:
                    one = Batch()
                    one.payload = chunk
                    expected.extend(execute(one, length))
            combined = execute(batch, size)
            self.assertEqual(combined, expected)
            frames.append(combined)
            return combined

        with patch.object(Batch, "execute", inspect):
            r.branch("fork", r.genesis)
            a = r.commit("main", r.genesis, {"x": b"data"})
            b = r.commit("fork", r.genesis, {"x": b"data"})
        self.assertEqual(a, b)
        self.assertEqual(frames, [bytes([1, 1]), bytes([1, 2, 2, 2, 1]), bytes([1] * 5)])
        self.assertEqual(r.recover(), {"fork": b, "main": a})

    def test_failed_frame_prevents_all_mutations(self):
        r = self.repo
        for position in range(5):
            answer = bytearray([1, 2, 2, 2, 1])
            answer[position] = 0
            sql = []
            r.db.set_trace_callback(sql.append)
            try:
                with patch.object(Batch, "execute", return_value=answer), self.assertRaises(Damage):
                    r.commit("main", r.genesis, {"x": b"unpublished"})
            finally:
                r.db.set_trace_callback(None)
            self.assertFalse(any(q.startswith(("UPDATE", "INSERT")) for q in sql))
            self.assertEqual(r.recover(), {"main": r.genesis})

    def test_stale_before_invalid_edit(self):
        r = self.repo
        with self.assertRaises(Conflict):
            r.commit("main", "0" * 64, {"missing": None})
        self.assertEqual(r.recover(), {"main": r.genesis})

    def test_prelaunch_lifetime(self):
        r = self.repo
        observations = []
        children = []
        execute = Batch.execute
        from subprocess import Popen

        def spawn(*args, **kwargs):
            observations.append(("spawn", r.db.in_transaction))
            children.append(Popen(*args, **kwargs))
            return children[-1]

        def send(batch, size):
            observations.append(("send", r.db.in_transaction))
            return execute(batch, size)

        with patch("tigstore.kernel.subprocess.Popen", spawn), patch.object(Batch, "execute", send):
            with self.assertRaises(KeyError):
                r.commit("main", r.genesis, {"missing": None})
            r.commit("main", r.genesis, {"path": b"x"})
        self.assertEqual(observations, [("spawn", False), ("spawn", False), ("send", True)])
        self.assertTrue(all(child.returncode is not None for child in children))

    def test_dead_child_rolls_back(self):
        r = self.repo
        with patch.dict("os.environ", TIG_KERNEL="/bin/false", TIG_RUNNER=""):
            with self.assertRaises(Damage):
                r.commit("main", r.genesis, {"path": b"x"})
        self.assertFalse(r.db.in_transaction)
        self.assertEqual(r.recover(), {"main": r.genesis})

    def test_prefetch_never_replaces_locked_lookup(self):
        from tigstore.objects import encode, key

        r = self.repo
        head = r.commit("main", r.genesis, {"x": b"data"})
        _, tree = r.objects.snapshot(head)
        bucket, = tree.values()
        blob = r.objects.entries(head)["x"]
        self.assertNotEqual(key("x"), key("y"))
        slots = r.objects.slots

        def intervene(parent):
            result = slots(parent)
            self.assertTrue(result)
            self.assertFalse(r.db.in_transaction)
            # Replace bytes at the same address after precomputation.
            with repository(self.repo_path) as other:
                other.db.execute("UPDATE objects SET data=? WHERE id=?",
                                 (encode({"y": blob}), bucket))
            return result

        with patch.object(r.objects, "slots", intervene), self.assertRaises(Damage):
            r.commit("main", head, {})
        self.assertEqual(r.head("main"), head)

    def test_superseded_after_prefetch(self):
        r = self.repo
        slots = r.objects.slots
        winners = []

        def intervene(parent):
            result = slots(parent)
            with repository(self.repo_path) as other:
                winners.append(other.commit("main", parent, {"y": b"winner"}))
            return result

        with patch.object(r.objects, "slots", intervene), self.assertRaises(Conflict):
            r.commit("main", r.genesis, {"x": b"stale"})
        self.assertEqual(r.recover(), {"main": winners[0]})

    def test_only_the_proposed_snapshot_can_be_staged(self):
        r = self.repo

        def extra_snapshot():
            r.objects.edit([r.genesis], {})
            value = r.objects.save("blob", b"proposed")
            return r.objects.edit([r.genesis], {"x": value})

        with self.assertRaisesRegex(Damage, "unpublished snapshot"):
            r.transaction("main", r.genesis, extra_snapshot)
        self.assertEqual(r.db.execute("SELECT COUNT(*) FROM objects").fetchone(), (1,))
        self.assertEqual(r.recover(), {"main": r.genesis})

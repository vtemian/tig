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
        self.repo = self.enterContext(repository(Path(tmp.name) / "tig.db", create=True))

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

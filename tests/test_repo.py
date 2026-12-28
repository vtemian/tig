from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import threading
import unittest

from tigstore.repo import Conflict, Damage, repository


class Publication(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "test.db"
        with repository(self.path, create=True) as repo:
            self.root = repo.head("main")

    def test_isolation_and_rollback(self):
        with repository(self.path) as r:
            r.branch("fork", self.root)
            with self.assertRaises(Conflict):
                r.branch("main", self.root)
            with self.assertRaises(KeyError):
                r.commit("fork", self.root, {"x": b"partial", "missing": None})
            self.assertEqual(r.db.execute("SELECT count(*) FROM objects").fetchone(), (1,))
            tip = r.commit("fork", self.root, {"x": b"ok"})
            newer = r.commit("fork", tip, {"x": b"updated"})
        with repository(self.path) as r:
            self.assertEqual(r.recover(), {"main": self.root, "fork": newer})
            self.assertEqual(r.objects.cat(tip, "x"), b"ok")
            self.assertEqual(r.objects.cat(newer, "x"), b"updated")
        with self.assertRaises(ValueError):
            with repository(self.path, create=True):
                self.fail("reinitialized")

    def test_competing_writers(self):
        barrier = threading.Barrier(12)

        def writer(i):
            with repository(self.path) as r:
                barrier.wait(timeout=15)
                try:
                    return r.commit("main", self.root, {"x": bytes([i])})
                except Conflict:
                    return None

        with ThreadPoolExecutor(12) as pool:
            winners = list(filter(None, pool.map(writer, range(12))))
        with repository(self.path) as r:
            self.assertEqual(winners, [r.recover()["main"]])
            self.assertEqual(r.db.execute("SELECT count(*) FROM events").fetchone(), (2,))

    def test_tail_loss_blocks_recovery_and_further_publication(self):
        with repository(self.path) as r:
            r.branch("fork", self.root)
            r.db.execute("DELETE FROM events WHERE seq=2")
            with self.assertRaises(Damage):
                r.recover()
            with self.assertRaises(Damage):
                r.commit("main", self.root, {"x": b"next"})

    def test_damage(self):
        with repository(self.path) as r:
            first = r.commit("main", self.root, {"x": b"old"})
            r.commit("main", first, {"x": b"new"})
        for sql in ("UPDATE objects SET data=x'00' WHERE kind='blob'",
                    "DELETE FROM objects WHERE kind='bucket'",
                    "DELETE FROM events WHERE seq=2",
                    "DELETE FROM events WHERE seq=3",
                    "DELETE FROM tail",
                    "UPDATE events SET ref='other' WHERE seq=3"):
            with self.subTest(sql=sql):
                copy = self.path.with_suffix(".copy")
                copy.write_bytes(self.path.read_bytes())
                with repository(copy) as r:
                    r.db.execute(sql)
                    with self.assertRaises(Damage):
                        r.recover()

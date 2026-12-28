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

    def test_unpublished_snapshot_cannot_be_a_parent_or_branch(self):
        from tigstore.merge import merge

        with repository(self.path) as r:
            orphan = r.objects.edit([self.root], {})
            with self.assertRaises(Damage):
                r.branch("fork", orphan)
            with self.assertRaises(Damage):
                merge(r, "main", self.root, orphan)
            self.assertIsNone(r.head("fork"))
            self.assertEqual(r.head("main"), self.root)
            self.assertEqual(r.db.execute("SELECT COUNT(*) FROM objects").fetchone(), (2,))
            with self.assertRaises(Damage):
                r.recover()

    def test_reuse_published_snapshot(self):
        with repository(self.path) as r:
            r.branch("fork", self.root)
            a = r.commit("main", self.root, {"x": b"same"})
            b = r.commit("fork", self.root, {"x": b"same"})
            self.assertEqual(a, b)
            self.assertEqual(r.recover(), {"fork": b, "main": a})

    def test_resealed_stale_and_future_parent(self):
        from tigstore.objects import address, encode

        with repository(self.path) as r:
            a = r.commit("main", self.root, {"x": b"a"})
            b = r.objects.edit([self.root], {})
            future = r.objects.edit([a, b], {})
            genesis, = r.db.execute("SELECT seal FROM events WHERE seq=1").fetchone()
            for forged in [
                # Each update has its declared parent, but main already advanced.
                [("main", self.root, a), ("fork", None, self.root),
                 ("fork", self.root, b), ("main", a, future), ("main", self.root, b)],
                [("main", self.root, a), ("main", a, future),
                 ("fork", None, self.root), ("fork", self.root, b)],
                [("other", None, a), ("main", self.root, a), ("fork", None, self.root),
                 ("fork", self.root, b), ("main", a, future)],
            ]:
                r.db.execute("DELETE FROM events WHERE seq>1")
                seal = genesis
                for seq, event in enumerate(forged, 2):
                    seal = address("event", encode([seal, *event]))
                    r.db.execute("INSERT INTO events VALUES(?,?,?,?,?)", (seq, *event, seal))
                r.db.execute("UPDATE tail SET seq=?,seal=?", (seq, seal))
                with self.subTest(forged=forged), self.assertRaises(Damage):
                    r.recover()

    def test_tail_rewind_leaves_unpublished_snapshot(self):
        with repository(self.path) as r:
            r.commit("main", self.root, {"x": b"next"})
            r.db.execute("DELETE FROM events WHERE seq=2")
            r.db.execute("UPDATE tail SET seq=1,seal=(SELECT seal FROM events WHERE seq=1)")
            with self.assertRaisesRegex(Damage, "unpublished"):
                r.recover()

    def test_lost_reply_and_retry(self):
        import signal
        import subprocess
        import sys

        # The child commits, then dies without emitting a receipt on stdout.
        child = """
import os, signal, sys
from tigstore.repo import repository
with repository(sys.argv[1]) as r:
    r.commit("main", sys.argv[2], {"path": b"committed"})
    os.kill(os.getpid(), signal.SIGKILL)
"""
        result = subprocess.run([sys.executable, "-c", child, self.path, self.root],
                                capture_output=True, timeout=30)
        self.assertEqual(result.returncode, -signal.SIGKILL, result.stderr)
        self.assertEqual(result.stdout, b"")
        with repository(self.path) as r:
            tip = r.recover()["main"]
            self.assertNotEqual(tip, self.root)
            self.assertEqual(r.objects.cat(tip, "path"), b"committed")
            with self.assertRaises(Conflict):
                r.commit("main", self.root, {"path": b"retry"})
            newer = r.commit("main", tip, {"path": b"superseded"})
            self.assertEqual(r.recover(), {"main": newer})
            self.assertEqual(r.objects.snapshot(newer)[0], [tip])
            self.assertEqual(r.objects.cat(tip, "path"), b"committed")

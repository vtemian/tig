import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tigstore.merge import merge
from tigstore.repo import Conflict, Damage, repository

CLI = Path(__file__).resolve().parents[1] / "tig"


class Workflow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / "tig.db"

    def tig(self, *args, data=b"", status=0):
        proc = subprocess.run([CLI, "-d", self.db, *args], input=data, capture_output=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        if status:
            self.assertEqual(proc.stdout, b"")
            return proc.stderr
        if args[0] == "cat":
            return proc.stdout
        return proc.stdout.decode().strip()

    def test_independent_edits_and_delete(self):
        root = self.tig("init")
        start = self.tig("snapshot", "main", root, data=b'{"gone":"x","keep":"y"}')
        self.tig("branch", "agent", start)
        left = self.tig("put", "main", start, "new", data=b"\xff\0\n")
        right = self.tig("rm", "agent", start, "gone")
        end = self.tig("merge", "main", left, right)
        self.assertEqual(json.loads(self.tig("recover")), {"agent": right, "main": end})
        self.assertEqual(self.tig("cat", end, "new"), b"\xff\0\n")
        self.assertEqual(self.tig("cat", start, "gone"), b"x")
        self.assertEqual(self.tig("cat", end, "keep"), b"y")
        self.assertEqual(set(json.loads(self.tig("ls", end))), {"keep", "new"})
        self.assertEqual(json.loads(self.tig("log", "main")), [root, start, left, end])
        self.assertEqual(json.loads(self.tig("ls", right)).keys(), {"keep"})

    def test_publish_only_validated_snapshot(self):
        root = self.tig("init")
        self.tig("branch", "candidate", root)
        self.tig("branch", "agent", root)
        proposal = self.tig("put", "agent", root, "x", data=b"ok")
        self.tig("merge", "main", root, proposal, "--require", root, status=3)
        self.assertEqual(self.tig("head", "main"), root)
        with repository(self.db) as r:
            count = r.db.execute("SELECT count(*) FROM objects WHERE kind='snapshot'").fetchone()
            self.assertEqual(count, (2,))
        approved = self.tig("merge", "candidate", root, proposal)
        actual = self.tig("merge", "main", root, proposal, "--require", approved)
        self.assertEqual(actual, approved)
        self.tig("merge", "main", root, proposal, "--require", approved, status=3)

    def test_duplicate_edit(self):
        root = self.tig("init")
        self.tig("snapshot", "main", root, data=b'{"x":"1","x":"2"}', status=1)
        self.assertEqual(self.tig("head", "main"), root)

    def test_no_partial_publication(self):
        root = self.tig("init")
        self.tig("branch", "fork", root)
        left = self.tig("put", "main", root, "x", data=b"L")
        self.tig("put", "main", root, "x", data=b"stale", status=3)
        right = self.tig("snapshot", "fork", root, data=b'{"x":"R","extra":"!"}')
        self.assertIn(b"'x'", self.tig("merge", "main", left, right, status=3))
        self.assertEqual(self.tig("head", "main"), left)
        self.assertEqual(self.tig("cat", left, "x"), b"L")
        self.tig("cat", left, "extra", status=1)
        self.assertEqual(self.tig("cat", right, "extra"), b"!")

    def test_missing_incoming_blob_rejects_merge(self):
        with repository(self.db, create=True) as r:
            r.branch("fork", r.genesis)
            right = r.commit("fork", r.genesis, {"x": b"R"})
            r.db.execute("DELETE FROM objects WHERE kind='blob'")
            with self.assertRaises(Damage):
                merge(r, "main", r.genesis, right)
            self.assertEqual(r.head("main"), r.genesis)

    def test_criss_cross_and_equal_edits(self):
        with repository(self.db, create=True) as r:
            root = r.head("main")
            r.branch("fork", root)
            a = r.commit("main", root, {"x": b"same", "a": b"a"})
            b = r.commit("fork", root, {"x": b"same", "b": b"b"})
            ab = merge(r, "main", a, b)
            ba = merge(r, "fork", b, a)
            self.assertEqual(r.objects.entries(ab), r.objects.entries(ba))
            with self.assertRaises(Conflict):
                merge(r, "main", ab, ba)
            self.assertEqual(r.recover(), {"main": ab, "fork": ba})

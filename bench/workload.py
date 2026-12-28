"""One deterministic dataset, two command-line workloads and a separate oracle."""
from collections import Counter
import hashlib
from pathlib import Path
import subprocess as sp

from .common import check, git, tig
from tigstore.repo import repository


def key(i):
    return f"src/{i % 64:02d}/{i:06d}.txt"


def content(i, size, edited=False):
    seed = f"tig/1/{i}/{int(edited)}".encode()
    return hashlib.shake_128(seed).hexdigest(size // 2).encode()[:size - 1] + b"\n"


def manifest_id(engine, data):
    if engine == "tig":
        return hashlib.sha256(b"blob\0" + data).hexdigest()
    header = f"blob {len(data)}\0".encode()
    return hashlib.sha1(header + data).hexdigest()


def branch(i):
    return f"agent-{i:04d}"


class Workload:
    def __init__(self, path, engine, files, size):
        self.path = Path(path)
        self.engine = engine
        self.is_tig = engine == "tig"
        self.files = files
        self.size = size
        self.main = self.path / "main"
        self.main.mkdir()
        self.db = self.main / "tig.db"

    def seed(self):
        data = {key(i): content(i, self.size) for i in range(self.files)}
        if self.is_tig:
            with repository(self.db, create=True) as r:
                self.base = r.commit("main", r.genesis, data)
        else:
            git(self.main, "init", "-q", "-b", "main", "--object-format=sha1")
            for name, value in data.items():
                target = self.main / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(value)
            git(self.main, "add", ".")
            git(self.main, "commit", "-qm", "seed")
            self.base = git(self.main, "rev-parse", "HEAD")
        return self.base

    def refs(self, count):
        if self.is_tig:
            with repository(self.db) as r:
                for i in range(count):
                    r.branch(branch(i), self.base)
        else:
            for i in range(count):
                git(self.main, "branch", "--no-track", branch(i), self.base)

    def checkout(self, agents):
        if not self.is_tig:
            for i in range(agents):
                git(self.main, "worktree", "add", "-q", self.path / branch(i), branch(i))

    def edit(self, i):
        name, value = key(i), content(i, self.size, edited=True)
        if self.is_tig:
            return tig(self.main, "put", branch(i), self.base, name, data=value)
        tree = self.path / branch(i)
        (tree / name).write_bytes(value)
        git(tree, "add", "--", name)
        git(tree, "commit", "-qm", "edit")
        return git(tree, "rev-parse", "HEAD")

    def merge(self, current, oid):
        if self.is_tig:
            return tig(self.main, "merge", "main", current, oid)
        git(self.main, "merge", "-q", "--no-ff", "-m", "integrate", oid)
        return git(self.main, "rev-parse", "HEAD")

    def footprint(self):
        def du(*args):
            return int(sp.check_output(["du", "-sB1", *args, self.path]).split()[0])
        if self.is_tig:
            with repository(self.db) as r:
                objects = dict(r.db.execute("SELECT kind,count(*) FROM objects GROUP BY kind"))
        else:
            kinds = git(self.main, "cat-file", "--batch-all-objects", "--batch-check=%(objecttype)")
            objects = dict(Counter(kinds.splitlines()))
        return dict(allocated=du(), apparent=du("--apparent-size"), objects=objects)

    def read_git(self, oid):
        rows = git(self.main, "ls-tree", "-r", oid).splitlines()
        return {name: blob for _, _, blob, name in (row.split() for row in rows)}

    def verify(self, count, edits, merges):
        """Verify every branch's complete manifest and each merge's parent order."""
        expected_refs = {branch(i): self.base for i in range(count)}
        expected_refs.update({branch(i): tip for i, tip in enumerate(edits)})
        expected_refs["main"] = merges[-1]
        if self.is_tig:
            with repository(self.db) as r:
                check(r.recover() == expected_refs, "Tig references")
                self.verify_states(edits, merges, r.objects.entries,
                                   lambda oid: r.objects.snapshot(oid)[0])
        else:
            git(self.main, "fsck", "--strict")
            refs = git(self.main, "for-each-ref", "--format=%(refname:short) %(objectname)",
                       "refs/heads")
            check(dict(row.split() for row in refs.splitlines()) == expected_refs, "Git refs")
            self.verify_states(edits, merges, self.read_git,
                               lambda oid: git(self.main, "show", "-s", "--format=%P", oid).split())

    def verify_states(self, edits, merges, read, parents):
        base = {key(i): manifest_id(self.engine, content(i, self.size))
                for i in range(self.files)}
        check(read(self.base) == base, "seed content")
        combined = base.copy()
        prior = self.base
        for i, (edit, merge) in enumerate(zip(edits, merges, strict=True)):
            delta = {key(i): manifest_id(self.engine, content(i, self.size, edited=True))}
            check(parents(edit) == [self.base] and read(edit) == base | delta, ("edit", i))
            combined.update(delta)
            check(parents(merge) == [prior, edit] and read(merge) == combined, ("merge", i))
            prior = merge

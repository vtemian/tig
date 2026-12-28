"""Disposable repository fault matrix. Run with python3 -m bench.faults."""
import json
import os
from pathlib import Path
import signal
import subprocess as sp
import sys
import tempfile
from time import perf_counter_ns

from .common import ENV, GIT, ROOT, check, git, revision, run, tig
from tigstore.repo import repository


def seed(path, engine):
    if engine == "tig":
        return tig(path, "put", "main", tig(path, "init"), "x", data=b"old\n")
    git(path, "init", "-q", "-b", "main")
    (path / "x").write_bytes(b"old\n")
    git(path, "add", "x")
    git(path, "commit", "-qm", "seed")
    return git(path, "rev-parse", "HEAD")


def overlap(path, engine, base):
    if engine == "tig":
        tig(path, "branch", "other", base)
        a = tig(path, "put", "main", base, "x", data=b"A\n")
        b = tig(path, "put", "other", base, "x", data=b"B\n")
        tig(path, "merge", "main", a, b, status=3)
        check(json.loads(tig(path, "recover")) == {"main": a, "other": b}, "refs")
        values = [tig(path, "cat", oid, "x") for oid in (a, b)]
    else:
        git(path, "switch", "-qc", "other")
        (path / "x").write_bytes(b"B\n")
        git(path, "commit", "-qam", "right")
        b = git(path, "rev-parse", "HEAD")
        git(path, "switch", "-q", "main")
        (path / "x").write_bytes(b"A\n")
        git(path, "commit", "-qam", "left")
        a = git(path, "rev-parse", "HEAD")
        git(path, "merge", "--no-edit", b, status=1)
        check(bool(git(path, "ls-files", "-u")), "expected unmerged index")
        check(git(path, "rev-parse", "main", "other").splitlines() == [a, b], "refs")
        values = [git(path, "show", f"{ref}:x") for ref in ("main", "other")]
    check(values == ["A", "B"], "lost competing edits")
    return {"conflict": True, "unchanged": a, "incoming": b}


def kill_tig(db, phase):
    with repository(db) as r:
        # Force journal writes well before COMMIT.
        r.db.execute("PRAGMA cache_size=8")
        if phase == "before":
            def stop(sql):
                if sql == "COMMIT":
                    os.kill(os.getpid(), signal.SIGKILL)
            r.db.set_trace_callback(stop)
        tip = r.commit("main", r.head("main"), {"x": b"Z" * 262144})
        print(tip, flush=True)
        os.kill(os.getpid(), signal.SIGKILL)


def kill_git(path, phase, base):
    (path / "x").write_bytes(b"Z" * 262144)
    git(path, "add", "x")
    tree = git(path, "write-tree")
    tip = git(path, "commit-tree", tree, "-p", base, "-m", "next")
    with sp.Popen([*GIT, "update-ref", "--stdin"], cwd=path, env=ENV, text=True,
                  stdin=sp.PIPE, stdout=sp.PIPE) as p:
        p.stdin.write(f"start\nupdate refs/heads/main {tip} {base}\nprepare\n")
        p.stdin.flush()
        check(p.stdout.readline() == "start: ok\n", "start")
        check(p.stdout.readline() == "prepare: ok\n", "prepare")
        if phase == "after":
            p.stdin.write("commit\n")
            p.stdin.flush()
            check(p.stdout.readline() == "commit: ok\n", "commit")
        p.kill()
        check(p.wait(timeout=10) == -signal.SIGKILL, "Git kill missed")
    return tip


def resume(path, engine, head):
    """Attempt a new publication on the same ref without repairing locks."""
    if engine == "tig":
        new = tig(path, "snapshot", "main", head, data=b"{}")
        check(new != head and tig(path, "head", "main") == new, "Tig resume")
    else:
        tree = git(path, "rev-parse", "HEAD^{tree}")
        new = git(path, "commit-tree", tree, "-p", head, "-m", "resume")
        proc = sp.run([*GIT, "update-ref", "refs/heads/main", new, head],
                      cwd=path, env=ENV, capture_output=True, timeout=30)
        if proc.returncode:
            check(b".lock" in proc.stderr and b"File exists" in proc.stderr, proc.stderr)
            check(git(path, "rev-parse", "HEAD") == head, "unexpected update")
            return "lock-blocked"
        check(git(path, "rev-parse", "HEAD") == new, "Git resume")
    return "published"


def crash(path, engine, phase, base):
    if engine == "tig":
        child = "import sys; from bench.faults import kill_tig; kill_tig(*sys.argv[1:])"
        p = sp.run([sys.executable, "-c", child, path / "tig.db", phase],
                   cwd=ROOT, capture_output=True, timeout=30)
        check(p.returncode == -signal.SIGKILL, p.stderr)
        tip = p.stdout.decode().strip()
        check(bool(tip) == (phase == "after"), "wrong crash boundary")
    else:
        tip = kill_git(path, phase, base)
    start = perf_counter_ns()
    if engine == "tig":
        head = json.loads(tig(path, "recover"))["main"]
        def read(oid):
            return run(path, [ROOT / "tig", "cat", oid, "x"])
    else:
        git(path, "fsck", "--strict")
        head = git(path, "rev-parse", "HEAD")
        def read(oid):
            return run(path, [*GIT, "show", f"{oid}:x"])
    ns = perf_counter_ns() - start
    before = phase == "before"
    check(head == (base if before else tip), "wrong durable ref")
    check(read(base) == b"old\n" and read(head) == (b"old\n" if before else b"Z" * 262144), "bytes")
    locks = len(list(path.rglob("*.lock")))
    return {"restart_check_ns": ns, "head": head, "locks": locks,
            "resume": resume(path, engine, head)}


def damage(path, engine, kind, base):
    if engine == "tig":
        with repository(path / "tig.db") as r:
            sql = "DELETE FROM objects" if kind == "missing" else "UPDATE objects SET data=x'00'"
            oid = r.objects.entries(base)["x"]
            check(r.db.execute(sql + " WHERE kind='blob'").rowcount == 1, "wrong fixture")
        proc = sp.run([ROOT / "tig", "recover"], cwd=path, env=ENV, capture_output=True,
                      timeout=30)
        expected = f"missing or invalid blob {oid}".encode()
        check(proc.returncode == 1 and expected in proc.stderr, "damage missed")
    else:
        oid = git(path, "rev-parse", f"{base}:x")
        target = path / ".git" / "objects" / oid[:2] / oid[2:]
        target.unlink()
        if kind == "corrupt":
            target.write_bytes(b"corrupt")
        p = sp.run([*GIT, "fsck", "--strict"], cwd=path, env=ENV, capture_output=True)
        check(p.returncode > 0 and oid.encode() in p.stdout + p.stderr, "damage missed")
    return {"detected": True}


def matrix():
    for engine in ("tig", "git"):
        for fault in ("overlap", "before", "after", "corrupt", "missing"):
            with tempfile.TemporaryDirectory() as work:
                path = Path(work)
                base = seed(path, engine)
                if fault == "overlap":
                    outcome = overlap(path, engine, base)
                elif fault in ("before", "after"):
                    outcome = crash(path, engine, fault, base)
                else:
                    outcome = damage(path, engine, fault, base)
                yield dict(engine=engine, fault=fault, base=base, **outcome)


if __name__ == "__main__":
    check(not git(ROOT, "status", "--porcelain"), "fault run requires a clean checkout")
    rev = revision()
    for result in matrix():
        check(revision() == rev and not git(ROOT, "status", "--porcelain"), "revision changed")
        print(json.dumps(dict(revision=rev, **result)), flush=True)

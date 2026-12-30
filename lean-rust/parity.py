"""Run with python3 parity.py /path/to/rattle-tig /path/to/rust-tig on Linux."""
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile


def inventory(repo):
    return {f.name: f.read_bytes() for f in repo.iterdir()}


def invoke(binary, repo, *args, data=b"", stdout=sp.PIPE):
    cmd = [binary, "-d", repo, *args] if repo else [binary, *args]
    p = sp.run(cmd, input=data, stdout=stdout, stderr=sp.PIPE, timeout=30)
    return p.returncode, p.stdout, p.stderr


def ok(binary, repo, *args, data=b""):
    code, out, err = invoke(binary, repo, *args, data=data)
    assert (code, err) == (0, b""), (binary, args, code, err)
    return out


def receipt(*args, **kwargs):
    out = ok(*args, **kwargs)
    assert len(out) == 65 and out.endswith(b"\n")
    return out[:-1].decode()


def rejected(binary, repo, *args, data=b""):
    before = inventory(repo)
    result = invoke(binary, repo, *args, data=data)
    assert result == (3, b"", b"conflict\n"), ("expected conflict", args, result)
    assert inventory(repo) == before, ("publication on conflict", args)


def lost_receipt(reader, writer, repo):
    root = receipt(reader, repo, "init")
    old = receipt(reader, repo, "put", "main", root, "k", data=b"original")
    receipt(reader, repo, "branch", "side", old)
    payload = bytes(range(256)) + b"\x00\n"
    with open("/dev/full", "wb") as full:
        assert invoke(writer, repo, "put", "main", old, "k", data=payload,
                      stdout=full) == (1, None, b"")
    # Advance once more before reconciling, so resolving to the tip is wrong.
    current = receipt(reader, repo, "head", "main")
    restored = receipt(reader, repo, "put", "main", current, "k", data=b"original")
    history = json.loads(ok(reader, repo, "log", "main"))
    assert history == [root, old, current, restored]
    successor = history[history.index(old) + 1]
    assert ok(reader, repo, "cat", successor, "k") == payload
    assert old != restored and ok(reader, repo, "ls", old) == ok(reader, repo, "ls", restored)
    rejected(writer, repo, "put", "main", old, "k", data=b"stale")
    other = receipt(writer, repo, "put", "side", old, "b", data=b"incoming")
    receipt(reader, repo, "branch", "candidate", restored)
    approved = receipt(reader, repo, "merge", "candidate", restored, other)
    rejected(writer, repo, "merge", "main", restored, other, "--require", old)
    assert receipt(writer, repo, "merge", "main", restored, other, "--require", approved) == approved
    assert json.loads(ok(reader, repo, "recover"))["main"] == approved
    assert ok(reader, repo, "cat", approved, "b") == b"incoming"
    assert ok(reader, repo, "cat", successor, "k") == payload
    print("lost receipt, stale retry, guarded merge", writer.name, "->", reader.name, approved)


def differential(binaries, parent):
    paths = [parent / f"db{i}" for i in range(2)]
    count = 0

    def both(*args, data=b"", status=0, global_cmd=False):
        nonlocal count
        pair = [invoke(b, None if global_cmd else p, *args, data=data)
                for b, p in zip(binaries, paths)]
        assert pair[0] == pair[1] and pair[0][0] == status, (args, pair)
        if not global_cmd:
            assert inventory(paths[0]) == inventory(paths[1]), args
        count += 1
        return pair[0][1].rstrip(b"\n")

    both("--help", global_cmd=True)
    both("check-codec", global_cmd=True)
    both("sha256", global_cmd=True, data=bytes(range(256)))
    both(b"\xff", status=2, global_cmd=True)
    root = both("init")
    both("init", status=1)
    both("unknown", status=2)
    both("head", "absent", status=1)
    both("branch", "bad name", root, status=1)
    for bad in (b"[]", b'{"a":42}', br'{"x":null,"\u0078"', br'{"x":"\udfff"}',
                br'{"a/../b":"bad"}', b'{"k":"\xff"}'):
        both("snapshot", "main", root, data=bad, status=1)
    base = both("snapshot", "main", root, data=br'{"a/b":"x","k157":"y","\n\"":"\u03bb"}')
    both("ls", base)
    for name in ("left", "right", "delete"):
        both("branch", name, base)
    left = both("put", "left", base, "a/b", data=bytes(range(256)))
    right = both("rm", "right", base, "k157")
    deleted = both("rm", "delete", base, "a/b")
    both("merge", "left", left, deleted, status=3)
    both("merge", "left", left, right, "--require", root, status=3)
    both("merge", "left", base, right, "--require", "bad", status=3)
    both("merge", "left", left, right, "--require", "bad", status=1)
    merged = both("merge", "left", left, right)
    reverse = both("merge", "right", right, left)
    both("merge", "left", merged, reverse, status=3)
    both("cat", merged, "a/b")
    both("cat", merged, "k157", status=1)
    both("ls", merged)
    both("log", "left")
    both("recover")
    for p in paths:
        journal = p / "journal"
        journal.write_bytes(journal.read_bytes()[:-1])
    both("recover", status=1)
    print("equal status, stdout, stderr and repository bytes", count, "cases")


def race(binaries, repo, workers=100):
    root = receipt(binaries[0], repo, "init")
    contenders = []
    try:
        # Keep each writer waiting for EOF before it can acquire the directory lock.
        for i in range(workers):
            p = sp.Popen([binaries[i % 2], "-d", repo, "put", "main", root, "k"],
                         stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.PIPE)
            contenders.append(p)
            p.stdin.write(str(i).encode())
            p.stdin.flush()
        for p in contenders:
            p.stdin.close()
            p.stdin = None
        winners = []
        for i, p in enumerate(contenders):
            out, err = p.communicate(timeout=60)
            if p.returncode == 0:
                assert not err
                winners.append((i, out.strip().decode()))
            else:
                assert (p.returncode, out, err) == (3, b"", b"conflict\n")
    finally:
        for p in contenders:
            if p.poll() is None:
                p.kill()
                p.wait()
    assert len(winners) == 1, winners
    i, tip = winners[0]
    for binary in binaries:
        assert json.loads(ok(binary, repo, "recover")) == {"main": tip}
        assert json.loads(ok(binary, repo, "log", "main")) == [root, tip]
        assert ok(binary, repo, "cat", tip, "k") == str(i).encode()
    assert len(inventory(repo)) == 5  # two snapshots, bucket, blob, journal
    print("mixed CAS", workers, "writers, 1 receipt,", workers - 1, "conflicts")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        sys.exit(__doc__)
    a, b = map(Path.resolve, map(Path, sys.argv[1:]))
    with tempfile.TemporaryDirectory() as tmp:
        parent = Path(tmp)
        lost_receipt(a, b, parent / "one")
        lost_receipt(b, a, parent / "two")
        differential((a, b), parent)
        race((a, b), parent / "race")

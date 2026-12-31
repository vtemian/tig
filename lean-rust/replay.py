"""Paired CPU probes on identical frozen histories. Not a durability benchmark."""
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
BASE = "66453a97ef8af9dafa6b444e900daf698c0a168c7bf3ebf0d38b013f72e07df0"


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def profile(db, binaries):
    def command(engine, *args, data=b""):
        return subprocess.run([binaries[engine], *args], input=data, stdout=subprocess.PIPE,
                              check=True, timeout=30).stdout

    def writer(*args, data=b""):
        return command("rattle", "-d", db, *args, data=data).decode("ascii").strip()

    expected = {}
    for line in (HERE / "evidence/lean-native-burst.txt").read_text().splitlines():
        if line.startswith("worker tig 100 "):
            fields = line.split()
            expected[int(fields[3])] = fields[9]
    patch = {f"f{i}": str(i).zfill(4096) for i in range(1, 1025)}
    root = writer("init")
    base = writer("snapshot", "main", root, data=json.dumps(patch, separators=(",", ":")).encode())
    assert base == BASE
    for i in range(1, 101):
        assert writer("branch", f"r{i}", base) == base
    targets = [root, base]
    for i in range(101):
        if i:
            tip = writer("put", f"r{i}", base, f"f{i}", data=f"worker{i}".encode())
            assert tip == expected[i]
            targets.append(tip)
        if i % 25:
            continue
        stream = b"".join((db / key).read_bytes() for key in targets)
        journal = (db / "journal").read_bytes()
        print("image", i, len(targets), len(journal), len(stream), hashlib.sha256(journal).hexdigest())
        for op, args, data, result in [
            ("head", ["-d", db, "head", "main"], b"", base),
            ("sha256", ["sha256"], stream, hashlib.sha256(stream).hexdigest()),
        ]:
            times = {key: [] for key in binaries}
            for engine in ("rattle", "lean", "lean", "rattle") * 2:
                start = cpu()
                out = command(engine, *args, data=data)
                times[engine].append(round(1e6 * (cpu() - start)))
                assert out == (result + "\n").encode()
            for engine, samples in times.items():
                print("cpu_us", i, op, engine, median(samples), *samples, flush=True)
        assert journal == (db / "journal").read_bytes()
    refs = json.loads(writer("recover"))
    assert refs == {"main": base, **{f"r{i}": expected[i] for i in range(1, 101)}}
    print("verified all receipts and frozen probes")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("usage: python3 replay.py RATTLE LEAN")
    os.environ["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory() as work:
        profile(Path(work) / "db", dict(zip(("rattle", "lean"), sys.argv[1:])))

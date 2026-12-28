"""Replay a synthetic capture without SQLite. Run on the same core for both engines."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
from time import perf_counter_ns as clock


def measure(command, exchanges):
    def cpu():
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return round((usage.ru_utime + usage.ru_stime) * 1e9)

    before = cpu()
    start = clock()
    for payload, expected in exchanges:
        result = subprocess.run(command, input=payload, capture_output=True, check=True, timeout=30)
        if expected is not None and result.stdout != expected:
            raise RuntimeError("replay diverged from captured Rattle decisions")
    return [clock() - start, cpu() - before]


def replay(source, rounds, kernel, runner, native):
    pairs = [(bytes.fromhex(x), bytes.fromhex(y)) for x, y in json.loads(source)]
    if not pairs or rounds < 1:
        raise ValueError("need a capture and at least one sample")
    request, reply = (b"".join(group) for group in zip(*pairs))
    cases = {"true": (["/bin/true"], [(b"", b"")]),
             "python": ([sys.executable, "-c", "pass"], [(b"", b"")]),
             "version": ([runner, "--version"], [(b"", None)])}
    engines = {"qemu": [runner, kernel]}
    if native:
        engines["native"] = [kernel]
    for engine, command in engines.items():
        cases[engine + "_split"] = (command, pairs)
        cases[engine + "_batch"] = (command, [(request, reply)])
        cases[engine + "_x32"] = (command, [(request * 32, reply * 32)])
    start = datetime.now(timezone.utc).isoformat()
    for args in cases.values():
        measure(*args)
    samples = []
    for trial in range(rounds):
        names = list(cases)
        if trial % 2:
            names.reverse()
        samples.append({k: measure(*cases[k]) for k in names})
    return dict(utc=start, platform=platform.platform(), affinity=sorted(os.sched_getaffinity(0)),
                load=os.getloadavg(), python=platform.python_version(), QEMU_CPU=os.getenv("QEMU_CPU"),
                kernel=sha256(Path(kernel).read_bytes()).hexdigest(),
                runner=sha256(Path(runner).read_bytes()).hexdigest(),
                capture=sha256(source).hexdigest(), sizes=[len(x) for x, _ in pairs],
                decisions=reply.hex(), units=["wall_ns", "child_cpu_ns"], samples=samples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("--rounds", type=int, default=30)
    parser.add_argument("--native", action="store_true", help="also run natively on x86-64")
    args = parser.parse_args()
    print(json.dumps(replay(args.capture.read_bytes(), args.rounds, os.environ["TIG_KERNEL"],
                            os.environ["TIG_RUNNER"], args.native)))

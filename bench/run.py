"""Linux benchmark runner. Emit one JSON record per successful measured case."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import shutil
import sqlite3
import subprocess as sp
import sys
import tempfile
import threading
from time import perf_counter_ns as clock

from .common import ROOT, check, git, revision
from .workload import Workload


def tree_rss(pid):
    """Sample all processes below the driver, excluding this monitor."""
    pending = {pid}
    seen = {os.getpid()}
    pages = 0
    while pending:
        task = pending.pop()
        if task in seen:
            continue
        seen.add(task)
        proc = Path("/proc") / str(task)
        try:
            pages += int((proc / "statm").read_text().split()[1])
            for children in (proc / "task").glob("*/children"):
                try:
                    pending.update(map(int, children.read_text().split()))
                except ProcessLookupError:
                    pass
                except FileNotFoundError:
                    pass
        except (FileNotFoundError, ProcessLookupError):
            pass
    return pages * os.sysconf("SC_PAGE_SIZE")


def monitor(pid, pipe):
    peak, samples = 0, 0
    pipe.send(tree_rss(pid))
    while not pipe.poll(0.01):
        peak = max(peak, tree_rss(pid))
        samples += 1
    pipe.send((peak, samples))


def concurrent(work, agents):
    ctx = mp.get_context("fork")
    parent, child = ctx.Pipe()
    sampler = ctx.Process(target=monitor, args=(os.getpid(), child), daemon=True)
    sampler.start()
    child.close()
    baseline = parent.recv()
    epoch = []
    barrier = threading.Barrier(agents, action=lambda: epoch.append(clock()), timeout=60)

    def publish(i):
        barrier.wait()
        start = clock()
        tip = work.edit(i)
        end = clock()
        return dict(start_ns=start - epoch[0], latency_ns=end - start, tip=tip)

    try:
        with ThreadPoolExecutor(agents) as pool:
            rows = list(pool.map(publish, range(agents)))
    finally:
        parent.send("done")
        peak, samples = parent.recv()
        sampler.join()
        parent.close()
    elapsed = max(r["start_ns"] + r["latency_ns"] for r in rows)
    return dict(edits=rows, wall_ns=elapsed, rate=1e9 * agents / elapsed,
                baseline_rss=baseline, peak_sampled_rss=max(peak, baseline), samples=samples)


def case(engine, agents, refs, files, size):
    check(0 < agents <= min(refs, files) and size >= 32, "invalid dimensions")
    with tempfile.TemporaryDirectory() as path:
        stat = os.statvfs(path)
        check(stat.f_favail > (agents + 4) * files + 2 * refs, "insufficient inodes")
        check(shutil.disk_usage(path).free > (agents + 8) * files * max(size, 4096),
              "insufficient free disk")
        w = Workload(path, engine, files, size)
        stages = {}

        def measure(name, operation, *args):
            start = clock()
            operation(*args)
            elapsed = clock() - start
            stages[name] = dict(ns=elapsed, **w.footprint())

        measure("seed", w.seed)
        measure("refs", w.refs, refs)
        measure("checkout", w.checkout, agents)
        check(stages["seed"]["objects"] == stages["checkout"]["objects"], "objects copied")
        timing = concurrent(w, agents)
        stages["edits"] = w.footprint()
        edits = [r["tip"] for r in timing["edits"]]
        merges = []
        current = w.base
        for tip in edits:
            start = clock()
            current = w.merge(current, tip)
            merges.append(dict(tip=current, latency_ns=clock() - start))
        stages["merged"] = w.footprint()
        check(stages["merged"]["objects"]["blob"] == files + agents, "blob count")
        w.verify(refs, edits, [r["tip"] for r in merges])
        return dict(engine=engine, agents=agents, refs=refs, files=files, size=size,
                    base=w.base, stages=stages, merges=merges, verified=True, **timing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files", type=int, default=4096)
    parser.add_argument("--size", type=int, default=16384)
    parser.add_argument("--refs", type=int, default=1000)
    parser.add_argument("--agents", type=int, nargs="+", default=[1, 10, 100])
    parser.add_argument("--rounds", type=int, default=1)
    args = parser.parse_args()
    check(not git(ROOT, "status", "--porcelain"), "benchmark requires a clean checkout")
    rev = revision()
    env = dict(revision=rev, git=git(ROOT, "--version"), python=platform.python_version(),
               sqlite=sqlite3.sqlite_version, platform=platform.platform(),
               affinity=sorted(os.sched_getaffinity(0)),
               filesystem=sp.check_output(["stat", "-f", "-c", "%T",
                                           tempfile.gettempdir()]).decode().strip())
    for trial in range(args.rounds):
        for i, count in enumerate(args.agents):
            engines = ["tig", "git"] if (trial + i) % 2 == 0 else ["git", "tig"]
            for engine in engines:
                started = datetime.now(timezone.utc).isoformat()
                load = os.getloadavg()
                print(started, engine, count, trial, file=sys.stderr, flush=True)
                result = case(engine, count, args.refs, args.files, args.size)
                check(revision() == rev and not git(ROOT, "status", "--porcelain"),
                      "revision changed")
                print(json.dumps(dict(**env, **result, trial=trial, utc=started, load=load)),
                      flush=True)


if __name__ == "__main__":
    main()

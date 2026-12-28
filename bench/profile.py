"""Attribute instrumented Tig puts separately from uninstrumented paired cases."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns as clock

from .common import ENV, ROOT, check, git, revision
from .run import concurrent
from .workload import Workload, branch, content, key, manifest_id
from tigstore.repo import repository


def breakdown(trace, start, end):
    t, c = trace["marks"], trace["cost"]
    timeline = [start, *(t[k] for k in ("entered", "opening", "begin", "acquired",
                                       "commit", "released", "finished")), end]
    check(timeline == sorted(timeline), "unordered transaction trace")
    kernel = sum(ns for _, _, ns in trace["calls"])
    other = t["commit"] - t["acquired"] - c["links"] - c["sql"] - kernel
    prefetch = c.get("prefetch", 0)
    spans = dict(launch=t["entered"] - start, setup=t["opening"] - t["entered"],
                 open=t["begin"] - t["opening"] - prefetch, prefetch=prefetch,
                 wait=t["acquired"] - t["begin"],
                 sql=c["sql"], links=c["links"], kernel=kernel, other=other,
                 commit=t["released"] - t["commit"], finish=end - t["released"])
    check(min(spans.values()) >= 0 and sum(spans.values()) == end - start,
          "overlapping or incomplete time accounting")
    return dict(ns=spans, hold=t["released"] - t["acquired"], calls=trace["calls"],
                queries=c["queries"], buckets=c["buckets"], cpu_ns=trace["cpu_ns"])


class Profile(Workload):
    def edit(self, i):
        cmd = [sys.executable, "-m", "bench.trace", "-d", self.db, "put",
               branch(i), self.base, key(i)]
        data = content(i, self.size, edited=True)
        start = clock()
        p = subprocess.run(cmd, input=data, capture_output=True, timeout=180, env=ENV, cwd=ROOT)
        end = clock()
        check(not p.returncode, p.stderr[-500:])
        trace = json.loads(p.stderr)
        self.samples[i] = breakdown(trace, start, end)
        if i == 0:
            self.capture = trace["requests"]
        return p.stdout.decode().strip()

    def verify_puts(self, refs, tips):
        expected = {branch(i): self.base for i in range(refs)}
        expected.update({branch(i): tip for i, tip in enumerate(tips)})
        expected["main"] = self.base
        base = {key(i): manifest_id("tig", content(i, self.size)) for i in range(self.files)}
        with repository(self.db) as r:
            check(r.recover() == expected, "replayed refs")
            check(r.objects.entries(self.base) == base, "seed")
            for i, tip in enumerate(tips):
                delta = {key(i): manifest_id("tig", content(i, self.size, edited=True))}
                check(r.objects.snapshot(tip)[0] == [self.base] and
                      r.objects.entries(tip) == base | delta, ("manifest", i))

    def burst(self, refs, count):
        self.samples = [None] * count
        timing = concurrent(self, count)
        self.verify_puts(refs, [edit["tip"] for edit in timing["edits"]])
        for edit, sample in zip(timing["edits"], self.samples, strict=True):
            check(sum(sample["ns"].values()) <= edit["latency_ns"], "trace outside edit")
            edit.update(sample)
        return timing


def profile(counts, rounds, files, size, refs, capture):
    check(min(counts) > 0 and max(counts) <= min(files, refs), "invalid agent count")
    rev = revision()
    env = dict(revision=rev, affinity=sorted(os.sched_getaffinity(0)), files=files,
               size=size, refs=refs, kernel=sha256(Path(ENV["TIG_KERNEL"]).read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory() as path:
        work = Profile(path, "tig", files, size)
        work.seed()
        work.refs(refs)
        # Closed rollback-journal database, no live connections across copies.
        seed = Path(path) / "seed"
        shutil.copyfile(work.db, seed)
        for trial in range(rounds):
            for count in (counts if trial % 2 == 0 else reversed(counts)):
                shutil.copyfile(seed, work.db)
                started = datetime.now(timezone.utc).isoformat()
                load = os.getloadavg()
                timing = work.burst(refs, count)
                if capture and not trial and count == counts[0]:
                    Path(capture).write_text(json.dumps(work.capture) + "\n")
                check(rev == revision() and not git(ROOT, "status", "--porcelain"), "revision")
                yield dict(**env, utc=started, load=load, agents=count, trial=trial,
                           base=work.base, verified=True, **timing)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--agents", type=int, nargs="+", default=[10, 100])
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--files", type=int, default=4096)
    parser.add_argument("--size", type=int, default=16384)
    parser.add_argument("--refs", type=int, default=1000)
    parser.add_argument("--capture", help="save one synthetic put's kernel exchanges for replay")
    args = parser.parse_args()
    check(not git(ROOT, "status", "--porcelain"), "clean checkout required")
    for result in profile(args.agents, args.rounds, args.files, args.size,
                          args.refs, args.capture):
        print(json.dumps(result), flush=True)

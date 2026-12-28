"""Audit the recorded revisions and render the per-round performance table."""
from hashlib import sha256
from itertools import product
import json
import math
from statistics import median

from .common import GIT, ROOT, check, run


def rows(name):
    with (ROOT / "evidence" / name).open() as source:
        return [json.loads(line) for line in source]


def audit():
    tests = json.loads((ROOT / "evidence/proof.json").read_text())["runs"]
    for proof in tests:
        for path, digest in proof["source_sha256"].items():
            data = run(ROOT, [*GIT, "show", proof["revision"] + ":" + path])
            check(sha256(data).hexdigest() == digest, (path, "historical digest"))
            if proof == tests[-1]:
                check(sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                      (path, "current proof inputs differ"))
        check(proof["stdout"].encode() == (ROOT / "tigstore/decisions.txt").read_bytes(),
              "kernel table changed")
        check(proof["status"] == 0, "proof status")
    engines = ["tig", "git"]
    faults = rows("faults.jsonl")
    scenarios = ["overlap", "before", "after", "corrupt", "missing"]
    check(sorted((d["engine"], d["fault"]) for d in faults) == sorted(product(engines, scenarios)),
          "fault coverage")
    for d in faults:
        check(d["revision"] == tests[1]["revision"], "fault revision")
        if "head" in d:
            check((d["head"] == d["base"]) == (d["fault"] == "before"), "restart head")
        else:
            check(d.get("conflict") or d.get("detected"), "fault went unnoticed")
    cases = rows("cases.jsonl")
    check(sorted((c["trial"], c["agents"], c["engine"]) for c in cases) ==
          sorted(product(range(2), [1, 10, 100], engines)), "benchmark coverage")
    seen = {}
    for c in cases:
        check(c["verified"] and c["revision"] == tests[0]["revision"], "case revision")
        n, stages = c["agents"], c["stages"]
        check(n == len(c["edits"]) == len(c["merges"]), "incomplete sample")
        check((c["refs"], c["files"], c["size"]) == (1000, 4096, 16384), "dimensions")
        check(stages["seed"]["objects"] == stages["refs"]["objects"], "ref objects")
        check(stages["merged"]["objects"]["blob"] == n + c["files"], "blob reuse")
        end = max(row["start_ns"] + row["latency_ns"] for row in c["edits"])
        check(end == c["wall_ns"] and math.isclose(c["rate"], n * 1e9 / end), "rate")
        ids = [c["base"]] + [row["tip"] for row in c["edits"] + c["merges"]]
        check(seen.setdefault((c["engine"], n), ids) == ids, "nondeterministic IDs")
    return cases


def render(cases):
    print("| Agents | Engine | Round | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |")
    print("| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for c in sorted(cases, key=lambda x: (x["agents"], x["engine"], x["trial"])):
        n = c["agents"]
        times = sorted(row["latency_ns"] / 1e6 for row in c["edits"])
        merges = sum(row["latency_ns"] for row in c["merges"]) / 1e9
        print(f"| {n} | {c['engine']} | {c['trial'] + 1} | {median(times):.2f} | "
              f"{times[math.ceil(0.95 * n) - 1]:.2f} | {c['rate']:.2f} | {merges:.2f} | "
              f"{c['peak_sampled_rss'] / 2**20:.1f} |")


if __name__ == "__main__":
    render(audit())

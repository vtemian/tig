"""Audit the recorded revisions and render the per-round performance table."""
from hashlib import sha256
from itertools import product
import json
import math
from statistics import median

from .common import GIT, ROOT, check, run
from .profile_report import DATA, audit_profile, audit_sources, render_profile


def rows(name):
    with (ROOT / "evidence" / name).open() as source:
        return [json.loads(line) for line in source]


def audit_proofs(manifest, current):
    for proof in manifest["runs"]:
        for path, digest in proof["source_sha256"].items():
            data = run(ROOT, [*GIT, "show", proof["revision"] + ":" + path])
            check(sha256(data).hexdigest() == digest, (path, "historical digest"))
            # The optimized adapter has its own revision and digest check.
            if proof == current and not path.startswith("tigstore/"):
                check(sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                      (path, "current proof inputs differ"))
        check(proof["stdout"].encode() == (ROOT / "tigstore/decisions.txt").read_bytes(),
              "kernel table changed")
        check(proof["status"] == 0, "proof status")


def audit_cases(prefix, case_revision, fault_revision, rounds, seen):
    engines = ["tig", "git"]
    faults = rows(prefix + "faults.jsonl")
    scenarios = ["overlap", "before", "after", "corrupt", "missing"]
    check(sorted((d["engine"], d["fault"]) for d in faults) == sorted(product(engines, scenarios)),
          "fault coverage")
    for d in faults:
        check(d["revision"] == fault_revision, "fault revision")
        if "head" in d:
            check((d["head"] == d["base"]) == (d["fault"] == "before"), "restart head")
        else:
            check(d.get("conflict") or d.get("detected"), "fault went unnoticed")
    cases = rows(prefix + "cases.jsonl")
    check(sorted((c["trial"], c["agents"], c["engine"]) for c in cases) ==
          sorted(product(range(rounds), [1, 10, 100], engines)), "benchmark coverage")
    for c in cases:
        check(c["verified"] and c["revision"] == case_revision, "case revision")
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


def audit():
    old = json.loads((ROOT / "evidence/proof.json").read_text())
    new = json.loads((ROOT / "evidence/refinement.json").read_text())
    measured, current = new["runs"]
    profile = json.loads((DATA / "manifest.json").read_text())
    audit_sources(profile, current, new["rattle"])
    check(old["rattle"] == new["rattle"], "toolchain revision")
    audit_proofs(old, None)
    audit_proofs(new, current)
    sources = run(ROOT, [*GIT, "ls-files", "src", "proofs", "specs", "tigstore"])
    check(set(sources.decode().splitlines()) <= current["source_sha256"].keys(),
          "unrecorded kernel or adapter source")
    for path, digest in current["source_sha256"].items():
        if not path.startswith("proofs/"):
            check(measured["source_sha256"][path] == digest, (path, "benchmark mismatch"))
    for name, digest in new["evidence_sha256"].items():
        check(sha256((ROOT / "evidence" / name).read_bytes()).hexdigest() == digest, name)
    tests = new["tests"]
    tree = run(ROOT, [*GIT, "rev-parse", tests["revision"] + "^{tree}"]).decode().strip()
    check(tree == tests["tree"] and tests["status"] == 0, "test revision")
    check(tests["kernel"] == current["output_sha256"]["kernel"], "test executable")

    # Compare every seed, independent edit and ordered merge across revisions.
    seen = {}
    earlier, later = old["runs"]
    historical = audit_cases("", earlier["revision"], later["revision"], 2, seen)
    live = audit_cases("refined-", measured["revision"], measured["revision"], 1, seen)
    return historical, live, audit_profile(profile, seen)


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
    historical, live, profile = audit()
    render_profile(*profile)
    print("Original Rattle executable benchmark")
    render(live)
    print("Historical decision table")
    render(historical)

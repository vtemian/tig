"""Audit the recorded revisions and render the per-round performance table."""
from hashlib import sha256
from itertools import product
import json
import math
from statistics import median

from .common import GIT, ROOT, check, git, run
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


def audit_faults(faults, revision, outcomes):
    scenarios = ["overlap", "before", "after", "corrupt", "missing"]
    keys = [(d["engine"], d["fault"]) for d in faults]
    check(sorted(keys) == sorted(product(("tig", "git"), scenarios)), "fault coverage")
    for (engine, fault), d in zip(keys, faults):
        check(d["revision"] == revision, "fault revision")
        if fault in ("before", "after"):
            check((d["head"] == d["base"]) == (fault == "before"), "restart head")
            check(d["restart_check_ns"] > 0, "restart duration")
            blocked = engine == "git" and fault == "before"
            expected = ("lock-blocked", 2) if blocked else ("published", 0)
            check((d["resume"], d["locks"]) == expected, "restart publication")
        elif fault == "overlap":
            check(d["conflict"] and len({d["base"], d["unchanged"], d["incoming"]}) == 3,
                  "competing edits")
        else:
            check(d["detected"], "fault went unnoticed")
        result = {k: v for k, v in d.items() if k not in ("revision", "restart_check_ns")}
        check(outcomes.setdefault((engine, fault), result) == result, "fault outcomes changed")


def audit_cases(cases, case_revision, rounds, seen, counts=(1, 10, 100)):
    order = []
    for trial in range(rounds):
        for i, count in enumerate(counts):
            engines = ("git", "tig") if (trial + i) % 2 else ("tig", "git")
            order.extend((trial, count, engine) for engine in engines)
    check([(c["trial"], c["agents"], c["engine"]) for c in cases] == order,
          "benchmark coverage or order")
    for c in cases:
        check(c["verified"] and c["revision"] == case_revision, "case revision")
        n, stages = c["agents"], c["stages"]
        check(n == len(c["edits"]) == len(c["merges"]), "incomplete sample")
        check((c["refs"], c["files"], c["size"]) == (1000, 4096, 16384), "dimensions")
        check(stages["seed"]["objects"] == stages["refs"]["objects"] ==
              stages["checkout"]["objects"], "ref or checkout objects")
        check(stages["edits"]["objects"]["blob"] == stages["merged"]["objects"]["blob"] ==
              n + c["files"], "blob reuse")
        if c["engine"] == "tig":
            check(stages["checkout"]["allocated"] == stages["refs"]["allocated"],
                  "unexpected checkout")
        end = max(row["start_ns"] + row["latency_ns"] for row in c["edits"])
        check(end == c["wall_ns"] and math.isclose(c["rate"], n * 1e9 / end), "rate")
        ids = [c["base"]] + [row["tip"] for row in c["edits"] + c["merges"]]
        check(seen.setdefault((c["engine"], n), ids) == ids, "nondeterministic IDs")
    return cases


def audit_paired(profile, arm, seen, outcomes):
    paired = json.loads((DATA / "paired.json").read_text())
    check(paired["profile_sha256"] == sha256((DATA / "manifest.json").read_bytes()).hexdigest(),
          "profile identity")
    check(paired["kernel"] == profile["measured_kernel"] and paired["runner"] == arm["runner"]
          and paired["QEMU_CPU"] == arm["QEMU_CPU"], "paired executable")
    revisions = profile["revisions"]
    binaries = (profile["recheck"]["output_sha256"]["kernel"], paired["kernel"])
    for test, kernel in zip(paired["tests"], binaries, strict=True):
        rev = test["revision"]
        check(test["status"] == 0 and test["kernel"] == kernel and
              test["tree"] == git(ROOT, "rev-parse", rev + "^{tree}"), "test identity")
        git(ROOT, "diff", "--exit-code", revisions["final"], rev, "--",
            "src", "proofs", "specs", "tig", "tigstore")

    hashes = paired["data_sha256"].copy()

    def load(name):
        check(sha256((DATA / name).read_bytes()).hexdigest() == hashes.pop(name), name)
        return rows("profile/" + name)

    results = {}
    for stage in ("pre", "post", "final"):
        revision = revisions["controls" if stage == "pre" else stage]
        if stage != "pre":
            audit_faults(load(stage + "-faults.jsonl"), revision, outcomes)
        cases = audit_cases(load(stage + "-cases.jsonl"), revision,
                            2 if stage == "post" else 1, seen, (10, 100))
        if stage != "post":
            # Separate invocations both start at trial zero. Renumber for display only.
            reverse = audit_cases(load(stage + "-reverse.jsonl"), revision, 1, seen, (100, 10))
            cases.extend(c | {"trial": 1} for c in reverse)
        for case in cases:
            check(all(case[k] == arm[k] for k in ("platform", "python", "affinity")),
                  "paired host")
            check(case["git"] == "git version 2.43.0" and case["sqlite"] == "3.45.1" and
                  case["filesystem"] == "ext2/ext3", "paired environment")
        results[stage] = cases
    check(not hashes, "unexamined paired data")
    return results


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
    seen, outcomes = {}, {}
    earlier, later = old["runs"]
    audit_faults(rows("faults.jsonl"), later["revision"], outcomes)
    audit_faults(rows("refined-faults.jsonl"), measured["revision"], outcomes)
    historical = audit_cases(rows("cases.jsonl"), earlier["revision"], 2, seen)
    live = audit_cases(rows("refined-cases.jsonl"), measured["revision"], 1, seen)
    controls, traces = audit_profile(profile, seen)
    paired = audit_paired(profile, controls[0], seen, outcomes)
    return historical, live, controls, traces, paired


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
    historical, live, controls, traces, paired = audit()
    render_profile(controls, traces)
    for stage, cases in paired.items():
        print("Paired CLI", stage)
        render(cases)
    print("Original Rattle executable benchmark")
    render(live)
    print("Historical decision table")
    render(historical)

"""Verify the writer traces and paired, storage-free launch controls."""
from hashlib import sha256
from itertools import product
import json
import math
from statistics import median

from .common import ROOT, check, git


DATA = ROOT / "evidence/profile"
STAGES = ("pre", "fused", "warm", "post")
COUNTS = (10, 100)
LOCKED = ("kernel", "links", "sql", "other", "commit")


def audit_sources(manifest, verified, rattle):
    rev = manifest["revisions"]
    check(manifest["verified"] == verified["revision"], "proof baseline")
    check(manifest["measured_kernel"] == verified["output_sha256"]["kernel"], "executable")
    proof = manifest["recheck"]
    check(proof["revision"] == rev["post"] and proof["status"] == 0 and
          proof["rattle"] == rattle and proof["tool_sha256"] == verified["tool_sha256"],
          "native recheck")
    # Keep every Rattle input and the actual paired drivers fixed at each step.
    fixed = [p for p in verified["source_sha256"] if not p.startswith("tigstore/")]
    for revision in rev.values():
        git(ROOT, "diff", "--exit-code", manifest["verified"], revision, "--",
            "src", "proofs", "specs", "tigstore/decisions.txt", *fixed)
    git(ROOT, "diff", "--exit-code", manifest["verified"], rev["controls"], "--", "tigstore")
    git(ROOT, "diff", "--exit-code", rev["controls"], rev["pre"], "--", "tigstore")
    sources = manifest["source_sha256"]
    paths = git(ROOT, "ls-files", "tig", "tigstore", "bench/launch.py", "bench/profile.py",
                "bench/trace.py", "tests/test_batch.py", "tests/test_profile.py")
    check(set(paths.splitlines()) == sources.keys(), "unrecorded profile input")
    for path, digest in sources.items():
        check(sha256((ROOT / path).read_bytes()).hexdigest() == digest, (path, "profile source"))
    git(ROOT, "diff", "--exit-code", rev["final"], "--", *sources)


def audit_controls(controls, capture, kernel):
    pairs = [(bytes.fromhex(x), bytes.fromhex(y)) for x, y in json.loads(capture)]
    sizes = [len(x) for x, _ in pairs]
    reply = b"".join(y for _, y in pairs).hex()
    check(sizes == [56, 6648, 144] and [x[0] for x, _ in pairs] == [5, 1, 2] and
          reply == "0102020201", "unexpected put")
    for c, arch in zip(controls, ("aarch64", "x86_64"), strict=True):
        check(arch in c["platform"] and c["QEMU_CPU"] == "max" and c["kernel"] == kernel and
              c["capture"] == sha256(capture).hexdigest() and c["sizes"] == sizes and
              c["decisions"] == reply, "replay identity")
        check(c["units"] == ["wall_ns", "child_cpu_ns"] and len(c["samples"]) == 30,
              "control coverage")
        engines = ["qemu", "native"] if arch == "x86_64" else ["qemu"]
        keys = {"true", "python", "version"}
        keys.update(f"{e}_{k}" for e in engines for k in ("split", "batch", "x32"))
        for sample in c["samples"]:
            check(keys == sample.keys() and all(w > 0 and cpu >= 0 for w, cpu in sample.values()),
                  "control sample")


def audit_edit(row, stage):
    t = row["ns"]
    fields = {*LOCKED, "launch", "setup", "open", "wait", "finish"}
    if stage == "post":
        fields.add("prefetch")
    check(t.keys() == fields and min(t.values()) >= 0 and sum(t.values()) <= row["latency_ns"],
          "time accounting")
    check(row["hold"] == sum(t[key] for key in LOCKED), "lock accounting")
    ops = [5, 1, 2] if stage == "pre" else [5]
    check([op for op, _, _ in row["calls"]] == ops and
          all(size > 0 and ns > 0 for _, size, ns in row["calls"]) and
          sum(ns for _, _, ns in row["calls"]) == t["kernel"], "verdict calls")
    check(len(row["cpu_ns"]) == 2 and min(row["cpu_ns"]) >= 0, "CPU accounting")


def audit_profile(manifest, seen):
    digests = manifest["data_sha256"]
    check(digests.keys() == {"trace.jsonl", "launch.jsonl", "put.json"}, "profile artifacts")
    for name, digest in digests.items():
        check(sha256((DATA / name).read_bytes()).hexdigest() == digest, name)
    controls = list(map(json.loads, (DATA / "launch.jsonl").read_text().splitlines()))
    kernel = manifest["measured_kernel"]
    audit_controls(controls, (DATA / "put.json").read_bytes(), kernel)
    stages = {manifest["revisions"][s]: s for s in STAGES}
    traces = list(map(json.loads, (DATA / "trace.jsonl").read_text().splitlines()))
    keys = [(stages[c["revision"]], c["agents"], c["trial"]) for c in traces]
    check(sorted(keys) == sorted(product(STAGES, COUNTS, range(2))), "trace coverage")
    grouped = {(s, n): [] for s, n in product(STAGES, COUNTS)}
    for (stage, n, trial), c in sorted(zip(keys, traces)):
        check(c["verified"] and c["kernel"] == kernel and c["affinity"] == [9, 10, 11] and
              (c["refs"], c["files"], c["size"]) == (1000, 4096, 16384), "trace inputs")
        ids = [c["base"]] + [e["tip"] for e in c["edits"]]
        check(ids == seen["tig", n][:n+1], "trace snapshot IDs")
        end = max(e["start_ns"] + e["latency_ns"] for e in c["edits"])
        check(end == c["wall_ns"] and math.isclose(c["rate"], n * 1e9 / end), "trace wall")
        for edit in c["edits"]:
            audit_edit(edit, stage)
        grouped[stage, n].append(c)
    return controls, grouped


def render_profile(controls, grouped):
    print("Storage-free replay, median wall and child CPU ms (deltas paired within trial)")
    for control in controls:
        samples = control["samples"]
        print(control["platform"])
        deltas = [("qemu_split", "qemu_batch"), ("qemu_x32", "qemu_batch")]
        if "native_batch" in samples[0]:
            deltas.append(("qemu_batch", "native_batch"))
        for key, base in [(key, None) for key in samples[0]] + deltas:
            values = [median(s[key][i] - (s[base][i] if base else 0) for s in samples)
                      for i in range(2)]
            print(key if not base else f"{key} - {base}", *(f"{v/1e6:.3f}" for v in values))
    print("Trace medians (ms), followed by both instrumented rates")
    print("stage agents launch+setup wait hold", *LOCKED, "childCPU rates")
    for (stage, n), trials in grouped.items():
        edits = [e for c in trials for e in c["edits"]]
        times = [median(e["ns"]["launch"] + e["ns"]["setup"] for e in edits),
                 median(e["ns"]["wait"] for e in edits), median(e["hold"] for e in edits)]
        times.extend(median(e["ns"][k] for e in edits) for k in LOCKED)
        times.append(median(e["cpu_ns"][1] for e in edits))
        print(stage, n, *(f"{v/1e6:.2f}" for v in times), *(f"{c['rate']:.2f}" for c in trials))

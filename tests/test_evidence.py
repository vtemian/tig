import json
import unittest

from bench.profile_report import DATA, audit_controls, audit_edit
from bench.report import audit_cases, audit_faults, audit_paired, rows


class Evidence(unittest.TestCase):
    def test_reverse_round_must_reproduce_every_id(self):
        seen = {}
        pre = rows("profile/pre-cases.jsonl")
        reverse = rows("profile/pre-reverse.jsonl")
        rev = pre[0]["revision"]
        audit_cases(pre, rev, 1, seen, (10, 100))
        audit_cases(reverse, rev, 1, seen, (100, 10))
        reverse[0]["merges"][-1]["tip"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "nondeterministic IDs"):
            audit_cases(reverse, rev, 1, seen, (100, 10))

    def test_paired_runner_must_match_profile(self):
        profile = json.loads((DATA / "manifest.json").read_text())
        arm = rows("profile/launch.jsonl")[0]
        with self.assertRaisesRegex(RuntimeError, "paired executable"):
            audit_paired(profile, arm | {"runner": "0" * 64}, {}, {})

    def test_paired_coverage_and_order(self):
        cases = rows("refined-cases.jsonl")
        rev = cases[0]["revision"]
        seen = {}
        audit_cases(cases, rev, 1, seen)
        with self.assertRaisesRegex(RuntimeError, "coverage"):
            audit_cases(cases[1:], rev, 1, seen)
        cases[0], cases[1] = cases[1], cases[0]
        with self.assertRaisesRegex(RuntimeError, "order"):
            audit_cases(cases, rev, 1, seen)

    def test_restart_must_match_prior_snapshot(self):
        faults = rows("refined-faults.jsonl")
        rev = faults[0]["revision"]
        outcomes = {}
        audit_faults(faults, rev, outcomes)
        after = next(d for d in faults if d["engine"] == "tig" and d["fault"] == "after")
        after["head"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "fault outcomes"):
            audit_faults(faults, rev, outcomes)

    def test_trace_accounting(self):
        row = rows("profile/trace.jsonl")[0]["edits"][0]
        audit_edit(row, "pre")
        for field, value in (("hold", 0), ("latency_ns", 1), ("calls", row["calls"][1:])):
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                audit_edit(row | {field: value}, "pre")

    def test_replay_needs_both_engines_and_all_trials(self):
        controls = rows("profile/launch.jsonl")
        put = (DATA / "put.json").read_bytes()
        kernel = json.loads((DATA / "manifest.json").read_text())["measured_kernel"]
        audit_controls(controls, put, kernel)
        controls[1]["samples"][0].pop("native_batch")
        with self.assertRaisesRegex(RuntimeError, "control sample"):
            audit_controls(controls, put, kernel)
        controls[1]["samples"].pop(0)
        with self.assertRaisesRegex(RuntimeError, "control coverage"):
            audit_controls(controls, put, kernel)

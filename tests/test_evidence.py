import json
import unittest

from bench.profile_report import DATA, audit_controls, audit_edit
from bench.report import rows


class Evidence(unittest.TestCase):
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

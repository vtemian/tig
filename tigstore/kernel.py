"""Trusted transport to the Rattle verdict. No fallback on kernel failure."""
import os
from pathlib import Path
import struct
import subprocess


class Damage(Exception):
    pass


class Batch:
    def __init__(self):
        self.payload = bytearray()
        self.tokens = {None: 0, "main": 1}

    def token(self, value):
        # Full string or (kind, bytes) equality, never a truncated digest.
        return self.tokens.setdefault(value, len(self.tokens))

    def words(self, *values):
        try:
            self.payload.extend(struct.pack(f"<{len(values)}Q", *values))
        except struct.error as exc:
            raise Damage("invalid kernel input") from exc

    def execute(self, size):
        default = Path(__file__).resolve().parents[1] / "bazel-bin/kernel"
        command = [os.environ.get("TIG_KERNEL", default)]
        if runner := os.environ.get("TIG_RUNNER"):
            command.insert(0, runner)
        try:
            p = subprocess.run(command, input=self.payload, capture_output=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise Damage(f"cannot run Rattle kernel (see TIG_KERNEL): {exc}") from exc
        if p.returncode or len(p.stdout) != size:
            raise Damage(f"invalid Rattle response (exit {p.returncode}, {len(p.stdout)} bytes)")
        return p.stdout

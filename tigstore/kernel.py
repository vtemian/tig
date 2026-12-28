"""Trusted transport to the Rattle verdict. No fallback on kernel failure."""
from contextlib import contextmanager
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
        self.process = None

    def token(self, value):
        # Full string or (kind, bytes) equality, never a truncated digest.
        return self.tokens.setdefault(value, len(self.tokens))

    def words(self, *values):
        try:
            self.payload.extend(struct.pack(f"<{len(values)}Q", *values))
        except struct.error as exc:
            raise Damage("invalid kernel input") from exc

    @contextmanager
    def started(self):
        """Overlap startup with lock acquisition. The kernel waits for EOF."""
        default = Path(__file__).resolve().parents[1] / "bazel-bin/kernel"
        command = [os.environ.get("TIG_KERNEL", default)]
        if runner := os.environ.get("TIG_RUNNER"):
            command.insert(0, runner)
        try:
            process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)
        except OSError as exc:
            raise Damage(f"cannot start Rattle kernel (see TIG_KERNEL): {exc}") from exc
        with process:
            self.process = process
            try:
                yield self
            finally:
                self.process = None
                if process.poll() is None:
                    # Preparation failed, timed out or was interrupted. The
                    # context closes the pipes and reaps this one-shot child.
                    process.kill()

    def execute(self, size):
        if self.process is None:
            with self.started():
                return self._receive(size)
        return self._receive(size)

    def _receive(self, size):
        try:
            output, _ = self.process.communicate(self.payload, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise Damage(f"cannot run Rattle kernel: {exc}") from exc
        if self.process.returncode or len(output) != size:
            raise Damage(f"invalid Rattle response (exit {self.process.returncode}, "
                         f"{len(output)} bytes)")
        return output

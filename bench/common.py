"""Private, reproducible fixtures for the Git and Tig drivers."""
import os
from pathlib import Path
import subprocess as sp

ROOT = Path(__file__).resolve().parents[1]
GIT = ["git", "-c", "core.fsync=all", "-c", "gc.auto=0", "-c", "index.threads=1",
       "-c", "checkout.workers=1", "-c", "core.preloadindex=false"]
ENV = dict(PATH=os.environ["PATH"], LC_ALL="C", GIT_CONFIG_NOSYSTEM="1",
           GIT_CONFIG_GLOBAL=os.devnull, GIT_AUTHOR_NAME="Fixture",
           GIT_AUTHOR_EMAIL="fixture@example.invalid", GIT_COMMITTER_NAME="Fixture",
           GIT_COMMITTER_EMAIL="fixture@example.invalid",
           GIT_AUTHOR_DATE="2001-01-01T00:00:00Z", GIT_COMMITTER_DATE="2001-01-01T00:00:00Z")

for option in ("TIG_KERNEL", "TIG_RUNNER", "QEMU_CPU"):
    if option in os.environ:
        ENV[option] = os.environ[option]


def run(directory, command, status=0, data=None):
    p = sp.run(command, input=data, capture_output=True, cwd=directory, env=ENV, timeout=180)
    if p.returncode != status:
        raise RuntimeError(command, p.returncode, p.stderr[-500:])
    return p.stdout


def git(directory, *args, **kwargs):
    return run(directory, [*GIT, *args], **kwargs).decode().strip()


def tig(directory, *args, **kwargs):
    return run(directory, [ROOT / "tig", *args], **kwargs).decode().strip()


def revision():
    return git(ROOT, "rev-parse", "HEAD")


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)

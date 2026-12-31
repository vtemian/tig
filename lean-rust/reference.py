"""Audit the proof index against a pinned reference and a fresh Lean check log.

This checks the inventory and axiom dependencies. Comparing the meanings
of the cited statements remains a manual review, as described in COVERAGE.md.
"""

import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REFERENCE = "04943be6d61bb4dcd543f14ed81391f624c81608067e5c93cb322427715a19ae"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inventory(root):
    files = sorted((root / "proofs").glob("*.antt"))
    manifest = "".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  proofs/{path.name}\n"
        for path in files
    )
    if hashlib.sha256(manifest.encode()).hexdigest() != REFERENCE:
        raise ValueError("review the changed Rattle proof sources before updating the index")
    return {path.stem for path in files}


def dependencies(log):
    required = set()
    for path in (HERE / "modules.sh", *HERE.glob("*.lean")):
        required.update(re.findall(r"^#print axioms Tig\.(\S+)$", path.read_text(), re.M))
    seen = set()
    for line in log.splitlines():
        match = re.fullmatch(
            r"'Tig\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",
            line,
        )
        if not match:
            continue
        name, axioms = match.groups()
        if axioms and set(axioms.split(", ")) - ALLOWED:
            raise ValueError(f"{name} has unexpected dependencies {axioms}")
        seen.add(name)
    if seen != required:
        raise ValueError(f"mismatched theorem inventory {sorted(seen ^ required)}")
    return seen


def check(index, modules, checked):
    links = {}
    for line in index.splitlines():
        if line.startswith("#"):
            continue
        module, names, scope = line.split(" | ")
        targets = set(names.split())
        if module in links or not targets or not scope.strip() or targets - checked:
            raise ValueError(f"invalid link {line}")
        links[module] = targets
    if set(links) != modules:
        raise ValueError(f"mismatched source index {sorted(set(links) ^ modules)}")
    return len(set.union(*links.values()))


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: python3 reference.py CHECK_LOG [REFERENCE_ROOT]")
    root = Path(sys.argv[2]) if len(sys.argv) == 3 else HERE.parent
    modules = inventory(root)
    checked = dependencies(Path(sys.argv[1]).read_text())
    linked = check((HERE / "reference.map").read_text(), modules, checked)
    print(f"index checked for {len(modules)} reference modules and {linked} linked statements")
    print(f"axiom lists checked for {len(checked)} Lean declarations")


if __name__ == "__main__":
    main()

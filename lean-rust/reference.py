"""Audit the proof index against a pinned reference and a fresh Lean check log.

This checks the inventory and axiom dependencies. Comparing the meanings
of the cited statements remains a manual review, as described in COVERAGE.md.
"""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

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


# The statement parser is deliberately limited to the exact pinned sources.
# Include indented signatures and goal types that wrap onto the next line.
CONTRACTS = "ca961899cb3f3f292a548c3e16bf5b40f91163967fd128f91f0546a8695a4050"
SIGNATURE = re.compile(r"^[ \t]*pub ([^\s:]+)(?: \{𝓁\})? :\s*([^\s]+)", re.M)


def statements(root, modules):
    files = sorted((root / "specs").glob("*.antt")) + sorted((root / "src").glob("*.rt"))
    manifest = "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n"
        for p in files
    )
    if hashlib.sha256(manifest.encode()).hexdigest() != CONTRACTS:
        raise ValueError("review the changed Rattle code and contracts before updating the index")

    result = {}
    for module in sorted(modules):
        text = (root / "proofs" / f"{module}.antt").read_text()
        for name, head in SIGNATURE.findall(text):
            key = f"{module}.{name}"
            if key in result:
                raise ValueError(f"duplicate declaration {key}")
            result[key] = "generated" if head.endswith("-goal") else "direct"
    expected = {"direct": 431, "generated": 193}
    if Counter(result.values()) != expected:
        raise ValueError(f"check the public signatures against the source {Counter(result.values())}")
    return result


def compare(mapping, sources, checked):
    rows = {}
    for line in mapping.splitlines():
        if line.startswith("#"):
            continue
        module, names, status, targets, scope = line.split(" | ")
        if status not in {"analogue", "partial"} or not scope.strip() or not names.split():
            raise ValueError(f"invalid statement record {line}")
        if not targets.split() or set(targets.split()) - checked:
            raise ValueError(f"unchecked Lean statement in {line}")
        for name in names.split():
            key = f"{module}.{name}"
            if key not in sources or key in rows:
                raise ValueError(f"unknown or duplicate source statement {key}")
            rows[key] = (status, targets, scope)
    return {key: rows.get(key, ("open", "-", "No individual mapping recorded")) for key in sources}


def report(rows, sources, remaining):
    for category in ("direct", "generated"):
        counts = Counter(rows[k][0] for k, kind in sources.items() if kind == category)
        print(f"{category} signatures {sum(counts.values())} "
              f"(analogue {counts['analogue']}, partial {counts['partial']}, open {counts['open']})")
    if remaining:
        for key, (status, targets, scope) in rows.items():
            if status != "analogue":
                print(" | ".join((key, sources[key], status, targets, scope)))


def require_complete(rows):
    missing = sorted(key for key, row in rows.items() if row[0] != "analogue")
    if missing:
        raise ValueError(f"Missing analogues ({len(missing)}) for {', '.join(missing)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("root", nargs="?", type=Path, default=HERE.parent)
    parser.add_argument("--remaining", action="store_true", help="list every partial and open signature")
    parser.add_argument("--require-complete", action="store_true",
                        help="fail if any public signature is open or partial")
    args = parser.parse_args()
    modules = inventory(args.root)
    checked = dependencies(args.log.read_text())
    linked = check((HERE / "reference.map").read_text(), modules, checked)
    print(f"index checked for {len(modules)} reference modules and {linked} linked statements")
    print(f"axiom lists checked for {len(checked)} Lean declarations")
    sources = statements(args.root, modules)
    rows = compare((HERE / "statements.map").read_text(), sources, checked)
    report(rows, sources, args.remaining)
    if args.require_complete:
        require_complete(rows)


if __name__ == "__main__":
    main()

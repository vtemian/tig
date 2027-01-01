#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Reusing the first parent number would lose a merge dependency.
lean -DwarningAsError=true Families.lean
sed 's/a.lookup (utf8 s.second) = some e.second/a.lookup (utf8 s.second) = some e.first/' \
  Families.lean > "$work/BadFamily.lean"
grep -Fq 'a.lookup (utf8 s.second) = some e.first' "$work/BadFamily.lean"
if (cd "$work" && lean BadFamily.lean > family.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/family.log"
grep -Fxq '  e.second = 0' "$work/family.log"
grep -Fxq '  e.first = 0' "$work/family.log"
echo 'caught a second parent bound to the first token'

# The CAS argument must use the first-parent path even for a merge.
lean -DwarningAsError=true Paths.lean
sed 's/tip ≠ s.first/tip ≠ s.second/' Paths.lean > "$work/BadPath.lean"
grep -Fq 'tip ≠ s.second' "$work/BadPath.lean"
if (cd "$work" && lean BadPath.lean > path.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/path.log"
grep -Fxq '  Path f next s.second' "$work/path.log"
grep -Fxq '  Path f next s.first' "$work/path.log"
grep -Fxq '  tip = s.first' "$work/path.log"
echo 'caught a second parent substituted in the stale ID proof'

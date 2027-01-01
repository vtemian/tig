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

# A fresh process computes the tip from journal bytes alone.
lean -DwarningAsError=true WireHistory.lean
sed 's/if r.name == ref then some r.next/if r.name == ref then some r.expected/' \
  WireHistory.lean > "$work/BadTip.lean"
grep -Fq 'if r.name == ref then some r.expected' "$work/BadTip.lean"
if (cd "$work" && lean BadTip.lean > tip.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rfl` failed' "$work/tip.log"
grep -Fq 'then some p.fst.expected' "$work/tip.log"
grep -Fq 'then some (bindEvent p).next' "$work/tip.log"
echo 'caught a restart selecting the CAS input as tip'

# The installed image must supply the bytes needed for the next edge.
lean -DwarningAsError=true StoredHistory.lean
sed 's/stored : g p.row.next = some (snapshot p.target)/stored : g p.row.next = none/' \
  StoredHistory.lean > "$work/BadFile.lean"
grep -Fq 'stored : g p.row.next = none' "$work/BadFile.lean"
if (cd "$work" && lean BadFile.lean > file.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/file.log"
grep -Fxq '  g p.row.next = none' "$work/file.log"
grep -Fxq '  g p.row.next = some (snapshot p.target)' "$work/file.log"
grep -Fxq '  files.stored' "$work/file.log"
echo 'caught a missing snapshot in the installed image'

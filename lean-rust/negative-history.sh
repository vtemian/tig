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

# The visible journal is not necessarily durable after rename.
lean -DwarningAsError=true BothHistories.lean
sed 's/⟨existing,newer⟩/⟨newer,newer⟩/' BothHistories.lean > "$work/BadCut.lean"
if grep -Fq '⟨existing,newer⟩' "$work/BadCut.lean"; then exit 1; fi
if (cd "$work" && lean BadCut.lean > cut.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/cut.log"
grep -Fq 'History start initial (journalBytes (installed p))' "$work/cut.log"
grep -Fq 'durable := prev.live, live := installed p' "$work/cut.log"
echo 'caught a visible journal treated as durable before the final sync'

# Matching the stored stamp twice loses the computed digest comparison.
lean -DwarningAsError=true Renaming.lean
sed 's/Same a b r.calculated s.calculated/Same a b r.calculated s.stamp/' \
  Renaming.lean > "$work/BadStamp.lean"
grep -Fq 'Same a b r.calculated s.stamp' "$work/BadStamp.lean"
if (cd "$work" && lean BadStamp.lean > stamp.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/stamp.log"
grep -Fq 's.stamp == s.stamp' "$work/stamp.log"
grep -Fq 's.stamp == s.calculated' "$work/stamp.log"
echo 'caught a stored stamp substituted for the computed digest'

# Two readers cannot match the second parent against the first.
lean -DwarningAsError=true Correspondence.lean
sed 's/⟨_,second,snd⟩/⟨_,second,fst⟩/' Correspondence.lean > "$work/BadPair.lean"
grep -Fq '⟨_,second,fst⟩' "$work/BadPair.lean"
if (cd "$work" && lean BadPair.lean > pair.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/pair.log"
grep -Fxq '  b.lookup (utf8 u.first) = some s.first' "$work/pair.log"
grep -Fxq '  b.lookup (utf8 u.second) = some s.second' "$work/pair.log"
echo 'caught a different parent used by the second reader'

# A replay must advance to the new ID, even on a one-row journal.
lean -DwarningAsError=true RefReplay.lean
sed 's/then some e.2 else none/then some e.1 else none/' RefReplay.lean > "$work/BadTip.lean"
grep -Fq 'then some e.1 else none' "$work/BadTip.lean"
if (cd "$work" && lean BadTip.lean > tip.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/tip.log"
grep -Fxq '⊢ e.fst = e.snd' "$work/tip.log"
echo 'caught replay advancing to the expected ID'

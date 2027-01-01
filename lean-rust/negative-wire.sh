#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An appended event selects its target, not its CAS input.
lean -DwarningAsError=true WireIndex.lean
sed 's/if q = e.name then e.next else x/if q = e.name then e.expected else x/' \
  WireIndex.lean > "$work/BadHead.lean"
grep -Fq 'if q = e.name then e.expected else x' "$work/BadHead.lean"
if (cd "$work" && lean BadHead.lean > head.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/head.log"
grep -Fq '⊢ (if q = e.name then e.expected' "$work/head.log"
grep -Fq 'if q = e.name then e.next' "$work/head.log"
echo 'caught the old ID used for an appended event'

# Rendering the numeric rows directly would print the newest ID first.
lean -DwarningAsError=true WireReply.lean
sed 's/(ids a q rs).reverse.mapM/(ids a q rs).mapM/' WireReply.lean > "$work/BadOrder.lean"
grep -Fq '(ids a q rs).mapM' "$work/BadOrder.lean"
if (cd "$work" && lean BadOrder.lean > order.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rewrite` failed' "$work/order.log"
grep -Fq 'match List.mapM id (List.map some (wire q es))' "$work/order.log"
grep -Fq 'array (wire q es.reverse)' "$work/order.log"
echo 'caught a newest-first log reply'

# A free name does not authorize a previously unpublished target.
lean -DwarningAsError=true WireCheck.lean
sed 's/then 1 else 0)/then 0 else 1)/' WireCheck.lean > "$work/BadBranch.lean"
grep -Fq 'WireEvent.next then 0 else 1)' "$work/BadBranch.lean"
if (cd "$work" && lean BadBranch.lean > branch.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/branch.log"
grep -Fq 'missing : lastID e.name [] es.reverse = []' "$work/branch.log"
grep -Fq 'e.next then 1 else 0) = if' "$work/branch.log"
echo 'caught reversed branch authorization for a free name'

# Coverage needs every new target, including repeated branch targets.
lean -DwarningAsError=true WireFrame.lean
sed 's/rs.map Entry.next/rs.map Entry.expected/g' WireFrame.lean > "$work/BadTargets.lean"
grep -Fq 'Log.covered rs (rs.map Entry.expected)' "$work/BadTargets.lean"
if (cd "$work" && lean BadTargets.lean > targets.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/targets.log"
grep -Fxq '  r.expected ≠ 0' "$work/targets.log"
grep -Fxq '  r.next = r.expected' "$work/targets.log"
echo 'caught coverage using CAS inputs in place of targets'

# The first parent is the replaced tip, even on a two-parent merge.
lean -DwarningAsError=true WireExtension.lean
sed 's/→ s.first = row.expected/→ s.second = row.expected/' WireExtension.lean > "$work/BadParent.lean"
grep -Fq '→ s.second = row.expected' "$work/BadParent.lean"
if (cd "$work" && lean BadParent.lean > parent.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/parent.log"
grep -Fxq '  utf8 s.first = (event row stamp).expected' "$work/parent.log"
grep -Fxq '  utf8 s.second = utf8 row.expected' "$work/parent.log"
echo 'caught second parent substituted for the replaced tip'

lean -DwarningAsError=true WireSeals.lean
sed 's/field prev ++/field e.next ++/' WireSeals.lean > "$work/BadChain.lean"
grep -Fq 'field e.next ++' "$work/BadChain.lean"
if (cd "$work" && lean BadChain.lean > chain.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/chain.log"
grep -Fq 'checksum (utf8 (lastSeal' "$work/chain.log"
grep -Fq 'error: Type mismatch' "$work/chain.log"
grep -Fq 'field last ++' "$work/chain.log"
echo 'caught a snapshot ID substituted for the previous seal'

lean -DwarningAsError=true Existing.lean
sed 's/line (array (wire (utf8 q) (events v).reverse))/line (array (wire (utf8 q) (events v)))/' \
  Existing.lean > "$work/BadHistory.lean"
grep -Fq 'line (array (wire (utf8 q) (events v)))' "$work/BadHistory.lean"
if (cd "$work" && lean BadHistory.lean > history.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/history.log"
grep -Fq 'v.rows.reverse)).reverse' "$work/history.log"
grep -Fq 'v.rows.reverse)))))' "$work/history.log"
echo 'caught returning log events in reverse order'

lean -DwarningAsError=true ReadSuccess.lean
sed 's/value = some bytes/value = none/' ReadSuccess.lean > "$work/BadReadback.lean"
grep -Fq 'value = none' "$work/BadReadback.lean"
if (cd "$work" && lean BadReadback.lean > readback.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/readback.log"
grep -Fq 'Contents.readFile g id q = some (some bytes)' "$work/readback.log"
grep -Fq 'Contents.readFile g id q = some none' "$work/readback.log"
echo 'caught a successful cat reported as an absent path'

lean -DwarningAsError=true CacheProjection.lean
sed 's/Disk.Exact (b.codec g) db ids/Disk.Exact (b.codec g) db (0::ids)/' \
  CacheProjection.lean > "$work/BadProjection.lean"
grep -Fq 'db (0::ids)' "$work/BadProjection.lean"
if (cd "$work" && lean BadProjection.lean > projection.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/projection.log"
grep -Fxq '  i ∈ ids' "$work/projection.log"
grep -Fxq '  i ∈ 0 :: ids' "$work/projection.log"
echo 'caught a fabricated root in the projected cache'

lean -DwarningAsError=true RecoveredCLI.lean
sed 's/def reply (v : View) := object (refs (journal v)).toList/def reply (_v : View) := object []/' \
  RecoveredCLI.lean > "$work/BadRecovery.lean"
grep -Fq 'def reply (_v : View) := object []' "$work/BadRecovery.lean"
if (cd "$work" && lean BadRecovery.lean > recovery.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/recovery.log"
grep -Fq 'jsonObject v.refs = object (Std.TreeMap.toList (refs (journal v)))' "$work/recovery.log"
grep -Fq 'jsonObject v.refs = reply v' "$work/recovery.log"
echo 'caught a recover response with all refs dropped'

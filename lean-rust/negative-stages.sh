#!/usr/bin/env bash
# A nonempty bucket must check every referenced blob before reservation.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Saved.lean
sed 's/checks ++ (calls ++ tail)/calls ++ (checks ++ tail)/' Saved.lean > "$work/BadSaved.lean"
grep -Fq 'calls ++ (checks ++ tail)' "$work/BadSaved.lean"
if (cd "$work" && lean BadSaved.lean > saved.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/saved.log"
grep -Fq '(check_blobs read)' "$work/saved.log"
grep -Fq 'Trial.Inside dir b (checks ++ (calls ++ tail))' "$work/saved.log"
grep -Fq 'Trial.Inside dir b (calls ++ (checks ++ tail))' "$work/saved.log"
echo 'caught reservation reordered before blob validation'

# A guard mismatch must stop without even one more request.
lean -DwarningAsError=true Submission.lean
sed '/if g.any (· != key)/s/then t = /then t ≠ /' Submission.lean > "$work/BadSubmission.lean"
grep -Fq 'if g.any (· != key) then t ≠ []' "$work/BadSubmission.lean"
if (cd "$work" && lean BadSubmission.lean > submit.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/submit.log"
grep -Fxq '  [] ≠ []' "$work/submit.log"
echo 'caught a required extra request after guard mismatch'

lean -DwarningAsError=true ReviewFields.lean
sed 's/e.seq = rs.length + 1/e.seq = rs.length + 2/' ReviewFields.lean > "$work/BadFrame.lean"
grep -Fq 'e.seq = rs.length + 2' "$work/BadFrame.lean"
if (cd "$work" && lean BadFrame.lean > frame.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/frame.log"
grep -Fq 'rs.length + 2' "$work/frame.log"
grep -Fq 'congrArg Nat.succ (Permit.frame seed prev).left' "$work/frame.log"
echo 'caught a skipped sequence number before the decision'

lean -DwarningAsError=true PublicationDecision.lean
sed 's/code v row s g = 3/code v row s g = 1/' PublicationDecision.lean > "$work/BadGuard.lean"
grep -Fq 'code v row s g = 2 ∨ code v row s g = 1' "$work/BadGuard.lean"
if (cd "$work" && lean BadGuard.lean > guard.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/guard.log"
grep -Fxq '  code v row s g = 3' "$work/guard.log"
grep -Fxq '  code v row s g = 1' "$work/guard.log"
echo 'caught a guard rejection classified as acceptance'

lean -DwarningAsError=true GenesisOrder.lean
sed 's/bytes = idLine (address raw)/bytes = []/' GenesisOrder.lean > "$work/BadGenesis.lean"
grep -Fq 'bytes = [] ∧ ∃ before' "$work/BadGenesis.lean"
if (cd "$work" && lean BadGenesis.lean > genesis.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/genesis.log"
grep -Fxq '  bytes = idLine row.next' "$work/genesis.log"
grep -Fxq '  bytes = []' "$work/genesis.log"
echo 'caught a missing genesis receipt'

lean -DwarningAsError=true BranchDecision.lean
sed 's/"conflict" 3/"conflict" 1/g' BranchDecision.lean > "$work/BadBranch.lean"
grep -Fq 'exit "conflict" 1' "$work/BadBranch.lean"
if (cd "$work" && lean BadBranch.lean > branch.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/branch.log"
grep -Fxq '  status "conflict" = 1' "$work/branch.log"
echo 'caught a branch conflict with ordinary failure status'

lean -DwarningAsError=true BranchReplay.lean
sed 's/exit "conflict" 3/exit "conflict" 0/' BranchReplay.lean > "$work/BadReplay.lean"
grep -Fq 'exit "conflict" 0' "$work/BadReplay.lean"
if (cd "$work" && lean BadReplay.lean > replay.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/replay.log"
grep -Fq 'Rejected answer u exit "conflict" 3' "$work/replay.log"
grep -Fq 'Rejected answer u exit "conflict" 0' "$work/replay.log"
echo 'caught success substituted for a rejected second creator'

lean -DwarningAsError=true EditDecision.lean
sed 's/bytes = idLine p.row.next/bytes = idLine p.row.expected/' EditDecision.lean > "$work/BadEdit.lean"
grep -Fq 'bytes = idLine p.row.expected' "$work/BadEdit.lean"
if (cd "$work" && lean BadEdit.lean > edit.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/edit.log"
grep -Fq 'OrderedInstall.receipt last' "$work/edit.log"
grep -Fq 'bytes = idLine p.row.next ∧ ∃ sync' "$work/edit.log"
grep -Fq 'bytes = idLine p.row.expected ∧ ∃ sync' "$work/edit.log"
echo 'caught the old ID used as an edit receipt'

lean -DwarningAsError=true PatchDecision.lean
sed 's/xs.map Trial.raw = Trial.blobs edits ∧ Probe.Stage/xs.map Trial.raw = [] ∧ Probe.Stage/' \
  PatchDecision.lean > "$work/BadPatch.lean"
grep -Fq 'xs.map Trial.raw = [] ∧ Probe.Stage' "$work/BadPatch.lean"
if (cd "$work" && lean BadPatch.lean > patch.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/patch.log"
grep -Fxq '  List.map Trial.raw xs = Trial.blobs edits' "$work/patch.log"
grep -Fxq '  List.map Trial.raw xs = []' "$work/patch.log"
echo 'caught a patch omitting all blob reservations'

lean -DwarningAsError=true MergeDecision.lean
sed 's/g = some p.row.next/g = some id/' MergeDecision.lean > "$work/BadMerge.lean"
grep -Fq 'g = none ∨ g = some id' "$work/BadMerge.lean"
if (cd "$work" && lean BadMerge.lean > merge.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/merge.log"
grep -Fxq '  g = none ∨ g = some p.row.next' "$work/merge.log"
grep -Fxq '  g = none ∨ g = some id' "$work/merge.log"
echo 'caught a merge guard bound to the previous ID'

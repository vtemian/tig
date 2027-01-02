#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true WriterReceipt.lean
sed 's/Step.Replacement.Installed dir "journal" p.bytes/Step.Replacement.Installed dir "journal" (idLine p.row.next)/' \
  WriterReceipt.lean > "$work/BadJournal.lean"
grep -Fq 'Installed dir "journal" (idLine p.row.next)' "$work/BadJournal.lean"
if (cd "$work" && lean BadJournal.lean > journal.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/journal.log"
grep -Fxq '  Step.Replacement.Installed dir "journal" p.bytes journal fd' "$work/journal.log"
grep -Fxq '  Step.Replacement.Installed dir "journal" (idLine p.row.next) journal fd' "$work/journal.log"
echo 'caught a receipt substituted for the journal bytes'

lean -DwarningAsError=true EditReceipt.lean
sed 's/snapshot p.target = raw$/snapshot p.target = raw.reverse/' EditReceipt.lean > "$work/BadSubmission.lean"
grep -Fq 'snapshot p.target = raw.reverse' "$work/BadSubmission.lean"
if (cd "$work" && lean BadSubmission.lean > BadSubmission.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/BadSubmission.log"
grep -Fq '(Probe.submitted stage target done).right' "$work/BadSubmission.log"
grep -Fq 'snapshot p.target = List.reverse raw' "$work/BadSubmission.log"
echo 'caught reversed bytes in the submitted snapshot'

lean -DwarningAsError=true PatchReceipt.lean
sed 's/path name id t true parsePatch/path name id t false parsePatch/' PatchReceipt.lean > "$work/BadInput.lean"
grep -Fq 'path name id t false parsePatch' "$work/BadInput.lean"
if (cd "$work" && lean BadInput.lean > BadInput.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/BadInput.log"
grep -Fq '(Command.edit EditCommand.snapshot name id).consumes' "$work/BadInput.log"
grep -Fq 'PatchReceipt EditCommand.snapshot path name id t false parsePatch' "$work/BadInput.log"
echo 'caught a snapshot receipt omitting stdin'

lean -DwarningAsError=true MergeReceipt.lean
sed 's/(g = none ∨ g = some p.row.next)/(g = none ∨ g = some id)/' MergeReceipt.lean > "$work/BadGuard.lean"
grep -Fq '(g = none ∨ g = some id)' "$work/BadGuard.lean"
if (cd "$work" && lean BadGuard.lean > BadGuard.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/BadGuard.log"
grep -Fq 'g = none ∨ g = some p.row.next' "$work/BadGuard.log"
grep -Fq 'g = none ∨ g = some id' "$work/BadGuard.log"
echo 'caught a merge guard naming the old tip'

lean -DwarningAsError=true BranchReceipt.lean
sed 's/AppliedAt (space.codec g) b.sealOf db rs db/AppliedAt (space.codec g) b.sealOf db rs Layers.empty/' BranchReceipt.lean > "$work/BadShared.lean"
grep -Fq 'b.sealOf db rs Layers.empty' "$work/BadShared.lean"
if (cd "$work" && lean BadShared.lean > BadShared.log 2>&1); then exit 1; fi
grep -Fq 'could not unify the conclusion of `Fixed.apply_at fixed keep auth' "$work/BadShared.log"
grep -Fq '(entries (a.index seed) p.prior.rows.reverse) Layers.empty' "$work/BadShared.log"
echo 'caught a branch replacing the recovered index with an empty one'

lean -DwarningAsError=true InitReceipt.lean
sed 's/let db := Graph.write c Layers.empty i i/let db := Graph.write c Layers.empty i 0/' InitReceipt.lean > "$work/BadGenesis.lean"
grep -Fq 'let db := Graph.write c Layers.empty i 0' "$work/BadGenesis.lean"
if (cd "$work" && lean BadGenesis.lean > BadGenesis.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/BadGenesis.log"
grep -Fq '(Grant.next b (image (pre ++ ops)) Layers.empty (genesisTrial before p).key)' "$work/BadGenesis.log"
grep -Fq 'Layers.empty (b.code (address raw)) 0)' "$work/BadGenesis.log"
echo 'caught a genesis write of zero instead of the assigned token'

lean -DwarningAsError=true ReceiptIO.lean
sed 's/p.prior.refs.lookup name = none/p.prior.refs.lookup name = some ""/' ReceiptIO.lean > "$work/EmptyName.lean"
grep -Fq 'p.prior.refs.lookup name = some ""' "$work/EmptyName.lean"
if (cd "$work" && lean EmptyName.lean > EmptyName.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/EmptyName.log"
grep -Fq 'List.lookup name p.prior.refs = some ""' "$work/EmptyName.log"
echo 'caught a present empty value substituted for an absent branch'

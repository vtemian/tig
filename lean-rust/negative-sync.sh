#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An unsuccessful final sync must never authorize a success receipt.
lean -DwarningAsError=true Recording.lean
sed 's/if r.errno == 0 then .ok/if r.errno != 0 then .ok/' \
  Recording.lean > "$work/BadSync.lean"
grep -Fq 'if r.errno != 0 then .ok' "$work/BadSync.lean"
if (cd "$work" && lean BadSync.lean > sync.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/sync.log"
grep -Fxq 'failed : (r.errno == 0) = false' "$work/sync.log"
grep -Fxq '⊢ r.errno = 0' "$work/sync.log"
echo 'caught a receipt for a failed directory sync'

# The persistence failure must not be reported as a CAS conflict.
lean -DwarningAsError=true WriterCLI.lean
sed 's/answer = .error e → code = 1/answer = .error e → code = 3/' \
  WriterCLI.lean > "$work/BadStatus.lean"
grep -Fq 'answer = .error e → code = 3' "$work/BadStatus.lean"
if (cd "$work" && lean BadStatus.lean > status.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/status.log"
grep -Fxq '  Finished.persisted result sent' "$work/status.log"
grep -Fq 'code = 1 ∧ ∃ r' "$work/status.log"
grep -Fq 'code = 3 ∧ ∃ r' "$work/status.log"
echo 'caught a persistence failure classified as a conflict'

# The successful CLI writes the successor ID.
lean -DwarningAsError=true Acknowledgements.lean
sed 's/idLine (Proposal.row p).next/idLine (Proposal.row p).expected/' \
  Acknowledgements.lean > "$work/BadReceipt.lean"
grep -Fq 'idLine (Proposal.row p).expected' "$work/BadReceipt.lean"
if (cd "$work" && lean BadReceipt.lean > receipt.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/receipt.log"
grep -Fq 'pack (idLine p.row.next)' "$work/receipt.log"
grep -Fq 'pack (idLine p.row.expected)' "$work/receipt.log"
echo 'caught a receipt for the superseded ID'

# Requiring successful sync to establish visibility loses the failed case.
lean -DwarningAsError=true InterruptedInstall.lean
sed -e 's/∃ r, Recording.FinalSync p dir t r/∃ r, Recording.FinalSync p dir t r ∧ r.errno = 0/' \
  -e 's/⟨r,last,_⟩/⟨r,last,good⟩/' -e 's/⟨r,last⟩/⟨r,last,good⟩/' \
  -e 's/⟨r,before,fd,done,rfl⟩/⟨r,⟨before,fd,done,rfl⟩,by assumption⟩/' \
  InterruptedInstall.lean > "$work/BadExposure.lean"
grep -Fq 'FinalSync p dir t r ∧ r.errno = 0' "$work/BadExposure.lean"
if (cd "$work" && lean BadExposure.lean > exposed.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `assumption` failed' "$work/exposed.log"
grep -Fq 'ok r Recording.barrier = false' "$work/exposed.log"
grep -Fxq '⊢ r.errno = 0' "$work/exposed.log"
echo 'caught visibility made conditional on a successful final sync'

lean -DwarningAsError=true PreparedEffect.lean
sed 's/GraphEdit.Pair final p.row.next id other/GraphEdit.Pair final p.row.next other id/' \
  PreparedEffect.lean > "$work/BadParents.lean"
grep -Fq 'GraphEdit.Pair final p.row.next other id' "$work/BadParents.lean"
if (cd "$work" && lean BadParents.lean > parents.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/parents.log"
grep -Fq 'GraphEdit.Pair (Renames.image f ops) p.row.next id other' "$work/parents.log"
grep -Fq 'GraphEdit.Pair (Renames.image f ops) p.row.next other id' "$work/parents.log"
echo 'caught reversed parents in the installed snapshot'

lean -DwarningAsError=true ActualFrame.lean
sed 's/) batch = 1 ∧/) batch = 3 ∧/' ActualFrame.lean > "$work/BadFrame.lean"
grep -Fq '(token i p.guardID) batch = 3' "$work/BadFrame.lean"
if (cd "$work" && lean BadFrame.lean > frame.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/frame.log"
grep -Fq 'Permit.authorize (entries (a.index seed)' "$work/frame.log"
grep -Fxq '    1' "$work/frame.log"
grep -Fxq '    3' "$work/frame.log"
echo 'caught a rejected guard in the written journal witness'

lean -DwarningAsError=true Showing.lean
sed 's/first.errno = 0/first.errno ≠ 0/' Showing.lean > "$work/BadFirst.lean"
grep -Fq 'first.errno ≠ 0' "$work/BadFirst.lean"
if (cd "$work" && lean BadFirst.lean > first.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/first.log"
grep -Fxq '  first.errno = 0' "$work/first.log"
grep -Fxq '  first.errno ≠ 0' "$work/first.log"
echo 'caught journal replacement after a failed first barrier'

# Discarding the observed prefix would also discard completed renames.
lean -DwarningAsError=true WriterEffects.lean
sed 's/none => Script.Partial script t/none => Script.Partial script []/' \
  WriterEffects.lean > "$work/BadCut.lean"
grep -Fq 'none => Script.Partial script []' "$work/BadCut.lean"
if (cd "$work" && lean BadCut.lean > cut.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/cut.log"
grep -Fq '(transact dir (Writing.submit (prepare v pending row g))).Partial t' "$work/cut.log"
grep -Fxq '  submitted h' "$work/cut.log"
echo 'caught a pending call dropping the observed prefix'

lean -DwarningAsError=true DispatchEffects.lean
sed 's/Readback final other q right/Readback final id q right/' \
  DispatchEffects.lean > "$work/BadRight.lean"
grep -Fq 'Readback final id q right' "$work/BadRight.lean"
if (cd "$work" && lean BadRight.lean > right.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/right.log"
grep -Fxq '  TreeBacked final other' "$work/right.log"
grep -Fxq '  TreeBacked final id' "$work/right.log"
echo 'caught the merge reading its right operand from the left snapshot'

lean -DwarningAsError=true WriterReturn.lean
sed 's/Script.Runs (transact dir (c.plan data)) under answer/Script.Runs (transact dir (c.plan data)) setup answer/' \
  WriterReturn.lean > "$work/BadLock.lean"
grep -Fq 'Script.Runs (transact dir (c.plan data)) setup answer' "$work/BadLock.lean"
if (cd "$work" && lean BadLock.lean > lock.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/lock.log"
grep -Fq '.Runs rest answer' "$work/lock.log"
grep -Fq '.Runs parent answer' "$work/lock.log"
echo 'caught a locked transaction attributed to setup'

lean -DwarningAsError=true WriterCut.lean
sed 's/dispatch c data v)) tail none/dispatch c data v)) replay none/' \
  WriterCut.lean > "$work/BadReplay.lean"
grep -Fq 'dispatch c data v)) replay none' "$work/BadReplay.lean"
if (cd "$work" && lean BadReplay.lean > replay.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/replay.log"
grep -Fxq '  tail <+: work ++ rest' "$work/replay.log"
grep -Fxq '  replay <+: work ++ rest' "$work/replay.log"
echo 'caught a pending writer using the journal read as the installation trace'

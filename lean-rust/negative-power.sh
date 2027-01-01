#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Keeping the old journal in the live slot contradicts publication.
lean -DwarningAsError=true BarrierEffect.lean
sed 's/replaced (s.2.1,f) (p.bytes,f) sync/replaced (s.2.1,f) (s.2.1,f) sync/' \
  BarrierEffect.lean > "$work/BadLive.lean"
grep -Fq 'replaced (s.2.1,f) (s.2.1,f) sync' "$work/BadLive.lean"
if (cd "$work" && lean BadLive.lean > live.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/live.log"
grep -Fq 'Change.published (Extends.trans prior grow)' "$work/live.log"
grep -Fq 'Change s (advance image before s (Phase.published' "$work/live.log"
echo 'caught a journal rename leaving the old live version in place'

lean -DwarningAsError=true JournalStep.lean
sed 's/Run start s → raw = s.2.1/Run start s → raw = s.1.1/' \
  JournalStep.lean > "$work/BadPrior.lean"
grep -Fq 'Run start s → raw = s.1.1' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/prior.log"
grep -Fq 'readLog s.fst.fst = Except.ok' "$work/prior.log"
grep -Fq 'readLog s.snd.fst = Except.ok' "$work/prior.log"
echo 'caught a writer replaying the durable slot instead of the live one'

lean -DwarningAsError=true RetainedVersion.lean
sed 's/Path version.2 receipt tip ∧ tip ≠ expected/Path version.2 receipt tip ∧ tip = expected/' \
  RetainedVersion.lean > "$work/BadTip.lean"
grep -Fq 'Path version.2 receipt tip ∧ tip = expected' "$work/BadTip.lean"
if (cd "$work" && lean BadTip.lean > tip.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/tip.log"
grep -Fxq '  last ≠ p.row.expected' "$work/tip.log"
grep -Fxq '  last = p.row.expected' "$work/tip.log"
echo 'caught a return to the superseded tip after restart'

lean -DwarningAsError=true VisibleRestart.lean
sed 's/phase = .published reads ops p true/phase = .published reads ops p false/' \
  VisibleRestart.lean > "$work/BadAck.lean"
grep -Fq 'phase = .published reads ops p false' "$work/BadAck.lean"
if (cd "$work" && lean BadAck.lean > ack.log 2>&1); then exit 1; fi
grep -Fxq 'accepted : (final.errno == 0) = true' "$work/ack.log"
grep -Fxq '⊢ False' "$work/ack.log"
grep -Fq '(Phase.published reads ops p false)' "$work/ack.log"
grep -Fq '(Phase.published reads ops p true)' "$work/ack.log"
echo 'caught success without a confirmed directory sync'

lean -DwarningAsError=true StaleReplay.lean
sed 's/answer out exit "conflict" 3/answer out exit "conflict" 1/' \
  StaleReplay.lean > "$work/BadConflict.lean"
grep -Fq 'answer out exit "conflict" 1' "$work/BadConflict.lean"
if (cd "$work" && lean BadConflict.lean > conflict.log 2>&1); then exit 1; fi
grep -Fq 'proved that the proposition' "$work/conflict.log"
grep -Fxq '  status "conflict" = 1' "$work/conflict.log"
grep -Fxq 'is false' "$work/conflict.log"
echo 'caught a stale retry returning status one'

lean -DwarningAsError=true Reopened.lean
sed 's/exit (refReply q true)/exit (refReply q false)/' Reopened.lean > "$work/BadHistory.lean"
grep -Fq 'exit (refReply q false)' "$work/BadHistory.lean"
if (cd "$work" && lean BadHistory.lean > history.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/history.log"
grep -Fq 'Except.ok (Existing.historyLine v q)' "$work/history.log"
grep -Fq '(if false = true then' "$work/history.log"
echo 'caught a log command asked to return only the tip'

lean -DwarningAsError=true ReopenedFiles.lean
sed 's/exit "unknown key" 1/exit "unpublished snapshot" 1/' ReopenedFiles.lean > "$work/BadMissing.lean"
grep -Fq 'exit "unpublished snapshot" 1' "$work/BadMissing.lean"
if (cd "$work" && lean BadMissing.lean > missing.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/missing.log"
grep -Fxq '  Contents.reply none = Except.error "unpublished snapshot"' "$work/missing.log"
grep -Fq 'BranchDecision.rejected sent rfl' "$work/missing.log"
echo 'caught a missing key reported as an unpublished ID'

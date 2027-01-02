#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true ConflictCause.lean
sed 's/Reviewed dir v name id work 2/Reviewed dir v name id work 0/' ConflictCause.lean > "$work/BadBusy.lean"
grep -Fq 'Reviewed dir v name id work 0' "$work/BadBusy.lean"
if (cd "$work" && lean BadBusy.lean > busy.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/busy.log"
grep -Fxq '  BranchDecision.Reviewed dir v name id work 2' "$work/busy.log"
grep -Fxq '  BranchDecision.Reviewed dir v name id work 0' "$work/busy.log"
echo 'caught a branch conflict attributed to a generic refusal'

lean -DwarningAsError=true CliConflict.lean
sed 's/)) work (.error "conflict")/)) work (.error "usage")/' CliConflict.lean > "$work/BadReason.lean"
grep -Fq ')) work (.error "usage")' "$work/BadReason.lean"
if (cd "$work" && lean BadReason.lean > reason.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/reason.log"
grep -Fq 'Runs work (Except.error "conflict")' "$work/reason.log"
grep -Fq 'Runs work (Except.error "usage")' "$work/reason.log"
echo 'caught a conflict attributed to a usage diagnostic'

lean -DwarningAsError=true CliOutcome.lean
sed 's/bytesOut pre ++ unpack last.left = payload/bytesOut pre = payload/' CliOutcome.lean > "$work/BadWrite.lean"
grep -Fq 'bytesOut pre = payload' "$work/BadWrite.lean"
if (cd "$work" && lean BadWrite.lean > write.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/write.log"
grep -Eq 'bytesOut .* \+\+ unpack .*\.left = payload' "$work/write.log"
grep -Eq '^  bytesOut [^ ]+ = payload' "$work/write.log"
echo 'caught a failed stdout write counted as a complete reply'

lean -DwarningAsError=true ArgvResult.lean
sed 's/Classified words.tail mid v body exit/Classified words mid v body exit/' ArgvResult.lean > "$work/BadArgv.lean"
grep -Fq 'Classified words mid v body exit' "$work/BadArgv.lean"
if (cd "$work" && lean BadArgv.lean > argv.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/argv.log"
grep -Fq '(choose words.tail).At mid body' "$work/argv.log"
grep -Fq '(choose words).At mid body' "$work/argv.log"
echo 'caught a command retaining the executable name'

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true BlockBudget.lean
sed 's/Budget a (i+64) n/Budget a (i+65) n/' BlockBudget.lean > "$work/BadBudget.lean"
grep -Fq 'Budget a (i+65) n' "$work/BadBudget.lean"
if (cd "$work" && lean BadBudget.lean > budget.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/budget.log"
grep -Fxq '  i + 64 ≤ a.size' "$work/budget.log"
grep -Fxq '  i + 65 ≤ a.size' "$work/budget.log"
echo 'caught a digest cursor skipping one input byte'

lean -DwarningAsError=true Schedule.lean
sed 's/(get w (k-7))/(get w (k-8))/' Schedule.lean > "$work/BadSchedule.lean"
grep -Fq '(get w (k-8))' "$work/BadSchedule.lean"
if (cd "$work" && lean BadSchedule.lean > schedule.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rewrite` failed' "$work/schedule.log"
grep -Fq 'i + 16 - 8' "$work/schedule.log"
grep -Fq 'i + 9' "$work/schedule.log"
echo 'caught a schedule lookup one word too early'

# Keep Digest and its vector checks unchanged. The separate table must
# agree with the executable even when only the reference side changes.
lean -DwarningAsError=true CompressionReplay.lean
cp CompressionReplay.lean "$work/"
sed 's/1116352408,/1116352409,/' Schedule.lean > "$work/Schedule.lean"
grep -Fq '1116352409,' "$work/Schedule.lean"
(
  cd "$work"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -DwarningAsError=true -o Schedule.olean Schedule.lean
  if lean CompressionReplay.lean > replay.log 2>&1; then exit 1; fi
  grep -Fq 'error: Tactic `decide` proved that the proposition' replay.log
  grep -Fxq '  get constants 0 = 1116352408' replay.log
  grep -Fxq 'is false' replay.log
)
echo 'caught a mismatched first round constant'

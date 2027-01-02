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

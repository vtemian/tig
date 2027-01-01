#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Recording a path instead of its object ID loses a reachable name.
lean -DwarningAsError=true BothImages.lean
sed 's/entries.map Prod.snd/entries.map Prod.fst/' BothImages.lean > "$work/BadNames.lean"
grep -Fq 'entries.map Prod.fst' "$work/BadNames.lean"
if (cd "$work" && lean BadNames.lean > names.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/names.log"
grep -Fxq '  List.Mem p.snd (List.map Prod.fst items)' "$work/names.log"
grep -Fxq '  hexWord 64 p.fst = true' "$work/names.log"
echo 'caught a path used instead of the blob ID'

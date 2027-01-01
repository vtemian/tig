#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An unrelated read cannot witness the snapshot named by the journal.
lean -DwarningAsError=true Reach.lean
sed 's/rs = true → Root dir t id)/rs = true → Root dir t "")/' Reach.lean > "$work/Bad.lean"
grep -Fq 'rs = true → Root dir t "")' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/errors"
grep -Fxq '  TreeBacked f ""' "$work/errors"
grep -Fxq '  TreeBacked f r.next' "$work/errors"
echo 'caught a scan of the wrong published object'

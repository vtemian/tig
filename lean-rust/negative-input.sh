#!/usr/bin/env bash
# Change only the absence rule in the proposed input contract.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Probed.lean
sed 's/batch.lookup key = none → f.errno = 2 →/batch.lookup key = none → f.errno = 13 →/' \
    Probed.lean > "$work/BadErrno.lean"
grep -Fq 'batch.lookup key = none → f.errno = 13 →' "$work/BadErrno.lean"
if (cd "$work" && lean BadErrno.lean > proof.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/proof.log"
grep -Fq 'Probed.missing f valid cache absent' "$work/proof.log"
grep -Fq 'f.errno = 13' "$work/proof.log"
grep -Fq 'f.errno = 2' "$work/proof.log"
echo 'caught EACCES substituted for ENOENT on the exact object open'

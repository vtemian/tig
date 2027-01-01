#!/usr/bin/env bash
# A host that skips argv[0] cannot justify the startup trace.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Invocation.lean
sed 's/given\[i.toNat\]?/given[i.toNat+1]?/' Invocation.lean > "$work/BadArgs.lean"
grep -Fq 'given[i.toNat+1]?' "$work/BadArgs.lean"
if (cd "$work" && lean BadArgs.lean > bad.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/bad.log"
grep -Fq 'host i w u r (Direct.next' "$work/bad.log"
grep -Fq 'match given[i.toNat + 1]? with' "$work/bad.log"
grep -Fq 'match given[i.toNat]? with' "$work/bad.log"
echo 'caught a shifted argument index at the primitive boundary'

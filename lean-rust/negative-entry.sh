#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true IRSafety.lean
sed 's/^      n ∈ saved → At table n/      n ∈ n::saved → At table n/' IRSafety.lean > "$work/ForgedCallback.lean"
grep -Fq 'n ∈ n::saved → At table n' "$work/ForgedCallback.lean"
if (cd "$work" && lean ForgedCallback.lean > ForgedCallback.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/ForgedCallback.log"
grep -Fq '∈ n✝ :: saved✝' "$work/ForgedCallback.log"
grep -Fq 'ih.right.right' "$work/ForgedCallback.log"
echo 'caught an indirect call to an unregistered closure'

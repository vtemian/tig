#!/usr/bin/env bash
# Verify both Linux entry points without building or running a native binary.
set -euo pipefail
cd "$(dirname "$0")"
source ./modules.sh
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
for m in "${runtime[@]}"; do
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
check_proofs "$out"
lean -DwarningAsError=true Kernel.lean

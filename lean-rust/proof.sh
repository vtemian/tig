#!/usr/bin/env bash
# Check the generator and the history theorem against the same module.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lean -DwarningAsError=true -o "$out/Kernel.olean" Kernel.lean
LEAN_PATH="$out" lean -DwarningAsError=true History.lean

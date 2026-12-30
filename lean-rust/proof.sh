#!/usr/bin/env bash
# Check the generator and the history theorem against the same module.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
lean -DwarningAsError=true -o "$out/Core.olean" Core.lean
lean -DwarningAsError=true Kernel.lean
lean -DwarningAsError=true History.lean

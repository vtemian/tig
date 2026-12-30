#!/usr/bin/env bash
# Build only in a disposable copy. The normal Cargo target never sees the mutation.
# Usage: bash negative.sh /absolute/path/to/mutant x86_64-unknown-linux-musl
set -euo pipefail
out=${1:?output path for the test binary}
target=${2:?Rust target triple}
test ! -e "$out"
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R Cargo.toml Cargo.lock build.rs Core.lean Kernel.lean lean-toolchain src "$work/"
# Leave the checked functions intact. Break only the generator's binding
# of the observed CAS bit, so a stale writer can install a valid child.
sed -i 's/match decideWrite b\[0\]!/match decideWrite true/' "$work/Kernel.lean"
grep -Fq 'match decideWrite true b[1]! b[2]!' "$work/Kernel.lean"
cargo build --manifest-path "$work/Cargo.toml" --locked --target-dir "$work/target" \
    --release --target "$target"
cp "$work/target/$target/release/tig" "$out"

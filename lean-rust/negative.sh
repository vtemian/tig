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
build_kernel() {
    cargo build --manifest-path "$work/Cargo.toml" --locked --target-dir "$work/target" \
        --release --target "$target"
}

# Reject a mismatched compiler before it sees the sources.
mkdir "$work/bin"
cat > "$work/bin/lean" <<'SH'
#!/bin/sh
test "$1" = --version || exit 99
echo 'Lean (version 0.0.0, test)'
SH
chmod +x "$work/bin/lean"
if PATH="$work/bin:$PATH" build_kernel > "$work/wrong.log" 2>&1; then
    echo "accepted mismatched Lean compiler" >&2
    exit 1
fi
grep -Fq 'from lean-toolchain, got "Lean (version 0.0.0,' "$work/wrong.log"
echo "caught mismatched Lean compiler"

# Leave the checked functions intact. Break only the generator's binding
# of the observed CAS bit, so a stale writer can install a valid child.
sed -i 's/match decideWrite b\[0\]!/match decideWrite true/' "$work/Kernel.lean"
grep -Fq 'match decideWrite true b[1]! b[2]!' "$work/Kernel.lean"
build_kernel
cp "$work/target/$target/release/tig" "$out"

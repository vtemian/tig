#!/usr/bin/env bash
# Build the Lean entry point and the Linux host in isolation from the Rust CLI.
set -euo pipefail
cd "$(dirname "$0")"
test "$(uname -s)" = Linux
version=$(cat lean-toolchain)
lean --version | grep -F "version ${version##*:v},"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-1}
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-"$PWD/target"}
out=${TIG_LEAN_OUT:-"$PWD/target/native"}
mkdir -p "$out"
export LEAN_PATH="$(realpath "$out")"
prefix=$(lean --print-prefix)
lib="$prefix/lib/lean"
cc=${CC:-cc}
cargo build --manifest-path host/Cargo.toml --release --locked
modules=(Blocks Digest Wire Objects Core History Journal Platform Probe Publish JsonOutput
  Ledger Patch Graph Ancestry Edit Merge Transaction Main)
objects=()
for m in "${modules[@]}"; do
  echo "checking $m"
  lean -DwarningAsError=true -o "$out/$m.olean" -c "$out/$m.c" "$m.lean"
  "$cc" -I"$prefix/include" -fno-strict-aliasing -O2 -c "$out/$m.c" -o "$out/$m.o"
  objects+=("$out/$m.o")
done
"$cc" -O2 -I"$prefix/include" host/bridge.c "${objects[@]}" \
  "$CARGO_TARGET_DIR/release/libtig_host.a" -L"$lib" -Wl,-rpath,"$lib" \
  -lleanshared -lm -ldl -lpthread -o "$out/tig"
"$out/tig" check-codec
sha256sum "$out/tig"

#!/usr/bin/env bash
# Cross-link the verified native.sh output from Linux ARM64. Inputs are
# supplied locally. No network access or emulated execution is required.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
source modules.sh
test "$(uname -s)" = Linux
lean --version | grep -F 'version 4.24.0,'
rustc --version | grep -F 'rustc 1.96.0 '
clang --version | grep -F 'clang version 19.'
ld.lld --version | grep -F 'LLD 19.'
target=x86_64-unknown-linux-gnu
src="$PWD"
build=$(realpath "${TIG_LEAN_OUT:-target/native}")
sdk=$(realpath "${TIG_X86_LEAN:?extracted Lean 4.24.0 Linux x86-64 SDK}")
std=$(realpath "${TIG_X86_STD:?sysroot containing lib/rustlib/x86_64-unknown-linux-gnu}")
test -r "$sdk/lib/lean/libleanrt.a"
test -d "$std/lib/rustlib/$target/lib"
work=${TIG_X86_WORK:?choose a new output directory}
mkdir "$work"
cd "$work"
export TMPDIR="$PWD" CARGO_TARGET_DIR="$PWD/target" CARGO_BUILD_JOBS=1 LEAN_NUM_THREADS=1
export RUSTFLAGS="--sysroot=$std -Ccodegen-units=1"
mkdir -p input/host/src input/c obj shim
cp "$src"/host/{Cargo.toml,Cargo.lock,bridge.c} input/host/
cp "$src/host/src/lib.rs" input/host/src/
for m in "${runtime[@]}"; do cp "$build/$m.c" input/c/; done
sha256sum input/host/{Cargo.toml,Cargo.lock,src/lib.rs,bridge.c} input/c/*.c > inputs.sha256

cargo build --manifest-path input/host/Cargo.toml --release --locked --offline --target "$target" -j1
archive="target/$target/release/libtig_host.a"
cc=(clang --target="$target" --sysroot="$sdk" -resource-dir="$sdk/lib/clang/19"
    -nostdinc -I"$sdk/include" -isystem "$sdk/include/clang" -fPIC)
# The Lean SDK has freestanding headers. bridge.c needs just memcpy.
printf '%s\n' '#include <stddef.h>' 'extern void *memcpy(void *, const void *, size_t);' > shim/string.h
objects=()
for m in "${runtime[@]}"; do
    echo "compiling $m"
    "${cc[@]}" "${generated_c_flags[@]}" -flto -c "input/c/$m.c" -o "obj/$m.o"
    objects+=("obj/$m.o")
done
"${cc[@]}" -O2 -Ishim -c input/host/bridge.c -o obj/bridge.o
"${cc[@]}" -O3 -flto -fuse-ld=lld -Wl,--threads=1,--gc-sections,--wrap=initialize_libuv \
    "${objects[@]}" obj/bridge.o "$archive" \
    -L"$sdk/lib" -L"$sdk/lib/glibc" -lc -lc_nonshared -Wl,--as-needed -l:ld.so -Wl,--no-as-needed -lpthread_nonshared \
    -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -Wl,-Bdynamic -Wl,--no-as-needed \
    -L"$sdk/lib/lean" -lleancpp -lStd -Wl,--start-group -lInit -lleanrt -Wl,--end-group \
    -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed -lgmp -luv -lpthread -ldl -lrt \
    -Wl,--no-as-needed -lm -ldl -pthread -Wno-unused-command-line-argument -o tig
for m in "${runtime[@]}"; do cmp "$build/$m.c" "input/c/$m.c"; done
sha256sum --quiet -c inputs.sha256
readelf -h tig | grep 'Machine:.*X86-64'
readelf -l tig | grep -F 'Requesting program interpreter'
sha256sum obj/*.o "$archive" shim/string.h > objects.sha256
sha256sum tig | tee binary.sha256

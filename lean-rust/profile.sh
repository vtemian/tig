#!/usr/bin/env bash
# Relink a diagnostic copy of native.sh output. No change to Tig's sources.
set -euo pipefail
cd "$(dirname "$0")"
source modules.sh
case "${1:-replay}" in
    replay|refs) target=profile-${1:-replay} ;;
    *) echo "usage: $0 [replay|refs]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=1
out=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
objects=()
for m in "${runtime[@]}"; do objects+=("$out/$m.o"); done
flags=(-Wl,--wrap=initialize_libuv -Wl,--wrap=tig_call)
for m in address readLog encodeLog replay readSnapshot readBucket \
    Packed_addressOf Packed_addressList Packed_slotOf Packed_decode Packed_bucketAt pack unpack packBytes unpackBytes hexWord Packed_cachedAddress Packed_hex Packed_logAt Packed_logBytes Packed_appendLog; do
    flags+=("-Wl,--wrap=l_Tig_$m")
done
"${CC:-cc}" -I"$(lean --print-prefix)/include" -O2 -Wall -Werror -c profile.c -o "$work/profile.o"
leanc "${flags[@]}" "${objects[@]}" "$out/bridge.o" "$work/profile.o" "$lib" -o "$work/profile"
sha256sum "$out/tig" "$work/profile" profile.{c,mk,sh}
make -j1 --no-print-directory -C "${DRIVER_DIR:-..}" -f Makefile -f "$PWD/profile.mk" \
    FILES=1024 BYTES=4096 TIG_RUNNER= TIG_KERNEL="$out/tig" PROFILE_BIN="$work/profile" "$target"

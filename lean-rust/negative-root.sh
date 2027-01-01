#!/usr/bin/env bash
# Alter only the entry point's return value. The script and all its
# internal proofs are unchanged. Require both the root proof and CLI
# to distinguish this build from the production binary.
set -euo pipefail
cd "$(dirname "$0")"
source modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original" LEAN_NUM_THREADS=1
# Corrupt the actual descriptor at the primitive boundary. A proof
# about just the abstract transfer state would not notice this.
lean -DwarningAsError=true Transport.lean
sed 's/let r ← once op fd (m.request s)/let r ← once op (fd + 1) (m.request s)/' \
    Transport.lean > "$work/BadDrive.lean"
grep -Fq 'let r ← once op (fd + 1) (m.request s)' "$work/BadDrive.lean"
if (cd "$work" && lean BadDrive.lean > drive.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/drive.log"
grep -Fq 'once op (fd + 1) (m.request s) w' "$work/drive.log"
grep -Fq 'Direct.next returned' "$work/drive.log"
echo 'caught a shifted descriptor inside the interpreter transfer loop'

# Keep main and the entire interpreter unchanged, but give its
# continuation a made-up successful reply in the proposed factorization.
lean -DwarningAsError=true Calls.lean
sed 's/action (.ask q .done)$/action (.ask q (fun _ => .done ⟨0,0,ByteArray.empty⟩))/' \
    Calls.lean > "$work/BadCalls.lean"
grep -Fq 'action (.ask q (fun _ => .done ⟨0,0,ByteArray.empty⟩))' "$work/BadCalls.lean"
if (cd "$work" && lean BadCalls.lean > calls.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/calls.log"
grep -Fq 'Tig.Script.perform' "$work/calls.log"
grep -Fq '⊢ EStateM.Result.error' "$work/calls.log"
echo 'caught a fabricated continuation reply in action_ask'

lean -DwarningAsError=true Root.lean
sed 's/^  return (← Tig.Script.execute Tig.program).val$/  let _ ← Tig.Script.execute Tig.program\n  return 0/' Main.lean > "$work/Main.lean"
grep -Fxq '  let _ ← Tig.Script.execute Tig.program' "$work/Main.lean"
cp Root.lean "$work/"
(
    cd "$work"
    lean -DwarningAsError=true -o Main.olean -c Main.c Main.lean
    if lean -DwarningAsError=true Root.lean > proof.log 2>&1; then
        echo 'main_wiring accepted status replacement' >&2
        exit 1
    fi
    grep -Eq 'rfl|definitionally equal' proof.log
    grep -Fq 'main =' proof.log
    "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c Main.c
    objects=()
    for m in "${runtime[@]}"; do
        if test "$m" != Main; then objects+=("$original/$m.o"); fi
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" Main.o "$original/bridge.o" "$lib" -o broken
    sha256sum Main.lean Main.c broken
)
status=0
"$original/tig" unknown > "$work/stdout" 2> "$work/stderr" || status=$?
test "$status" = 2 && test ! -s "$work/stdout" || exit 1
printf 'usage\n' | cmp - "$work/stderr"
"$work/broken" unknown > "$work/out" 2> "$work/err"
cmp "$work/stdout" "$work/out"
cmp "$work/stderr" "$work/err"
echo 'caught a discarded interpreter exit status in the root proof and CLI'

#!/usr/bin/env bash
# Test-only mutation in a disposable copy. The compiled original stays intact.
set -euo pipefail
cd "$(dirname "$0")"
source ./modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lib=$(realpath "${CARGO_TARGET_DIR:-"$PWD/target"}/release/libtig_host.a")

# Model a CLI which silently loses a correctly parsed --require argument.
sed -e 's/"--require",guardID/"--require",_guardID/' \
    -e 's/mergeInto name id other (some guardID)/mergeInto name id other none/' \
    Main.lean > "$work/Main.lean"
cp Guard.lean "$work/"
(
    cd "$work"
    lean -DwarningAsError=true -o Main.olean -c Main.c Main.lean
    if lean -DwarningAsError=true Guard.lean > proof.log 2>&1; then
        echo 'dispatch_guard accepted the missing guard' >&2
        exit 1
    fi
    grep -Eq 'rfl|definitionally equal' proof.log
    head -6 proof.log
    "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c Main.c
    objects=()
    for module in "${runtime[@]}"; do
        if test "$module" != Main; then objects+=("$original/$module.o"); fi
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" Main.o "$original/bridge.o" "$lib" -o broken
    sha256sum Main.lean Main.c broken
)
# The normal test must accept the production path, then reject the mutant
# specifically for returning a success receipt on the bad guarded merge.
PYTHONDONTWRITEBYTECODE=1 python3 - "$original/tig" "$work" <<'PY'
from pathlib import Path
import sys
from parity import lost_receipt

if not __debug__:
    sys.exit("assertions required")
tig, work = map(Path, sys.argv[1:])
lost_receipt(tig, tig, work / "control")
try:
    lost_receipt(tig, work / "broken", work / "negative")
except AssertionError as e:
    label, cmd, result = e.args[0]
    assert label == "expected conflict" and cmd[0] == "merge" and "--require" in cmd
    assert result[0] == 0 and result[1] and not result[2]
    print("caught missing guard at both proof and CLI boundaries")
else:
    sys.exit("CLI accepted the mutant")
PY

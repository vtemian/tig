#!/usr/bin/env bash
# A branch that can panic must fail the audit even if no CLI test hits it.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true CompilerCheck.lean
sed 's/  return (← Tig.Script.execute Tig.program).val/  let r ← Tig.Script.execute Tig.program\n  return if r.val == 42 then panic! "unexpected status" else r.val/' \
  Main.lean > "$work/Main.lean"
grep -Fq 'panic! "unexpected status"' "$work/Main.lean"
cp CompilerCheck.lean "$work/"
(
  cd "$work"
  export LEAN_PATH="$work:$LEAN_PATH"
  lean -DwarningAsError=true -o Main.olean Main.lean
  if lean CompilerCheck.lean > audit.log 2>&1; then exit 1; fi
  grep -Fq 'error: disallowed or missing IR at mkPanicMessageWithDecl' audit.log
)
echo 'caught a conditional panic in the compiled entry point'

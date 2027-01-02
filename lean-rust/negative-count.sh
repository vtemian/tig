#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Count-only validation must account for each decoded pair.
lean -DwarningAsError=true RoundTrip.lean
sed 's/count (start+1) key rest n/count start key rest n/' RoundTrip.lean > "$work/Bad.lean"
grep -Fq 'count start key rest n' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: omega could not prove the goal' "$work/errors"
grep -Fq 'List.length tree' "$work/errors"
echo 'caught a slot counter that skipped an accepted pair'

# Apply the count lemma at the changed initial value too. Failure must
# occur when comparing a successful width to the decoded tree length.
lean -DwarningAsError=true CodecSummary.lean
sed -e 's/count 0 "" data data.length/count 1 "" data data.length/' \
  -e 's/count_exact 0 "" data/count_exact 1 "" data/' CodecSummary.lean > "$work/BadWidth.lean"
grep -Fq 'count 1 "" data data.length' "$work/BadWidth.lean"
grep -Fq 'count_exact 1 "" data' "$work/BadWidth.lean"
if (cd "$work" && lean BadWidth.lean > width 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/width"
grep -Fxq 'case ok.ok.ok.isFalse.ok' "$work/width"
grep -Fxq '⊢ False' "$work/width"
echo 'caught a snapshot summary whose slot count starts at one'

lean -DwarningAsError=true ReaderContract.lean
sed 's/"invalid UTF-8" else "truncated field"/"truncated field" else "invalid UTF-8"/' \
  ReaderContract.lean > "$work/BadReader.lean"
grep -Fq 'then "truncated field" else "invalid UTF-8"' "$work/BadReader.lean"
if (cd "$work" && lean BadReader.lean > reader.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rfl` failed' "$work/reader.log"
grep -Fxq '  "truncated field"' "$work/reader.log"
grep -Fxq '  "invalid UTF-8"' "$work/reader.log"
echo 'caught swapped framing and UTF-8 diagnostics'

lean -DwarningAsError=true Utf8Inverse.lean
sed 's/utf8 s = xs/utf8 s = xs ++ [0]/g' Utf8Inverse.lean > "$work/BadUTF8.lean"
grep -Fq 'string? xs = some s ↔ utf8 s = xs ++ [0]' "$work/BadUTF8.lean"
if (cd "$work" && lean BadUTF8.lean > utf8.log 2>&1); then exit 1; fi
grep -Fq 'error:' "$work/utf8.log"
grep -Fq 'utf8 s = xs ++ [0]' "$work/utf8.log"
echo 'caught a fabricated trailing NUL in decoded UTF-8'

lean -DwarningAsError=true EscapeScalar.lean
sed 's/return (65536 + (hi - 55296)/return (65537 + (hi - 55296)/' \
  EscapeScalar.lean > "$work/BadScalar.lean"
grep -Fq 'return (65537 + (hi - 55296)' "$work/BadScalar.lean"
if (cd "$work" && lean BadScalar.lean > scalar.log 2>&1); then exit 1; fi
grep -Fq 'error: omega could not prove the goal' "$work/scalar.log"
grep -Fq 'hi - 55296' "$work/scalar.log"
grep -Fq 'lo - 56320' "$work/scalar.log"
echo 'caught a surrogate pair mapping past the Unicode limit'

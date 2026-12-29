#!/usr/bin/env bash
# Runs every check in this repository. Requires Python 3.9+ and elan.
# Uses at most two threads. Set SKIP_PDF=1 to skip rebuilding the paper.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" PYTHONDONTWRITEBYTECODE=1
export PATH="$HOME/.elan/bin:$PATH"
PY="${PYTHON:-python3}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "== 1. Exact rational checks =="
"$PY" scripts/verify_lemmas.py > "$TMP/lemmas" 2>&1 & a=$!
"$PY" scripts/verify_host.py > "$TMP/host" 2>&1 & b=$!
ok=0; wait $a || ok=1; wait $b || ok=1
cat "$TMP/lemmas" "$TMP/host"
[ $ok -eq 0 ]
"$PY" scripts/verify_sharp_constants.py

echo "== 2. Lean sources =="
cd lean
src=(OptimalExponent.lean OptimalExponent/*.lean PalomarSolution.lean Audit.lean)
if grep -nEw 'sorry|admit|native_decide|unsafe|axiom' "${src[@]}"; then
  echo "forbidden token found"; exit 1
fi
for f in "${src[@]}" PalomarChallenge.lean; do
  [ "$(head -n 1 "$f")" = "module" ] || { echo "missing module header: $f"; exit 1; }
done
echo "module headers present, no forbidden tokens in ${#src[@]} files"

echo "== 3. lake build, warnings are errors =="
lake build --wfail > "$TMP/build" 2>&1 || { cat "$TMP/build"; exit 1; }
tail -n 1 "$TMP/build"

echo "== 4. Axioms =="
lake env lean Audit.lean > "$TMP/audit"
total=$(grep -c '^#print axioms' Audit.lean)
good=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$TMP/audit")
[ "$total" -gt 0 ] && [ "$total" -eq "$good" ] && [ "$(wc -l < "$TMP/audit")" -eq "$total" ] \
  || { cat "$TMP/audit"; exit 1; }
echo "$good of $total declarations use exactly propext, Classical.choice, Quot.sound"

echo "== 5. Kernel replay and Palomar statement comparison =="
lake env leanchecker -v OptimalExponent PalomarSolution > "$TMP/replay" 2>&1 & a=$!
{ lake build PalomarChallenge > "$TMP/chal" 2>&1 || cat "$TMP/chal"
  "$PY" ../scripts/compare_statements.py lake; } > "$TMP/cmp" 2>&1 & b=$!
ok=0; wait $a || ok=1; wait $b || ok=1
cat "$TMP/replay" "$TMP/cmp"
[ $ok -eq 0 ]
# a silent replay does not count
[ "$(grep -c '^replaying ' "$TMP/replay")" -eq "$((${#src[@]} - 1))" ] \
  || { echo "kernel replay incomplete"; exit 1; }
cd ..

if [ -z "${SKIP_PDF:-}" ] && command -v tectonic > /dev/null; then
  echo "== 6. Paper =="
  tectonic paper/paper.tex > "$TMP/tex" 2>&1 || { cat "$TMP/tex"; exit 1; }
  if grep -Ei 'warning:|overfull' "$TMP/tex"; then exit 1; fi
  echo "paper.pdf built without warnings"
fi
echo "ALL CHECKS PASSED"

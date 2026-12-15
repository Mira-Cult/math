#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
here=$PWD
lean_bin=$(realpath -- "$(command -v "${LEAN:-lean}")")
[[ $("$lean_bin" --version) == "Lean (version 4.33.1,"* ]]
(cd ..; sha256sum -c SHA256SUMS)
sha256sum -c SOURCE.sha256
python3 -B check-literal.py
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/Stair28" "$build/Stair13"
while IFS=$'\t' read -r sha mod src; do
  printf '%s  %s\n' "$sha" "$src" | sha256sum -c
  mkdir -p "$build/$(dirname "$mod")"
  cp -- "$src" "$build/$mod.lean"
done < PUBLIC-DEPS.tsv
cp -- Stair28/*.lean "$build/Stair28/"
cp -- Stair13/*.lean "$build/Stair13/"
cp -- PUBLIC-DEPS.tsv "$build/"
cd -- "$build"
export LEAN_PATH="$build"
while IFS=$'\t' read -r sha mod src; do
  "$lean_bin" -j1 -o "$mod.olean" "$mod.lean"
done < PUBLIC-DEPS.tsv
for n in TwoProtectorReturn TwoProtectorRestart TwoProtectorCut TwoProtectorFlights TwoProtectorPositive TwoProtectorPA; do
  "$lean_bin" -j1 -o "Stair28/$n.olean" "Stair28/$n.lean"
done
for n in Literal ScopeData Scope Orbit Plates PlateLift Encoding Refinement; do
  "$lean_bin" -j1 -o "Stair13/$n.olean" "Stair13/$n.lean"
done
"$lean_bin" -j1 -o Stair13/PA.olean Stair13/PA.lean > printed-axioms.txt
cat printed-axioms.txt
diff -u "$here/EXPECTED-AXIOMS.txt" printed-axioms.txt
"$lean_bin" -j1 -o Stair13/Checks.olean Stair13/Checks.lean
if [[ ${CHECK_FRESH:-0} == 1 ]]; then
  export PATH="$(dirname "$lean_bin"):$PATH"
  leanchecker --fresh Stair13.PA
  leanchecker --fresh Stair13.Checks
fi

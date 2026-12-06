#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin=$(command -v "${LEAN:-lean}")
lean_bin=$(realpath -- "$lean_bin")
[[ $("$lean_bin" --version) == "Lean (version 4.33.1,"* ]]
stock=$(realpath -- ../../../lean)
events=$(realpath -- ../../../../../lean/tmlib/Shared/Beeping/Events.lean)
literal=$(realpath -- ../machine.tm)
marked=$(realpath -- ../events.tsv)
(cd ..; sha256sum -c SHA256SUMS)
sha256sum -c SOURCE.sha256
test "$(sha256sum "$events" | cut -d ' ' -f 1)" = 0307ae66bbf99f80c24ddcb3b46a4cb1b52f72b82fc04b4f4f44e8d7d4940b6e
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build"/{Shared/Beeping,TMLib/Generic,BeeperPA/Worm,BeeperPA/CutElim,TMLibPA,Stair28}
cp -- "$events" "$build/Shared/Beeping/Events.lean"
cp -- support/TMLib/Generic/*.lean "$build/TMLib/Generic/"
cp -- Stair28/*.lean "$build/Stair28/"
while read -r sha mod; do
  cp -- "$stock/$mod.lean" "$build/$mod.lean"
  test "$(git hash-object "$build/$mod.lean")" = "$sha"
done < PUBLIC-STOCK.tsv
while read -r sha mod; do
  cp -- "support/$mod.lean" "$build/$mod.lean"
  printf '%s  %s\n' "$sha" "$build/$mod.lean" | sha256sum -c
done < GENERIC-STOCK.tsv
cp -- PUBLIC-STOCK.tsv GENERIC-STOCK.tsv "$build/"
cd -- "$build"
export LEAN_PATH="$build"
for mod in Shared/Beeping/Events TMLib/Generic/Core TMLib/Generic/Observers TMLib/Generic/Parse; do
  "$lean_bin" -o "$mod.olean" "$mod.lean"
done
while read -r sha mod; do
  "$lean_bin" -o "$mod.olean" "$mod.lean"
done < PUBLIC-STOCK.tsv
while read -r sha mod; do
  "$lean_bin" -o "$mod.olean" "$mod.lean"
done < GENERIC-STOCK.tsv
for mod in Literal Zipper Sweeps Restart Flight Queue Compare Capture Cut Confinement Word Iteration Donor Budget; do
  "$lean_bin" -o "Stair28/$mod.olean" "Stair28/$mod.lean"
done
"$lean_bin" -o Stair28/Independence.olean Stair28/Independence.lean > axioms.txt
cat axioms.txt
grep -Fx "'Stair28.pa_independent' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.txt >/dev/null
grep -Fx "'Stair28.actual_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.txt >/dev/null
if ! "$lean_bin" -o Stair28/Theorem.olean Stair28/Theorem.lean > headline-axioms.txt 2>&1; then
  cat headline-axioms.txt
  exit 1
fi
cat headline-axioms.txt
tr '\n' ' ' < headline-axioms.txt | sed -E 's/[[:space:]]+/ /g' > normalized-axioms.txt
for name in stair28_beeps_infinitely_often stair28_reads_blank_in_state_one_infinitely_often \
    pa_consistent_iff_pa_does_not_prove_stair28_recurrence pa_does_not_refute_stair28_recurrence; do
  grep -F "'Stair28.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" normalized-axioms.txt >/dev/null
done
"$lean_bin" --run Stair28/Replay.lean "$literal" "$marked"

# Rebuild the exact ternary Stair proof

From this directory, with **Lean 4.33.1** and Python 3 on the path:

```sh
bash check.sh
```

Set `LEAN=/path/to/lean` to select an installation, and optionally
`CHECK_FRESH=1` to replay the new modules with `leanchecker --fresh`.
The script compiles in a fresh temporary directory from sources in this
checkout. It checks the literal, beep sidecar, and loader against the
Lean table, authenticates the shared public dependencies, and matches the
expected axiom audit. No private checkout or prebuilt project dependencies
are required. The proofs use only `propext`, `Classical.choice` and
`Quot.sound`.

## Proof structure

1. **Literal, ScopeData, Scope, Orbit.** Check the literal chart and
   the asymmetric invariant of 2,437 source windows. This proves that the
   split logical source follows the original six-symbol two-protector chart
   from blank tape.
2. **Plates, PlateLift, Encoding.** Check the 376 admitted local flights.
   Each uses one to four actual ternary moves, preserves all tape cells
   outside its three-block window, and emits the source event exactly at
   offset zero when marked.
3. **Refinement, PA.** Compose the flights on the full tape and transfer
   the existing Stair-28 padded schedule to native time. A native move
   coefficient of 512 replaces the original 128; event order is preserved,
   not numerical tick equality. The PA sentence is generated from the
   literal ternary table. The inherited witness bound proves that PA
   cannot derive it, while recurrence and soundness rule out a derivation
   of its negation.
4. **Checks.** Check the early literal clocks as supplemental controls, not
   as a proof premise.

`Stair28/` contains the six exact bridge modules for the intermediate
six-symbol source, whose literal textual SHA-256 is
`69d4a4dd24d4e6fae706f0382ecdd382cc50c450dce546885e73c62532c82efd`.
`PUBLIC-DEPS.tsv` pins and orders the rest of the existing public
Stair-28 and generic PA proof dependencies. The theorem statements are in
[`Stair13/PA.lean`](Stair13/PA.lean).

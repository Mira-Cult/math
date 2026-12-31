# Concrete Laver ordinal capabilities

These are thin adapters to the actual native chart theorems in
[laver-algebras](../../laver-algebras/README.md) and the optional ordinary
ordinal interpretation in [laver-ordinal-mathlib](../../laver-ordinal-mathlib/README.md).

- `rankRecursion`: the ordinal rank of each actual actor is the least upper
  bound of its legal successor ranks plus one.
- `exactRankMap`: the native actor rank agrees pointwise with its intrinsic
  quotient position.
- `chartHistoryIso`: a host-level order isomorphism from two seed classes
  followed by the genuine fair-schedule path order to the compiled quotient.
- `cutExhaustion`: every ordinal below a fixed chart's quotient type occurs
  as a class position. This is distinct from the sparse spectrum of designated
  root ranks across all charts.

There is no computability claim for the choice-based isomorphism, nor a new
theory-specific upper or lower calibration theorem here. The independent class-order, descent, embedding, cofinality, and pointwise rank projections are additional actual instances. Cofinality here concerns the history map onto a fixed compiled quotient; it is not a grade-ceiling argument. All named declarations passed strict Lean 4.36.0 with standard axioms only; the rooted accessibility instance is axiom-free.

To share the existing Mathlib cache with the concrete ordinal library, build
that library according to its README, build `../../ordinal-analysis`
using the same Lean 4.36.0 toolchain, and run:
```sh
cd ../../laver-ordinal-mathlib
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$PWD/../ordinal-analysis/.lake/build/lib/lean"; lean --trust=0 -DwarningAsError=true ../ordinal-analysis-adapters/laver-ordinal-436/LaverConcreteCapabilities.lean'
```
Alternatively the local Lake package declares both dependencies explicitly.

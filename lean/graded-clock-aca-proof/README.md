# Literal ACA₀ proofs for fixed-width Arrow Floor histories

This adapter uses the exact primitive-recursive comparator
`Aperture.Graded.ArrowFloor.program d` of the original all-legal arrow-only
clock restriction. It combines the arbitrary-arithmetic-model upper theorem
from `graded-clock-arithmetic` with the canonical arithmetic Henkin model of
the original source logic. It does not replace the comparator, filter the
legal replies, or assume a selected script.

The principal declarations (namespace `L2Logic.ACA0.ArithmeticHenkin`) are:

* `literalLeast d X`: the literal contextual source theorem
  `D T [] ((leastF d X).compile Fin.elim0)`.
* `literalLeastAll d X`: the literal source theorem
  `L2Logic.ACA0.Derives T (.all1 X ((leastF d X).compile Fin.elim0))`.
* `arrowFloorWF d`: the exact shared transfinite-induction source formula
  `L2Logic.ACA0.Derives T (L2Logic.ACA0.PRWellFoundedness.wfF
  (Aperture.Graded.ArrowFloor.program d))`.

This is uniform in each externally fixed finite width `d` and in the
arbitrary additional axiom predicate `T`. The proof permits all legal
physical clock replies. It does not assert a single internally uniform
well-ordering formula over all widths, or identification of the ordinal
supremum with epsilon-zero in Mathlib. The latter needs a separate ordinal
upper-bound calibration, and the existing lower bound alone is not that
calibration. These theorems refer to the original ACA₀ proof calculus, not
a newly supplied restricted first-order PA(B) checker.

Verification: strict trust-zero modular replay of all 13 source modules
and both umbrella modules passed; all axiom reports contained only standard
Lean axioms. No sorry, additional model axiom, or truth-to-derivation premise.

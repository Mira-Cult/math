# Conventional cut rank adapter

Separate Mathlib-dependent adapter. Requires the sibling
ordinal-analysis-mathlib library; the reader core and arithmetic
coding adapter themselves do not require Mathlib.

`chronologicalCutRank` instantiates that library's exact ordinal rank
theorem for the abstract singleton chronological first-failure
strategy at each actual PR finite-cut presentation (m,k>0). The
required infinitude is proved by embedding the explicit sequence of
n copies of D0 0; no rank or cofinality hypothesis is assumed.
It does not assert equivalence of the actual compiled reader with
that abstract strategy, which remains a separate simulation obligation.

Strict standalone Lean 4.36.0 checking succeeded using the compiled
public ordinal-analysis-mathlib and Mathlib v4.36.0 dependency closure.

`OmegaCutRank.omegaCutActualRank` verifies the exact rank of the materialized reader’s actual chronological transcript tree, `Ordinal.omega0`. This is a base-cut demo, not a general positive-index finite-ID lower-bound compiler.

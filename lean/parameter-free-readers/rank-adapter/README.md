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

## Positive actual query ranks and exact cofinality

- `positiveCutDraws` proves the exact actual visible transcript tree, retaining witnessing microsteps.
- `positiveCutActualRank` proves the actual query root rank equals the order type of the primitive-recursive cut presentation for every `m,k>0`.
- `cutTypein` identifies that presentation as a principal segment of the conventional finite-index countable term union.
- `positiveLevelRanksSup` and `positiveRanksSup` give exact least upper bounds of the **actual compiled readers'** query ranks at each fixed positive level and over the union, respectively.

The conventional expressions `ψ₀(Ωₘ₊₁)` and `ψ₀(Ωω)` for these order types are the classical Buchholz identification from the paper; the Lean theorem uses the explicit legal term orders. No claim of full-history upper calibration or literal object-PA replay of every structural numerical fact follows from these rank endpoints.
 
## Full microstep lower-bound transfer

`DrawUntil` records every actual private and draw transition up to a fixed reply count. The stopped trace is unique given those replies, and appending a reply strictly extends the actual labelled microstep history. `ChronologicalReader.queryLeFull` and `fullRankBelowKB` compare the actual visible query rank, full tree rank and valid-history Kleene--Brouwer order type. `positiveAllMeasuresLevelCofinal` and `positiveAllMeasuresCofinal` provide cofinal lower bounds for all three actual measures from the same positive cut readers. No upper bound for arbitrary readers is asserted by this add-on.

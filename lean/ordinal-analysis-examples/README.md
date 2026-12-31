# Mathematical examples and obstructions for ordinal analyses

These modules formalize the concrete comparison, exact-selection,
timestamp-block, chronological-reader and orbit-value constructions in
[Article 1 and Article 5 of the research edition](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/README.md).
They use the reusable theory-neutral ordinal and arithmetic libraries;
they do not import the finite-order arithmetic clock, Laver algebra or
any particular target calculus.

- `ComparisonPR`, `ComparisonRanks` and `ComparisonDegree`: literal
  PR transition and common-label rules, exact tree ranks, and oracle
  comparison/label degrees.
- `BlockDegree` and `TimestampPresentation`: the actual timestamp-block
  order, PR reindexing on all naturals, and oracle-dependent optima.
- `ExactSelectionPR` and `ExactSelectionComputability`: genuine finite-rank
  trees with one uniform PR decision program and the exact selector degree.
- `CoverSearch`, `DomainExtension`, `TerminatingSearch`: exact local
  rank-coverage and executable terminating search.
- `ChronologicalReaderRank`, `PrivateWorkRank`, `PresentationIntervals`:
  ordinary rank comparison, sharp private-work bounds, and certified-family
  initial cuts.
- `OrbitValues`: undecidability of equality and order-respecting
  tie breaking on the explicit halting-dependent orbit fragment, and the
  extensional-majorant obstruction under the stated same-grade laws.

Lean 4.36.0, Mathlib v4.36.0. Build with `lake build`.
The 2,148-job integrated build passed (including shared dependencies).
The theorem declarations and axiom reports, rather than package names,
specify the exact mathematical scope.

## Additional exact mathematical constructions

- `DiagonalTreePR`, `DiagonalTreeRank`, `DiagonalTreeCodes`, and `DiagonalLinearOrder`: for every computable target well-order, a PR tree of rank ω with no recursive decreasing labelling and a PR linear order of type ω with no recursive embedding.
- `ListingRecords`: bounded numerical records and literal PR comparisons for the certified proof-listing construction.
- `StoppingSemantic` and `ConditionalTail`: model-relative stopping and witness implications, and literal PR orders whose comparison depends on the existence of a contradiction certificate.


`GoodsteinNumerics` verifies the numerical hereditary base-change
recurrence, bounded run and literal first-hit graph of the Goodstein
separator example. Its ordinal termination and model-theoretic
strength comparison are distinct mathematical statements.

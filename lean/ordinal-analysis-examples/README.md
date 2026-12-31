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

`ControlledLength.sharpLength` is the exact finite indexed-state
version of Article 1, Proposition 4.4: a decreasing sequence of
\(\omega i+j\) labels with both coefficients bounded by n+s has at most
(n+1)(2^(n+1)-1) states, and an extremal sequence starts at (n,n)
for each n.

`TaskSharpness.rankBelowLabel`, `sharpnessFromTask` and
`sharpnessFromDecreasingLabels` verify Proposition 5.3 with actual
ReadingProblem strategies and correctness, exact transcript rank
recursion, a proof-to-problem map and a lower bound ranging over
all correct strategies. `exactCalibration` and `exactSupremum`
give actual supremum calibration under the explicit limit condition
on the ceiling; they do not silently identify a cofinal subset of
an open successor cut with that successor.

`EvaluatorObstruction.noInternalCofinalEvaluator` verifies the
general Proposition 9.3 directly in the actual well-founded child
relation and its ordinary ordinal rank. Its only admission-closure
hypothesis is the same-level ignored-query extension; the actual
reader which evaluates the requested valid code is represented by
one admitted root and its child for each valid reply. The successor
supremum of valid values is strictly below the admitted-root ceiling.
No decidability of the validity predicate or extra rank assignment
is required.

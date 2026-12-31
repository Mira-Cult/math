# Numerical reader coding adapter

Uses the shared ArithmeticCoding package, not a duplicate coding library.
The reproducible reference for ArithmeticCoding is public math commit
`758959da46ae9e6a96e8f4905ddf12b66160e561`, directory
`lean/arithmetic-coding`. Place that package as a sibling of
parameter-free-readers (matching the release library tree). The parent
parameter-free-readers package itself has no external dependencies.

Numerical comparison uses literal Cantor-packed word codes and the
actual executable legal-history checker:

- `Numeric.compare_iff` identifies all numerical comparisons with the
  invalid-first padded KB order.
- `Numeric.compare_wf` and `Numeric.positive_compare_wf` prove ambient
  WF for the actual parameter-free and acyclic-positive typed readers.
- `Numeric.wordComparePR` is a literal PR2 term for unpadded word KB,
  with `wordCompareAll` proving correctness for every pair of numbers.
- `Numeric.paddedComparePR` is a literal PR2 padding combinator;
  `paddedCompareExact` requires a supplied PR1 zero-on-rejection
  history validity test, which the subsequent runtime modules supply.

The initial two modules passed standalone Lean 4.36.0 strict replay with exactly
the public ArithmeticCoding.Primitive, Pairing, PrimitiveOps and Word
imports; every axiom report uses only standard Lean axioms. The Lake
configuration assumes the sibling dependency layout. These statements
do not yet establish object ID/second-order arithmetic derivability
or ordinal calibration.

Two additional modules close the runtime obligation.
`Numeric.runtimeExact` computes one actual transition as a literal
PR2 program on an encoded configuration and a reply. It proves equality
to the option code of the actual evaluator, by exhaustive constructor
cases. `Numeric.legalPRDecides` runs this transition by bounded packed
word iteration; it supplies the validity test, not a hypothesis about
that test. `Numeric.historyPRExact` gives the
resulting PR2 history order for all natural pairs. Its host WF theorems
are `Numeric.historyPRWellFounded` and
`Numeric.positiveHistoryPRWellFounded`. Primitive operations are
given by a PR3 dispatcher; `Numeric.dispatcherExact` builds it for any
finite roster of literal binary primitive-recursive operations.
This establishes the actual PR history presentation for the formalized
binary-primitive reader language, not a literal object-system derivation
of its well-foundedness or its exact ordinal.

`Numeric.historyPR_step` proves strict descent of the actual PR2
comparator for each legal extension by one charged runtime transition,
including every private transition. `Numeric.topPR` adjoins a new
greatest element (zero), shifting each original history code by one;
`Numeric.topPRExact` checks its comparison and
`Numeric.positiveTopPRWellFounded` proves its ambient well-foundedness.

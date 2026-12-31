# Pure typed iterative collapse infrastructure (Lean 4.36)

This optional package contains the actual grade-preserving, query-free term
syntax for the iterative collapse construction, its proper-type Church record
and decorated-tree operators, and the verified numerical compiler/selected
execution lemmas. The independent order-theoretic calibration remains in the
orbit-positions and Buchholz adapter packages; importing this package does
not assert a new calibration theorem.

Key declarations in `NativeLongAsk.IterativeCollapseTerms`:

- `pureGClosedFormation`, `pureGClosedPure`: the actual closed grade-zero
  term at IndexTy → IndexTy is well-formed and pure. Its current normalized
  prepend ABI uses bottom 1 and top 0; this matches the finite omega-seed
  orbit. The collapse stage uses the input bottom dynamically.
- `collapseViewNumericRep`: exact dynamic numerical mask and comparison
  fields, under the explicitly given input representations.
- `courseAtRep`: actual selected course-of-values Church iteration matches
  its finite table recurrence, under the specified answer/step representation.
- `leastAboveRep`, `scanAboveLeast`, `normalizedChildRep`: exact bounded
  first-success and successive normalized-child numerical behavior under
  supplied numerical branch/comparison/cover representations.
- `repeatCodeTermRep`: finite list repetition with actual selected CBV.
- `JRep` and its constructor/fold laws: selected extensional decorated-tree
  representation, and the reusable class tree/fold representation lemmas.

These statements establish actual syntax and its stated local/numerical
semantic contracts. They do **not** yet prove that applying the whole
`pureGClosed` term to an arbitrary represented coherent index returns the
correct decorated output at every field, or that iterating that term realizes
the ordinal heights of the independent G construction. No such whole-term
semantic calibration is asserted by this package.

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

## Selected numerical and class semantics

The follow-up modules check the complete selected numerical domain,
branch, and cover recurrences (`domainTableRep`, `branchTableRep`,
`coverTableRep`), including arbitrary valid high inputs and actual
finite high-diagonal iterations. Only the admitted-label comparator
must agree with the independent order; arbitrary padded invalid labels
are not assumed to agree. The finite table executes no unused entries.

`normalizedLookupRep` identifies the actual bounded least-success
operation with the original normalized branch index, not simply an
arbitrary equivalent cofinal sequence. The canonical decorated tree
has the exact independent successor/limit/cover descriptors
(`canonicalDecorationMatches`, `canonicalTopMatches`,
`collapseCoverStrict`).

The actual selected class tree representation has value-normalizing
local/global interfaces and an extensional selected L fold. The
mathematical raw-code interpretation satisfies `interpCountableShape`
by the literal seed, addition, collapse and reclassification equations,
including the finite high diagonal. The exact selected
`decorateRawRep` turns a represented matching countable class tree
into its canonical normalized decorated J tree. The actual prepend
lookup similarly preserves the shifted decorated representation under
its explicit admitted-mask hypotheses (`prependLookupRep`).

`pureGCourseFormation` and `pureGCoursePure` check the additive actual
G implementation that captures one shared finite raw-entry step and
uses the verified partial course-of-values combinator. The earlier
inlined implementation remains unchanged. The independent ordinal
calibration is unchanged. These local selected and mathematical
theorems do not yet prove selected semantics of the entire generated
package, collapseAt and finite raw-entry compiler; they are not an
assertion of whole-term G iteration correctness.

## Actual selected local runtime extension

The base selected representation is generalized from typed occurrences to
`RawOccurrences`, which records actual package values and the dependent child
selected by each represented numeral. `Occurrences.toRaw` and its coercion
preserve the original typed source interface as the special case with a
representative-independent child. No unchecked typing assertion about arbitrary
observational numeric representatives is used.

The initial pure grade-zero index now has the full selected index-view
representation (`omegaTypedSeedRep`): literal mask and padded comparator,
coherent finite and limit decorated lookup, and exact cover. The normalized
prepend view and packing/unpacking representation are exact.

`collapseFoldSelected` and `collapseFoldSelectedAt` prove the actual four-handler
Church collapse fold under the explicit operation laws `CollapseFields`,
`HighPackRep`, and actual tag comparator. The retained high branch uses its
original lexical pack-coordinate template, and the collapsed branch performs the
actual finite diagonal. `LocalFoldRep` is the isolated lexical-fold contract
used for subsequent transport induction.

The generated node proofs expose actual tag, containment, index/child,
record witness, direct zero/successor/numeric/add/high constructors, root
extraction and exported fold projection. The actual dependent raw occurrence
roster is reconstructed from the coherent decorated input and actual selected
child callbacks. The local map and mutual-map proofs preserve the represented
class tree under the explicitly stated lower transport/field and local fold
contracts.

These are strict local selected runtime theorems. They are not a claim that
all generated seed/vector/extraction/pack-coordinate operations, the full
finite raw-code interpreter, or unrestricted iteration of the typed G term
have yet been proved semantically correct. The independent ordinary ordinal
calibration remains unchanged.

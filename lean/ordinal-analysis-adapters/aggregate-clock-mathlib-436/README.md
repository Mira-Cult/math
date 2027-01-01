# Exact ordinal calibration of the pure aggregate order hierarchy

Lean 4.36.0. This optional Mathlib adapter leaves the independent pure
operator grammar and order semantics in `aggregate-436`. It imports the
actual fixed-width clock lower embedding in `aggregate-clock-436`, the
actual accepted fixed-stage numerical well-order proof and exact structural
position isomorphism in `aggregate-traversal-436`, and the existing ordinal
rank interpretation in `laver-ordinal-mathlib`.

## Exact equality, per grade and at the union

Import `AggregateFullCalibration`; namespace
`NativeLongAsk.OrderSemantic.AggregateCalibration`.

* `aggregateGradeExact g`: supremum of types of actual successful pure
  synthesized stages equals supremum of ranks of actual fixed-width
  all-legal clocks `cap g d true`.
* `normClockCeiling g`: the same clock supremum equals
  `gradeNorm (g+2)`, the supremum of actual accepted Stock provably
  well-ordered PR presentations.
* `fullOrderTypeExact g`: the **literal** grade-local ordered sum
  `fullOrder g` (all indexed stages, with each actual separator) has
  exactly that clock ceiling as its order type, not merely an equality
  of stage suprema.
* `fullOrderTypeNorm g`: the literal order type equals
  `gradeNorm (g+2)`.
* `fullUnionExact`: the supremum of actual full-order types over all
  grades equals the supremum of the actual fixed-width clock ranks over
  all grades and widths.

The exact theorem statements in source are:
```lean
aggregateGradeExact (g : Nat) :
    aggregateCeiling g = clockCeiling g
normClockCeiling (g : Nat) :
    gradeNorm (g+2) = clockCeiling g
fullOrderTypeExact (g : Nat) :
    orderType (fullOrder g) (fullWF g) = clockCeiling g
fullOrderTypeNorm (g : Nat) :
    orderType (fullOrder g) (fullWF g) = gradeNorm (g+2)
fullUnionExact :
    (⨆ g : Nat, orderType (fullOrder g) (fullWF g)) =
      (⨆ g : Nat, ⨆ d : Nat, rank (Aperture.Graded.cap g d true))
```

## Proof structure

The upper `stageCertificateExact` uses the actual fixed-stage Stock
proof and binary PR padded comparator, not assumed same-grade
well-foundedness. It gives an embedding into its accepted presentation
and the exact valid-image guard. The lower `fixedClockLeStage` uses the
actual pure structural embedding of the literal fixed-width history
order. Its type bounds the actual clock rank by the checked clock history
comparison.

A literal full ordered sum requires more than stage-sup equality.
`prefixPresent` forms an actual finite tagged sum of accepted stage
presentations and numerical separator blocks. `prefixEmbedding` embeds
the genuine first n+1 padded-with-separator stages into that accepted
presentation; `prefixBound` bounds its order type. The full-order upper
uses the actual initial-cut property: all predecessors of any given
position occur in its finite prefix. The lower includes each exact pure
stage into the full order. The resulting equality and the union theorem
do not assume cofinality or well-foundedness of an additional object.

## Exact fixed cutoff and its numerical padding

Import `AggregateCutoffCertificate` and `AggregatePaddedCutType`.
`fixedCutOrderIso g n` supplies the exact bijective comparison-preserving
valid numerical subtype for the genuine prefix of stages 0 through n,
including the separators. The validity guard is literally PR and binary,
identifying the exact image of the stage-indexed numerical map. Restricting
the same accepted tagged sum to that guard via the previously proved
Henkin model cut closure yields `prefixCutStock`: an accepted object
Z_(g+2) derivation of the literal WO sentence for `prefixCutPR g n`.

The all-natural-number comparator has precisely the additional initial
numeric padding specified in the paper. `rejectedType g n` proves that
the rejected codes have order type ω (explicitly infinite in numeric order).
`cutSumIso` is the exact all-N order isomorphism to the lexicographic sum
of rejected codes and the actual finite prefix; hence
```lean
paddedCutType (g n : Nat) :
    Ordinal.type (CutLT g n) = ω + Ordinal.type (PrefixLT g n)
```
No invalid position is identified with a pure structural position.

## Exact capability dictionaries

Import `AggregateCapabilities`. The neutral `SupremumCalibration`
dictionaries `aggregateStageCalibration`, `aggregateFullPrefixCalibration`,
`aggregateFullUnionCalibration`, `aggregateStageUnionCalibration`, and
`aggregatePaddedPrefixCalibration` refer to these actual families. The
directed initial-cut exhaustion is calibrated by `fullPrefixSup`.
`numericalWFMeaning` proves the literal WO formula semantics independently
of any accepted proof (the actual Stock standard satisfaction relation).
`stageObjectWF`, `prefixObjectWF`, and `exactPerGradeCuts` bind the actual
same-grade proof and formula meanings. Both `stageEffectiveNotation`
and `cutoffEffectiveNotation` use the existing actual primitive recursive
ABI of the literal binary comparator and actual strict total order.

No cross-grade initial segment assertion is made.

### Pure order type comparisons

`PureRootOrd` gives the actual ordinary order type of a grade-certified pure root, obtained from the existing semantic evaluator and its exact finite addresses. `PureSwitchOrder` proves the no-hit and eventual-hit switch-sum order equalities by explicit address embeddings, the majorizing repeated order construction, and the literal ordinary values ω and ω·ω. It does not equate extensional order values with structural notation-address equality.

## Ordinary indexed collapse of the actual open aggregate

Import `OpenAggregateCalibration`. The independent finite-kind synthesis
uses exactly one additional opaque base-order parameter (`openRoot`),
not a proof roster. The checked evaluator transports that input through its
actual full polymorphic computation. `prefixFunctor g n` is the order
functor with initial ω and the actual first n+1 open stages, each with its
separator. Its finite supports, well-order preservation, initial prefix
embeddings into the full union, and exhaustive union are checked in
`OpenAggregateFunctor`.

`alphabet g n` gives the exact numeric full-support trace bijection. Each
label specifies an arity, a finite address with even tags marking input
atoms and odd tags marking fixed index branches, and its unique least
finite acceptance fuel. Admission is a total bounded numerical test;
structural comparison and finite numerical relabeling execute no evaluator.
`decision g n` proves this exact finite trace comparison table, including
all increasing tuple substitutions. `ordinaryCollapse g n` interprets the
literal indexed first-order term grammar by the ordinary minimal collapse
on ω₁; `ordinaryNotationWF` and `ordinaryDecision` prove host
well-foundedness and exact executable syntax comparison. `ordinaryConstantEmbedding`
maps the actual empty-input order into literal zero-arity terms.

`closedStageIntoOrdinary` proves that every successful closed stage embeds
in some finite ordinary open cutoff, by contextual graded renaming and
the original full logical majorization. Consequently
```lean
ordinaryCofinalLower (g : Nat) :
    gradeNorm (g+2) ≤ ⨆ n, ordinaryStageType g n
```
This is the exact per-grade cofinal lower bound. The same-grade object
Stock proof of well-foundedness of each **open collapsing** cutoff (and
hence the reverse norm bound) is distinct from the existing accepted
Stock proof for the closed aggregate cutoff and is not claimed here.

## Literal PR ordinary indexed collapse codes

Import `OpenAggregateNumericBH`. The actual independently generated
finite trace functor is unchanged. `flatAlphabet` / `flatDecision`
interpret the literal primitive-recursive trace labels and pair
comparison of the traversal package with one unique full-support
receipt per original finite trace. `multiplicityDecision` proves
that sparse ranks (counting all argument occurrences) give the same
relative finite trace comparison as the dense finite amalgamation.

`numericLessDenotes` proves exact comparison with the genuine
ordinary ordinal denotations by induction on strictly smaller pairs
of finite node codes. `numericLegalRawIff` identifies every admitted
raw natural with a legal denoting indexed ordinal tree, and conversely.
`numericIso`, `numericCanonicalIso` and `numericWF` give the exact
order isomorphism and host well-foundedness. `flatEndpointExact`
proves changing the canonical trace receipt alphabet leaves the
ordinary ordinal endpoint unchanged under the same minimal collapse.
`numericOriginalIso` therefore identifies the literal PR numerical
notation with the *original* independent aggregate cut's initial
ordinal segment, not just an order of some unrelated ordinal rank.

The literal PR programs are `bhLegalPR g n : PR 1` and
`bhComparePR : PR 2`. Their legality/comparison, actual ordinary
denotation, exact initial-segment semantics and endpoint transfer are
kernel-checked. Literal same-grade source proof of arbitrary-input
WOP and its ordinary BH fixed-cut transfer are still separate; this
host WF theorem is not a literal Stock derivation.

Import `NumericAggregateCalibration` for the exact host order-type
equality and lower calibration:
```lean
numericStageTypeExact (g n : Nat) :
    numericStageType g n = ordinaryStageType g n
numericCofinalLower (g : Nat) :
    gradeNorm (g+2) ≤ ⨆ n,numericStageType g n
```
Thus the literal PR numeric notation carries the earlier proved exact
cut order types and their cofinal lower bound. The upper same-grade
source proof is not inferred merely from this host result.

## Effective numerical notation dictionary

Import `NumericAggregateCapabilities`. The executable PR checks `numericLegalBitPR` and `numericCompareBitPR` use the actual finite trace grammar, with both comparison operands required legal; all raw codes produce a bit. `numericEffectiveNotation` supplies the theory-neutral `EffectiveWellOrderedNotation` dictionary in the literal PR ABI. `numericOrderIsomorphism` identifies the legal carrier with the original ordinary trace cut. The order isomorphism is a host-level witness, not an assertion that its inverse is primitive recursive or a same-grade source derivation.

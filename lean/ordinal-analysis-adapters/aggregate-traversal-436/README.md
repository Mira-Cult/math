# Fixed-stage aggregate order in finite-order arithmetic

The pure operator grammar, evaluator, and structural address order live
independently in [aggregate-436](../aggregate-436/). This optional adapter
proves their finite-order arithmetic upper bound using a literal primitive
recursive numerical presentation with finite receipts.

## Exact stage order and object-theory well-foundedness

Import `TraversalStageOrderIso`. The main result is
`NativeLongAsk.OrderSemantic.TraversalPositionHost.fixedPureStageOrderIso`.
For each successful synthesis
`(semanticAlgebra g).synth b b OrderFormation.root = some p`, there exist
a source code `q` and a bijection
```
e : (potentialOrder p).Carrier → {r : Nat // unary (validPosition q) r = 1}
```
such that
```
test (paddedPositionBefore q) (e a).val (e b).val = 1
  ↔ (potentialOrder p).lt a b
```
and there exists an actual accepted Stock proof:
```
∃ proof : Pf,
  infer (Ctx.empty (g+2)) proof =
    some ⟨[], [WO (formula (paddedPositionBefore q))]⟩
```
The accepted well-order sentence concerns the **all-natural-number padded
comparison**. The order isomorphism concerns its **valid canonical receipt
subtype**, exactly the independently defined pure structural stage order.
Invalid receipt codes form an initial numerically ordered block; they are
not additional positions in the pure order.

The pure order meaning is unchanged. The adapter chooses least receipts
for addresses using actual selected child/tag computations solely to give
an elementary numerical presentation. There is no source-proof roster in
stage synthesis and no assumed stage well-foundedness in the proof.

## Checked construction

* `StageTraversalStock`: `stageTraversalComp`, `stageTraversalStock` prove
  the actual auxiliary traversal's computation and numerical receipt-order
  well-foundedness in the named finite-order source theory.
* `TraversalEval`, `TraversalTags`, `TraversalObservations`: the pure
  evaluator is realized by actual silent selected source execution;
  constructor tags and child reply traces are exact.
* `TraversalPathReceipt`, `TraversalPathExactness`: actual finite path
  acceptance, labels, and last-reply observation, with model-side dependency
  reachability.
* `AddressModelOrderCore`, `ExponentModelClosureCore`,
  `TraversalPositionReceipt`, `TraversalPositionStock`: the literal PR
  structural comparison and flat backward-referencing row receipts are
  interpreted in each relevant arbitrary Henkin model. Internal induction
  and local constructor closure yield
  `NativeLongAsk.OrderSemantic.TraversalPosition.fixedStageStock`.
  Product comparison orders the second factor first, matching the actual
  pure structural comparator.
* `TraversalObservationReceipts`: canonical actual tag/child paths exist
  and agree with the pure ground constructor.
* `TraversalPositionHost`: local row checks, full receipt acceptance,
  and extension preserving all earlier child references are exact.
* `TraversalStageOrderIso`: every true pure valid address has an accepted
  flat receipt (`receiptComplete`), every accepted flat receipt names a
  true address (`receiptSound`), least receipts are unique, and comparison
  is preserved and reflected. `fixedPureStageEmbedding` gives the upper
  embedding; `fixedPureStageOrderIso` additionally gives the exact
  valid-subtype isomorphism and the accepted object-(Z_{g+2}) proof.

Lean 4.36.0. This closes the named-theory fixed-stage upper of Article 4,
Theorem 13.1(i), for this literal PR presentation of the actual pure
structural order.

## All-natural-number order dictionary

Import `TraversalPaddedOrder` for the actual strict total
`RelationalOrder` on every natural-number code, including invalid codes.
`paddedOrderExact` reflects and preserves the literal binary PR comparison;
`paddedBit` proves its binary-valued numerical outcome;
`paddedOrderWF` proves host well-foundedness, and `validIntoPadded`
embeds the exact valid subtype as the final block. This is a dictionary for
the same comparator already proved in the named source theory by
`fixedStageStock`, not another ordering or an assumed WO.

## Actual open aggregate traversal

Import `OpenStageTraversalStock`. The independent actual open stage
has one additional base-order variable. `OpenAggregateTraversal` closes
its eight target-context entries with the same pure operators and
join dictionary, then substitutes the same typed traversal primitives
plus the terminal tag 6 for the open input. `openStageTraversalG` is the
checked grade-g typing proof of that exact generated root.
`openStageTraversalComp` proves the actual computation invariant in
each Henkin model of Z_(g+2), and
```lean
openStageTraversalStock {g b : Nat} {t : NativeLongAsk.Term}
    (h : openStageTraversal g b = some t) :
    ∃ q : Pf, infer (Ctx.empty (g+2)) q =
      some ⟨[],[WO (formula (beforeCodePR sourceI (tmCode t)))]⟩
``
is its accepted literal Stock proof for the full numerical
**traversal receipt order**, not yet the open structural order with
arbitrary inputs or its ordinary indexed collapse. Those relative
operator and fixed-point transfers require separate justification.

### Exact standard-model open traversal coordinates

Import `OpenTraversalCheck` for the full coupled simulation. The marked
runtime records the designated atom explicitly and erases it to either
zero (the baseline) or the original inert open evaluator marker.
`Run.markedEval` simultaneously proves actual marked evaluation and erased
selected traversal, without conflating a marked atom with an ordinary
constructor. `openStageTraversalRealizes` connects the exact synthesized
open stage and its actual typed traversal; `ShapeTraversal.observe` and
`ShapeTraversal.child` handle all constructor tags (including terminal 6)
and each actual numerical indexed child. The new literal PR
`openCanonicalTag` extends the existing canonical tag observations by 6.
The existing canonical child receipt checker is unchanged.
`ActualNode.childStrict` proves strict descent of each actual constructor
child in the same literal traversal KB relation proved well-founded by
`openStageTraversalStock` at Z_(g+2).

`actualStageTraceExact` identifies the same structural address in both
receipt presentations for every fixed successful open stage:
```lean
actualStageTraceExact {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : Address) :
    TraceAdmits k (code t) a ↔ StageAdmits g b k a
``
Thus the two standard-model presentations have identical structural
coordinates, comparison and input-atom supports/relabelling, even though
their receipt numbers can differ. `traceCheckExact` supplies a checked
bounded executable admission test with eventual acceptance for every
valid coordinate. This is a Lean executable Bool checker, not yet a
literal PR AST for the full open flat receipt checker. The source
receipt order proof already exists; arbitrary-input WOP and the
same-grade source proof of the ordinary indexed collapse itself require
further object-level transfer. No uniform across-cutoff proof is claimed.

### Literal PR certificate order for the open stage

Import `OpenTraversalFlatOrder` for the numeric receipt presentation.
`openValidReceipt : PR 2` and `openLeastPosition : PR 2` are actual
primitive-recursive expression trees. The key is (source, (input arity,
structural address)); the receipt is a word of finite, backward-indexed
rows and a selected row number. Each row checks the actual canonical
tag and child receipts. Even index tags mark the finite input atoms and
odd index tags the true indexed-sum positions. Empty exponent lists
also require the actual child receipt.

`openFlatReceiptComplete` extends any accepted prefix by finitely many
rows for each actual coordinate; `openFlatReceiptSound` reconstructs
a legal coordinate by induction on the row index, including the
nonincreasing exponent condition. Consequently

```lean
actualStageFlatExact {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : Address) :
    (∃ r,test openValidReceipt r (encode (code t) (encode k a.code))=1) ↔
      StageAdmits g b k a
```

is exact for every finite input arity and successful open stage.
`openValidPosition q k : PR 1` checks the least receipt for its actual
address, and `openPaddedPositionBefore q k : PR 2` puts invalid
receipt codes into an initial ordinary numerical block and compares
valid codes by the original address comparator.
`openCanonNameExact`, `openCanonNameInjective`, and
`openCanonNameSurjective` give the exact valid-code order isomorphism.
The name selection is existential/noncomputable at the host type level;
the receipt validity and strict comparison are literal PR expressions.

This is stronger than the preceding bounded Lean checker: it gives a
literal primitive-recursive receipt presentation and standard-model
coordinate equivalence. It does not by itself claim a literal
Z_(g+2) derivation of its arbitrary-input well-ordering principle or
of the resulting ordinary collapse.

### Actual primitive-recursive finite trace alphabet

Import `OpenTraversalLabelPR` for the entire finite-prefix trace
alphabet and its relative pair comparison. `flatLabelPR g n : PR 1`
is literal primitive-recursive admission for fixed external grade and
cutoff. It checks the original arity/address/receipt layout. The finite
dispatch roster is obtained from the already synthesized open
traversal terms at the fixed stage numbers. Base and separator positions
have receipt zero; a body coordinate has its actual least flat
receipt. `atomsMemberPRExact` and `fullSupportPRExact` check the
original finite support literally. `relabelAddressPRExact` computes the
original relabelling along any packed finite input map.

`flatLabelRawExact` proves raw admission equivalent to the original
structural prefix coordinate, the canonical flat receipt and full
support, rejecting malformed address codes. `flatLabelCanonExists`
and `flatLabelCanonUnique` identify one canonical numeric code for
each original full-support prefix coordinate. The literal PR
`flatLabelPairPR : PR 4` compares two such coordinates after their
two finite input maps are supplied as packed words;
`flatLabelPairExact` proves the exact original coordinate comparator.
No actual ordinal or semantic denotation is passed to this program.

These are numerical ABI theorems for the actual independent aggregate
trace family, not a source-proof enumeration. The direct literal
same-grade derivation of arbitrary-input WOP and of the indexed BH
syntax remains a separate task.

### Literal numerical indexed BH notation

Import `NumericBHLegal`. A finite node is coded by one plus the
Cantor pair of its trace label and packed child list. The comparison
`bhComparePR : PR 2` is an actual pair-of-node course recursion.
Relative pair ranks count each child's own index and the number of
strictly smaller arguments in the opposite list. This uses only
earlier cross comparisons; the two support guards compare a proper
child against the opposite parent. In particular reversed parent
comparisons are earlier by strict decrease of the Cantor diagonal
sum, not by an unproved monotonicity of pair coordinates.

`bhCompareRuleExact` proves the literal program satisfies the
two-clause BH comparison rule on every raw finite node pair.
`bhLegalPR g n : PR 1` is one-tree course admission checking the
actual full-support trace label, exact child arity, all increasing
argument comparisons and recursively admitted children.
`numericLegalNodeExact` proves that law in both directions;
`numericLegalNotZero` and `indexedNodeRecode` account for all raw
numerical inputs. It is not necessary to assume any ordinal
denotation or proof code inside either program. The optional
Mathlib adapter supplies the exact actual ordinal interpretation.

## Arbitrary source-model comparison and trace infrastructure

Import `OpenTraversalModelSource` for the literal model-local equations
of raw ordinary indexed BH legality and comparison. The exact finite
cross-rank word reflects the underlying order when the displayed support
is linearly ordered. Actual open traversal admission, support and
renaming are decoded in arbitrary source models, including atoms and
the selected stage receipt.

The reusable source theorem `FiniteOrderAnalysis.HenkinBHLinearity.Presentation.linear`
derives strict linearity from the two comparison clauses and local trace
order, by internal numerical induction. The theorem
`FiniteOrderAnalysis.HenkinBHAccessibilityWeak.Grammar.noBadOfTrace`
derives no-bad-set well-foundedness from the actual comparison
alternatives and source-visible trace preservation on accessible supports.
Both transfers are now instantiated for the original numerical ordinary
indexed BH cuts. Source-visible numerical induction proves equality and
comparison parity between actual-value relabelled finite traces and the
literal pair-rank program. Canonical full support recovers the sorted
argument roster from the actual trace, and the unique least receipt
recovers the original raw node. This proves trace injectivity and
strict linearity of the actual BH comparator. Independent same-grade
typed traversal normalization then gives trace WOP on accessible supports,
so the minimal-bad-root argument yields source well-foundedness.

The exact endpoint is
`NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal.actualFixedCutStock (g n : Nat)`.
It gives an accepted original Stock derivation at grade g+2 of
`WO (formula (paddedActual g n))` for every externally fixed natural
grade and prefix cutoff. The comparator is the original
`bhComparePR` on successfully admitted `bhLegalPR` codes; the
invalid codes form a numerical initial block. The theorem uses no
host ordinal-rank or external trace-WF premise. Its proof is via the
actual same-grade source Henkin semantics and completeness; it asserts
existence of a finite accepted derivation, not a primitive-recursive
proof producer or a source-internal uniform assertion over all cutoffs.

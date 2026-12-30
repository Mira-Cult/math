# Binary-tree Laver algebras and ordinal calibration

**Mira**

[Editable manuscript: An Algebraic Ordinal Analysis of Finite-Order Arithmetic](paper/paper.tex).

A well-founded countably branching choice tree can be represented by a carrier of binary trees equipped with the endomorphic Laver row recurrence. The construction retains the actual legal operands. A safe right-leaf marker lift preserves old move ranks, adds a new greatest class under the stated reserve/staircase invariant, and coherent increasing unions realize suprema. Mutual annihilation of paired actors gives an intrinsic quotient. For a fair source choice-tree of visible rank rho and a seed of greatest rank gamma, the designated root has rank gamma + omega^rho. This ordinal identity is conditional on the usual ordinal arithmetic interpretation of the chart-order types. The arithmetic application uses the original proof-dependent finite-kind reader and a direct same-sort reducibility and marker-address argument. The historical paid-history comparison is a separate route, not a premise of the new fixed-root proof.

[PDF manuscript](paper/paper.pdf).

## Reader's guide to the Lean formalization

The [intrinsic Laver algebra library](../../../../lean/laver-algebras/README.md) contains the geometry, multiplication and rank theorems, without any arithmetic or clock-machine dependency. The [Laver arithmetic bridge](../../../../lean/laver-arithmetic-bridge/README.md) contains the independent upper proof and original intrinsic contradiction descent. Both use Lean 4.36.0 with no Mathlib dependency; the [thin ordinal-analysis adapter](../../../../lean/ordinal-analysis-adapters/laver-436/README.md) exposes selected capabilities without owning the mathematics.

For algebra alone, depend on the `laver_algebras` Lake package:

```lean
import LaverAlgebras
#check NativeFiniteActorLD.classProductExact
#check NativeFiniteActorLD.classMapCovers
```

For the arithmetic application, depend instead on `laver_arithmetic_bridge`:

```lean
import GraphMarkerOriginalDirect
#check Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent
```

The table identifies the exact local theorem rather than treating the entire manuscript as one imported theorem.

| Paper result | Source declaration and scope |
|---|---|
| Actual row evaluation and safe lift, §§3–4 | [NativeSemanticSafeLift.lean](../../../../lean/laver-algebras/NativeSemanticSafeLift.lean), **`NativeLazyReceipt.Semantic.Good.lift`**; actual tree carrier membership, downclosure, inactive reflection, total row evaluation and well-foundedness under the safe fresh-reserve lift. |
| Compiled staircase and intrinsic quotient, §5 | [NativeCompileLocalStair.lean](../../../../lean/laver-algebras/NativeCompileLocalStair.lean), **`NativeFiniteActorLD.allCompiledStair`**; [NativeIntrinsicStairQuotient.lean](../../../../lean/laver-algebras/NativeIntrinsicStairQuotient.lean), **`NativeFiniteActorLD.classProductExact`** and **`NativeFiniteActorLD.classMapCovers`**. These are exact product and coverage claims for the constructed staircase, not external rank annotations. |
| Old classes, successor lift and union, §6 | [NativeIntrinsicClassGeometry.lean](../../../../lean/laver-algebras/NativeIntrinsicClassGeometry.lean), **`NativeFiniteActorLD.gameClassInitial`**, `liftClassSuccessor`, `unionClassSup`. The order embeddings and class geometry are checked; ordinal arithmetic is a separate interface. |
| Exact exponent calculation, §6 | [NativeOrdinalActualSchedule.lean](../../../../lean/laver-algebras/NativeOrdinalActualSchedule.lean), **`NativeOrdinalActualSchedule.actualCompileType`** and `actualCompileGreatestType`. The premises explicitly supply ordinal arithmetic operations/laws, chart-order-type valuation respecting lift/union, and the source rank equations. [NativeOrdinalFairSum.lean](../../../../lean/laver-algebras/NativeOrdinalFairSum.lean) establishes the fair-sum calculation using those laws rather than assuming the desired exponent identity. No instantiation by a concrete ordinal library is claimed. |
| Ordinary inverse-limit obstruction, §8 | [NativeOmegaOrdinaryObstruction.lean](../../../../lean/laver-algebras/NativeOmegaOrdinaryObstruction.lean), **`NativeFiniteActorLD.noOrdinaryOmegaHom`**. The counterexample is the specified rank-omega chart and a multiplication homomorphism reflecting terminality; this is not a prohibition on every enriched ordinary-table representation. |

The geometry formalization uses proof predicates to express that a carrier's admitted row game is well founded. Its first-representative enumeration is computable, not claimed primitive recursive. The new marker-address representation avoids that enumeration: the two seed classes followed by extension-first Kleene–Brouwer paths in the fairly repeated source tree are exactly the chart's intrinsic classes.

## Direct intrinsic marker-address analysis

The revised manuscript proves an independent same-grade upper using the current explicit finite-kind typed grammar. For a fixed root, finite-sort reducibility proves that every reply stream terminates. A descending sequence of valid marker addresses would give an infinite selected computation along one stream. Combining this upper with the historical original-source compiler supplies exact calibration without importing the old paid-history rank-cut theorem. The separate grade threshold of the historical numerical history orders remains a separate theorem.

The new numerical adapter is checked independently of a well-foundedness or soundness premise. A receipt status function and fair schedule are literal PR inputs; a path contains each child index and the least successful receipt for it. Checking leastness is bounded. The comparator orders valid index words, with two seed codes and an initial invalid-code block. Exact descent is a theorem of the literal comparison, not of an approximate ordinal bound.

| New result | Exact declaration / evidence |
|---|---|
| Literal PR comparison and strict total order on all natural codes | [`GradedClocks.MarkerAddress`](../../../../lean/graded-clocks/GradedClocks/MarkerAddress.lean): `beforeCodePR`, `beforeCodeExact`, `beforeCode_irrefl`, `beforeCode_linear`, `beforeCode_trans`. Optional import `GradedClocks.MarkerAddress`; no change to the default clock root. |
| Exact receipt append and local numerical descent | Same source: `appendOnePR`, `appendGuardPR`, `localLiteralDescent`. All numerical functions are actual PR syntax. |
| Actual source, macro, canonical numerical flags and root instance | [Native checker sources and replay scope](source-endpoints/marker-address/README.md): `actualSourceExact`, `actualMacroExact`, `actualSyntaxFlagExact`, `markerNativeExact`, `nativeQueryMacro`, `nativeQueryReceipt`, `nativeQueryLeaf`, and `rootLocalPRA`. Checked together on actual native macro and canonical syntax, not a generic supplier alone. |
| Arbitrary-model packed-word and bounded-scan lemmas, literal local object-PRA descent | [`MarkerAddressModel.lean`](../../../../lean/laver-arithmetic-bridge/MarkerAddressModel.lean) and [`MarkerAddressPRA.lean`](../../../../lean/laver-arithmetic-bridge/MarkerAddressPRA.lean): `ObjectProof.localDescentProof`, a literal `Derives plain [] (ObjectProof.localDescentMatrix M q)`, without a well-foundedness premise. These theorems are included in the shared library closure. |

The object-PRA matrix has free numerical variables `a,r` and states that if the actual `appendGuardPR(M,q)(a,r)=1`, then `beforeCodePR(M,q)(appendOnePR(a,r),a)=1`. It does not assert that a contradiction proof supplies an admitted quiet-query receipt at each private microstep. The separate paid-history theorem below instead supplies an explicit primitive-recursive contradiction trajectory. The new same-sort argument now has a kernel-checked literal Stock proof-existence theorem for every fixed admitted finite-kind typed root. It includes the exact historical numerical comparator and a checked raw forward-typing adapter, with explicit closedness and finite accepted source trace. The old historical `TypedFwd`/`LongTerm` declarations remain unavailable for a direct adapter replay. See the [independent upper source guide and checked endpoints](source-endpoints/independent-upper/README.md). The separate historical paid-order declaration adapter is not claimed to have been reconstructed.

## Historical compiler and paid-history comparison

The following older declarations are retained as **historical source endpoint excerpts**, distinct from the complete current-source replay. They are not inputs to its replay script. Their statements distinguish the actual algebraic move tree from the coded paid history. For context, see the [operational source-reader guide](../operational-ordinal-analysis/README.md).

- [NativePRCanonicalAlgebraCut.lean](source-endpoints/NativePRCanonicalAlgebraCut.lean): **`NativeLongAsk.FinitePlan.Numeric.GradedRoot.paidAlgebraCovers`** proves both directions of the actual algebraic move / guarded paid-tree coverage correspondence. **`exactNativeAlgebraRankCut`** matches the strict downward rank cut of all independently typed grade-g roots to the source well-order cut at ceiling g+2. The proof imports `exactPlayRankCut` for the upper and cofinal lower bounds. The per-fixed-root upper is a source derivability claim, not an internal universal soundness theorem over all roots.
- [NativeActualStrictAllGrades.lean](source-endpoints/NativeActualStrictAllGrades.lean): **`NativeLongAsk.FinitePlan.Numeric.actualAlgebraRankTower`** states monotonicity, every strict finite successor, equality of strict rank cuts, and the finite-proof union. Its imports contain the typed source model and admission checker; this excerpt alone does not establish those premises.
- [NativeAbortGlobalInterface.lean](source-endpoints/NativeAbortGlobalInterface.lean): **`NativeModelAbort.globalCalibration`** states the separate primitive-recursive numerical history-order calibration, including same-grade fixed widths, exact grade cuts, next-grade proof threshold g+3, global cut, and no proof in the finite-order union. The variant `globalCalibrationWithDescent` specifies the exact old graph-descent object-PRA premise. The historical original-source recoder discharges it by the model-level seat equality below. Neither statement identifies numerical history codes with intrinsic same-chart quotient representatives.

### Original-proof contradiction descent in the paid order

Let `provesPR` be the original bare Stock proof checker for a contradiction. The actual old-source graph seat and the original compiler's `wide01` trajectory coincide in every PRA model, including nonstandard ones; this identifies the literal premise without a well-foundedness or proof-search assumption. The guarded compressed arm then records the original compiler's successive digits in the existing calibrated all-grade raw+compressed order.

| Result | Exact declaration and verification scope |
|---|---|
| Seat equality and the native 0=1 object derivation | [NativeOldSeatBridge.lean](source-endpoints/original-seed-paid/NativeOldSeatBridge.lean): `exactSeat`, `stepModel`, `oldGraphDescentFromIngress`, `nativeDescent`. Fresh strict source replay against compiled shared arithmetic/recoder dependencies; standard-only axiom reports. |
| Bare Stock source and calibrated paid-history instantiation | [NativeOldSeatActual.lean](source-endpoints/original-seed-paid/NativeOldSeatActual.lean): `OriginalSource.seatExact`, `oldDescent`, `globalDescent`. Exact small historical source-level composition, not a freshly replayed joint import closure. [Proof map and exact dependencies](source-endpoints/original-seed-paid/README.md). |

The theorem's mark is `abortContradictionMarkPR reverseDigits sourceAbortGradePR first launchPR`, and its comparison is the literal `actualGlobalCode` of the calibrated paid order. The proof does not require producing a full quiet-query normalization receipt for each private microstep. The intrinsic marker order has a separate local object-PRA theorem and a different notion of position.

The revised manuscript uses the historical original-source reader/coverage theorem, but proves the fixed-root upper directly through the intrinsic marker order and finite-sort reducibility. A checked actual Stock proof-existence theorem for the explicit finite-kind raw grammar now formalizes that argument. The historical paid-history declarations provide the separate calibration and separation comparison. The geometry package alone does not supply the arithmetic proof. These endpoint excerpts remain useful for inspecting exact statements, not a runnable reconstruction of the broader source-typing, model and numerical-receipt theorem family.

## Intrinsic contradiction descent via physical graph charts

A second intrinsic chart family now uses actual physical graph moves rather
than quiet-query macros. Every receipt is zero. Its fair staircase class order
has exact grade and union calibration using the established graph rank cuts.
The universal greatest root is removed by a checked PR reindexing. The
original contradiction trajectory descends in this rootless intrinsic order,
not through the paid history order.

See the [physical graph chart guide and source endpoints](source-endpoints/physical-graph/README.md).
The numerical graph marker, tree geometry, and object-PRA transformation of
the literal graph-descent derivation were freshly checked. The actual original
Stock checker and exact intrinsic contradiction matrix are now joined in
[`originalIntrinsicDescent`](../../../../lean/laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean),
with [strict joint replay and axiom receipt](source-endpoints/physical-graph/GraphMarkerOriginalAudit.log).
This does not claim that the old visible-only chart charges silent microsteps
or that a PR producer exists for every visible macro.

## Reproduction

Use the [public shared library](../../../../lean/laver-arithmetic-bridge/README.md), which replaces the old standalone geometric source bundle. From the repository root, run

```sh
python3 lean/laver-arithmetic-bridge/replay/replay.py /path/to/empty-output-directory
```

The previous layout at [740df9cd](https://github.com/Mira-Cult/math/tree/740df9cd08058788f9fa5498c60be143a45a6369/lean/algebraic-ordinal-analysis) was checked as a complete 2,238-module closure with 54 joint roots. The intrinsic algebra now has a separate library and the proof-to-algebra bridge has its own package. See the [exact receipts and scope](../../../../lean/laver-arithmetic-bridge/README.md#verification). The former 50-module standalone geometric replay is preserved at [its immutable historical revision](https://github.com/Mira-Cult/math/tree/5c10334da65c4f90cf0907765f5107d01d85b1ea/notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/formalization). It is not installed as a separate current provider.

Build the paper with two runs of pdfLaTeX on paper/paper.tex.

Mira posed and directed the research. OpenAI assistants developed the mathematical arguments, proof implementations and manuscript.

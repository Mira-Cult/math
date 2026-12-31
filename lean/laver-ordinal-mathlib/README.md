# Concrete ordinal ranks of Laver charts

This optional Lean 4.36.0 package interprets native binary-tree chart ranks
in Mathlib's actual ordinal type (the quotient of well-orders). It imports
the intrinsic Laver library, not an arithmetic calculus or a proof listing.
The intrinsic library remains usable without Mathlib.

| Result | Declaration in [NativeConcreteOrdinal.lean](NativeConcreteOrdinal.lean) |
|---|---|
| Native fair scheduling arithmetic in ordinary ordinals | `NativeConcreteOrdinal.ordinalOps` |
| Actual quotient order type, lift successor, union supremum | `chartType`, `liftType`, `unionType`, `valuation` |
| Source rank defined by well-founded recursion | `sourceOrdinalRank`, `sourceOrdinalSpec`, `sourceOrdinalLeastUpper` |
| Every legal right multiplication decreases the intrinsic position, which is the exact move rank | `gameStepStrict`, `actorPositionRec`, `gameRankIsPosition` |
| Compiled root from a two-label seed has rank `1 + ω ^ ρ` | `compileConcreteRank` |
| General good seed: quotient type and greatest-class formula | `compileConcreteType`, `compileConcreteGreatestRank`, `compileConcreteArbitraryRank` |

All ordinal operations, quotient valuations, and rank recursions are instantiated;
they are not supplied as hypotheses of the final rank theorems. The source graph
is required to be well-founded and its active successors fairly scheduled, as in
the mathematical statement. This package provides the structural algebraic and
ordinal calculation of the chart, not the separate finite-order arithmetic
compiler or its theory-specific well-foundedness proof.

## Reproduce

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
MATHLIB_CACHE_DIR="$PWD/.mathlib-cache" lake exe cache get Mathlib.SetTheory.Ordinal.Principal Mathlib.SetTheory.Ordinal.Family Mathlib.SetTheory.Ordinal.Rank
lake build NativeConcreteOrdinal
lake env lean --trust=0 -DwarningAsError=true NativeConcreteOrdinal.lean
```

The pinned dependency is Mathlib v4.36.0; see the manifest. The targeted cache
downloads only the ordinal import closure. The Lake build may advise switching
to the module system; the file is intentionally a legacy bridge because the
intrinsic library has not yet been ported to the module system. Strict
individual Lean elaboration passes. All eleven printed endpoint axiom reports
contain only Lean's standard axioms.

## Exact-ceiling obstructions

`StockCeilingObstruction.stockCeilingStrict` proves Article 1,
Proposition 9.1 for the actual presentable orders of every Z_k (k≥2):
the concrete PR successor comparator has type α+1 and an accepted
same-sort Stock proof, so each certified order has type strictly below
the exact grade norm. `certificateCeilingStrict` is the theory-parametric
version with a proof predicate, its well-order soundness, and its
closure under this exact successor comparator. The literal Stock
closure is proved in `FiniteOrderAnalysis.HenkinOrderSuccessor`;
the distinct ACA₀ syntactic proof of the implication is not asserted
here.

`NativeEvaluatorObstruction.nativeCofinalEvaluatorImpossiblePlus`
and `pureCofinalEvaluatorImpossible` prove Proposition 9.3 for actual
same-grade finite closed raw typed query terms. The constructed
reader literally asks for a code, applies the evaluator, and invokes
the uniform reader. Typedness, closed scope, and the selected β
macro are proved. The code-value supremum (even their successor
supremum for the direct run premise) is strictly below the calibrated
grade norm. No decidability of valid grammar codes, abstract
closure under universal readers, or separate normalization premise
on all invalid inputs is assumed.

## Continuation profiles and ordinal-operator obstructions

[`ContinuationOrdinal`](ContinuationOrdinal.lean) verifies substitution,
associativity, monotonicity, countability and exact agreement with ordinary
unweighted tree rank. `actualDialogueSubstitute` uses the existing native
oracle dialogue join. The scalar-rank counterexample and undecidability of
extensional equality at depth one use actual ordinal operations, primitive
recursive branch maps and the standard halting theorem (Article 4, Proposition 11.1).

[`DecoratedFiniteness`](DecoratedFiniteness.lean) verifies that a legal,
computably supplied successor/zero/limit annotation interface has a recursive
finite-value test, using well-founded predecessor traversal.
[`FiniteRankMajorant`](FiniteRankMajorant.lean) establishes the exact
rank-one / first-detection-plus-one returned-tree family and the no-finite-loss
majorant contradiction. The separate native numerical adapter compiles the
bounded count through the grade-zero Church numeral compiler. The full outer
reader realization is verified in the dynamic finite-reader modules below
(Article 4, Proposition 5.6).

[`OrbitRankObstruction`](OrbitRankObstruction.lean) verifies ordinary
ordinal addition and fair-orbit ranks for the existing well-founded tree
operators, exact omega-exponentiation of fair translation, and the halting
orbit's omega versus omega-squared comparison obstruction. The extensional
majorant theorem explicitly requires an effective expression family implementing
the two orbit outcomes, and cofinality. This is the mathematical obstruction,
not a claim to have formalized every pure decorated Orbit expression or the
additional collapsing operator G (Article 4, Proposition 5.5 and related tree
translation).

### Dynamic finite readers

`DynamicFiniteReaderCore` and `DynamicFiniteReaderRank` construct literal closed grade-zero readers from any binary primitive-recursive circuit. A first reply (r) evaluates the circuit on the fixed parameter and (r), then performs exactly the resulting number of further ignored asks. `readerOrdinalRank` computes their actual historical selected-source ordinal rank as the supremum of these finite child ranks plus one. No physical microstep rank equation is asserted.

## Physical arrow-only lower benchmark

`ArrowFloorOrdinal.physicalFloorLower` verifies the actual all-legal
arrow-only clock's full and prompt-only rank suprema are at least
ε₀. `historyFloorLower` is the corresponding lower bound for the
actual padded PR history orders. The proof interprets the actual
finite suspended Fan script family specified in Article 2:
`scriptRank` computes its ordinary query-tree tower ranks exactly,
and the intrinsic `GradedClocks.ArrowFloor.Scripts.scriptLower`
embeds those trees in the physical clock through the actual
pick/bind/feed operations, identity guards, two-call numeral loop,
and observed numerical gate. At positive build allowance the
forbidden seal/replay digits really block. The separate [arithmetic-model upper](../graded-clock-arithmetic/README.md)
proves the literal least-element assertion in every arithmetic model
with first-order induction and predicate parameters. It does not yet
extract an accepted object derivation.

The optional ArrowFloorUpperTransfer module proves physicalHistoryBound
and calibratedFromHistory: the full and prompt ranks are bounded by
the exact padded numerical history type, and the three suprema equal
ε₀ whenever each of those history types is bounded by ε₀. The latter
ordinal premise is explicit; no unconditional kernel upper is claimed.

## Exact all-legal arrow-only ε₀ calibration

[ArrowFloorExact.lean](ArrowFloorExact.lean) proves the ordinary ordinal
calibration independently of any PA/ACA₀ ordinal-analysis theorem:

* `Aperture.Graded.ArrowFloor.physicalFloorStrict d full`: the actual
  fixed-width full or prompt-only physical clock rank is strictly below ε₀.
* `Aperture.Graded.ArrowFloor.historyFloorStrict d`: the exact PR-padded
  all-N history order at that width has order type strictly below ε₀.
* `Aperture.Graded.ArrowFloor.arrowFloorExact`: all three suprema are exactly
  ε₀, using the previously proved typed Fan lower bounds.

The reusable [InfinitaryTyped](InfinitaryTyped) modules implement intrinsically
typed infinitary terms with products and countable ground nodes; exact
substitution, type-level finite-pass normalization and the ordinal rank bound
are verified directly. The method follows the finite infinitary
normalization approach of [Xiao and Sun, 2026](https://arxiv.org/abs/2609.20369);
no external ordinal bound theorem is imported. The
[ArrowFloorUpper](ArrowFloorUpper) modules compile the actual all-legal
physical clock into a closed term with finite type ceiling and initial
rank below ε₀. Explicit raw state-tree correspondence includes every
physical administrative step, all picks, bind and feed choices, blocked
branches, queries, numerical folds, and arrow guard transports.
[KBRankUpper.lean](KBRankUpper.lean) independently bounds the padded
Kleene–Brouwer order of any tree whose rank is below ε₀, using finite ordinal
sibling budgets and a separate initial numerical block for invalid codes.

The distinct original ACA₀ accepted formula proof is in
[graded-clock-aca-proof](../graded-clock-aca-proof), not an assumption of
this host ordinal result. No internally uniform all-width ACA₀ proof or
restricted first-order PA(B) proof-object compiler is asserted.


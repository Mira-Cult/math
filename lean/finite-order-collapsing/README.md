# Finite-order collapsing ordinal analysis

This library instantiates [CollapsingOrdinals](../collapsing-ordinals/README.md) for full finite-order arithmetic. It uses the original finite-order proof checker and typed source calculus, rather than redefining them. The [research note](../../notes/logic/collapsing-ordinal-notation/README.md) states the mathematical calibration, the single closed collapsing expression, and the source-descent semantics.

```sh
lake update --keep-toolchain
lake build +FiniteOrderCollapsing:olean +FiniteOrderCollapsing.Examples:olean +FiniteOrderCollapsing.PRA:olean
```

Lean 4.36.0, local package dependencies only. The examples take no external proof oracle. `GeneralProof.lazyBound?` compiles a checked closed singleton-conclusion Stock proof to the notation, and `lazyTrace` compiles the actual source reduction into successive finite ordinal terms of the same type.

| Module / declaration | Scope |
| --- | --- |
| [`Lazy.GeneralProof`](FiniteOrderCollapsing/Lazy/GeneralProof.lean) | `FlatBH.GeneralProof.lazyBound?`, `lazyTrace`, `literalDescent`: arbitrary accepted closed singleton-conclusion source proofs, executable static bound, legal strictly decreasing markers of their actual compiled source program. |
| [`Examples.GeneralProofExample`](FiniteOrderCollapsing/Examples/GeneralProofExample.lean) | Genuine third-order class comprehension; source Z₃ accepted, Z₂ rejected, actual grade 1, complete 20-state example with 19 decreases and final return. |
| [`Structural.StructuralMajorant`](FiniteOrderCollapsing/Structural/StructuralMajorant.lean), [`Structural.StructuralTrace`](FiniteOrderCollapsing/Structural/StructuralTrace.lean) | Finite symbolic cost-operator grammar, deterministic finite path certificates, support transport. |
| [`Lazy.LazyMajorant`](FiniteOrderCollapsing/Lazy/LazyMajorant.lean), [`Lazy.LazyAlignment`](FiniteOrderCollapsing/Lazy/LazyAlignment.lean), [`Lazy.LazyFlat`](FiniteOrderCollapsing/Lazy/LazyFlat.lean) | Weak-head receipt checking; exact trajectory lifting; lazy/eager finite trace domain agreement; exact support and legal marker representation. |
| [`FlatBH`](FiniteOrderCollapsing/FlatBH.lean), [`FlatSyntax`](FiniteOrderCollapsing/FlatSyntax.lean) | Concrete single-collapse syntax and compiler from typed source expressions. |
| [`FlatOriginalProofAdapter`](FiniteOrderCollapsing/FlatOriginalProofAdapter.lean) | Direct original Stock WO proof checker, exact grade retyping and closed notation bound. |
| [`Certified`](FiniteOrderCollapsing/Certified) | Finite canonical normalization/type certificates, checking without unbounded hereditary substitution. |
| [`Numeric`](FiniteOrderCollapsing/Numeric) | Actual PR programs and checked parity for weak-head receipts, arbitrary finite reply prefixes, shadow transitions, marker extraction, strict comparison and legality; finite local invariant certificates. [`LazyClosedSource`](FiniteOrderCollapsing/Numeric/LazyClosedSource.lean) proves exact canonical closed-source recognition and `monitorAllCodes`, validity and descent on all raw numerical inputs satisfying that guard. [`LazyNumericDescent`](FiniteOrderCollapsing/Numeric/LazyNumericDescent.lean) and [`LazyCostCheckNumeric`](FiniteOrderCollapsing/Numeric/LazyCostCheckNumeric.lean) contain the universal numerical descent and legality monitors. |
| [`PRA`](FiniteOrderCollapsing/PRA/README.md) | Actual object-PRA derivation of strict numerical marker descent for every raw source, reply prefix, and next reply; no closed-source guard or well-foundedness premise. Literal marker legality is separate. |

The earlier staged construction is retained as a supporting representation, not the surface ordinal language. The direct proof compiler, finite trace checking and source descent are machine checked. The order interpretation and exact theoretical ordinal cuts are established by the mathematical proof; the finite-cut proof schema is not a literal object-Zₖ proof generator. The numerical APIs distinguish PR program parity from literal object-PRA proof derivations. The scope is the actual compiled source reduction, not arbitrary edits to an uncompiled sequent proof.

## Literal weak-base descent

[The object-PRA endpoint](FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean) is `FiniteTrace.LazyNumeric.literalDescentDerives : Aperture.PRA.Object.Derives plain [] descentMatrix`. Its exact quantifier-free formula, with three free number variables, is

```lean
.eq (Tm.three descentMonitorPR (.var 0) (.var 1) (.var 2)) (.succ .zero)
```

The monitor returns 1 when either the current or next configuration is stopped; otherwise it applies the **actual** strict marker comparator to the successor and predecessor. Every raw natural-number source code and finite reply-prefix code is covered, including malformed inputs. The canonical closed-source guarded variant is also derived in PRA. The proof establishes all transition cases in arbitrary PRA models by a finite geometry and witness-shape invariant, and then uses quantifier-free induction on the prefix-processing loop. It needs neither an interpretation of the notation as ordinals nor semantic well-foundedness.

Ordinal legality for accepted closed-source runs is already checked over natural-number codes; a separate literal object-PRA derivation of that legality monitor is not asserted here. See the [PRA proof guide](FiniteOrderCollapsing/PRA/README.md).

## Worked examples

The [worked examples](FiniteOrderCollapsing/Examples/Worked/README.md) include a concrete 285-rule third-order least-closed-class derivation and nested higher-kind query execution with literal ordinal comparisons. Run the optional `sh verify.sh --worked` to build and check the additional demonstrations.

## Verification

Run `sh verify.sh` for the scoped build and warning-as-error replay. See the [core release receipt](https://github.com/Mira-Cult/math/blob/1cfcaa5cafd8558cbce3f6236450ac105ee6c639/lean/finite-order-collapsing/replay/receipt.json) for the original exact source hashes and logs. The current cold public-source build passed 449 jobs, the final numerical verifier and domain refinements passed the 455-job build, 44 source modules passed strict checks, and all three aggregate roots passed strict checks. All 236 strict axiom reports are standard-only. See the [weak-base descent release receipt](replay/pra-descent-receipt.json) for the subsequent relocated PRA modules and their strict scoped replay.

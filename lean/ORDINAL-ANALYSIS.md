# Reusable Lean proof theory and ordinal analysis

The [individually named capability contracts and theory matrix](ordinal-analysis-adapters/GRANULAR_MATRIX.md) give the precise API and scoped evidence. The accompanying [research edition](../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/README.md) explains the mathematical distinctions.

These packages provide small reusable interfaces, calculi, proof-building tools, and concrete ordinal-analysis witnesses. They are independent of the research papers' larger source-proof printer and historical proof archives. The generic ordinal-analysis library imports no concrete calculus or ordinal system.

## Getting started: bring your own order

The neutral core has no declared third-party Lake dependencies and imports no concrete calculus. You can develop a notation or a new analysis in a separate project. The following minimal client uses Lean 4.36.0, the core's checked-in toolchain.

In an empty project, put `leanprover/lean4:v4.36.0` in `lean-toolchain` and create `lakefile.toml`:

```toml
name = "ordinal_analysis_client"
[[require]]
name = "ordinal_analysis"
git = "https://github.com/Mira-Cult/math.git"
rev = "2130e93c65f54201fda240bea97c6a7c7f12b0ad"
subDir = "lean/ordinal-analysis"
```

Create `Example.lean`:

```lean
import OrdinalAnalysis.Capability.Notation
open OrdinalAnalysis

def myOrder : Order Nat where
  legal n := n % 2 = 0
  before := Nat.lt

theorem myWF : Capability.Notation.WellFoundedSpec myOrder :=
  WellFoundedSpec.ofAmbient Nat.lt_wfRel.wf

theorem myCompare : Capability.Notation.ComparisonCheckExact myOrder
    (fun a b => decide (a < b)) := by
  intro a b _ _
  simp [myOrder]

example : ¬ Capability.Notation.ComparisonCheckExact myOrder
    (fun a b => decide (a ≤ b)) := by
  intro h
  simpa [myOrder] using h 0 0 (by rfl) (by rfl)
```

Run:

```sh
lake update --keep-toolchain
lake --wfail build +OrdinalAnalysis.Capability.Notation:olean
lake --wfail env lean --trust=0 -DwarningAsError=true Example.lean
```

The legal terms here are even natural numbers. The first theorem proves host well-foundedness, the second verifies exact strict comparison on legal inputs, and the final theorem rules out the proposed non-strict comparison. This is a deliberately small example of authoring two independent capability witnesses rather than claiming a complete ordinal analysis. The example was checked in a fresh client with a local copy of the exact pinned public core sources, a one-package Lake manifest and no Mathlib or theory adapters. It does not establish a primitive-recursive comparator certificate, a proof inside PRA, or a theory calibration.

For local development, clone the repository and replace the git dependency fields with `path = "/path/to/math/lean/ordinal-analysis"`. You can then import `OrdinalAnalysis` for the complete neutral API. Concrete systems live in their own adapter packages; select those only as needed. Do not copy individual library files or mix relocated declarations with the historical flat proof archive in one Lean environment.

Use the toolchain specified by the selected package's `lean-toolchain`. The neutral core is checked with 4.36.0 in the example above; older developments may require a different toolchain. Keep separate build directories for different compiler versions rather than sharing `.olean` files.

## Package entry points

| Package | Import or build target | Purpose |
|---|---|---|
| [logic-common](logic-common/lakefile.toml) | `LogicCommon` | Shared Hilbert propositional derivations |
| [tmlib](tmlib/lakefile.toml) | `TMLib` | Existing machine semantics |
| [pa-logic](pa-logic/lakefile.toml) | `PALogic` | PA syntax, rules, soundness |
| [l2-logic](l2-logic/lakefile.toml) | `L2Logic` | Two-sorted arithmetic with specified comprehension/induction |
| [buchholz-ordinals](buchholz-ordinals/lakefile.toml) | `BuchholzOrdinals` | Hydra, licensed proof embedding/witness bounds |
| [pa-analysis](pa-analysis/lakefile.toml) | `PAAnalysis` | Conventional PA cut elimination and witness bounds |
| [ordinal-analysis](ordinal-analysis/lakefile.toml) | `OrdinalAnalysis` | Independent typed capabilities and registry |
| [arithmetic-coding](arithmetic-coding/lakefile.toml) | `ArithmeticCoding` | Primitive recursion, pairing and word coding |
| [pra-logic](pra-logic/lakefile.toml) | `PRALogic` | Actual free-variable object PRA, model semantics; optional automation (`PRALogic.Automation`) |
| [lean-to-calculus](lean-to-calculus/README.md) | `LeanToCalculus` | Theory-neutral proof compilation engine and representation dictionaries |
| [lean-to-pra](lean-to-pra/README.md) | `LeanToPRA` | Checked model quotation and supported ordinary Lean Nat proof compilation, including compact executable PRA certificates |
| [lean-to-stock](lean-to-stock/README.md) | `LeanToStock` | Verified fallback transport from PRA into the original Stock calculus (derivability) |
| [arithmetic-calculus](arithmetic-calculus/lakefile.toml) | `ArithmeticCalculus` | Typed finite-order source calculus, executable admission |
| [proof-plans](proof-plans/lakefile.toml) | `ProofPlans` | Typed proof skeletons that compute exact open obligations |
| [arithmetic-proof-plans](arithmetic-proof-plans/lakefile.toml) | `ArithmeticProofPlans` | Source rules and proof-plan templates |
| [arithmetic-semantics](arithmetic-semantics/lakefile.toml) | `ArithmeticSemantics` | Independent arithmetic diagram/Henkin semantics |
| [guarded-sequent](guarded-sequent/lakefile.toml) | `GuardedSequent` | Enriched signed sequent calculus and checked normalization |
| [resource-accounting](resource-accounting/lakefile.toml) | `ResourceAccounting` | Funded queue and wallet laws |
| [graded-clocks](graded-clocks/lakefile.toml) | `GradedClocks` | Graded clock machine, numerical semantics, safety, ranks, reader; optional [`GradedClocks.MarkerAddress`](graded-clocks/GradedClocks/MarkerAddress.lean) for intrinsic PR receipt paths |
| [paid-scripts](paid-scripts/lakefile.toml) | `PaidScripts` | Exact local, wallet-backed graph histories |
| [guarded-sequent-editor](guarded-sequent-editor/lakefile.toml) | `GuardedSequentEditor` | Checked edits of caller-selected source proof occurrences |
| [source-automation](source-automation/lakefile.toml) | `SourceAutomation` | Composed source proof plans and checked edit routes |
| [finite-order-analysis](finite-order-analysis/lakefile.toml) | `FiniteOrderAnalysis` | Checked finite-order arithmetic and source/clock support |
| [source-proof-transport](source-proof-transport/lakefile.toml) | `SourceProofTransport` | Reusable checked source proof transport and arithmetic rule certificates |
| [primitive-descent](primitive-descent/lakefile.toml) | `PrimitiveDescent` | Numerical transition and primitive-recursive descent obligations |
| [original-seed-recoder](original-seed-recoder/lakefile.toml) | `OriginalSeedRecoder` | Exact original contradiction-seed recoding into numerical trajectories |
| [finite-order-proof-ingress](finite-order-proof-ingress/lakefile.toml) | `FiniteOrderProofIngress` | Accepted Stock source proof ingress and derivation construction |
| [well-founded-ranks](well-founded-ranks/README.md) | `WellFoundedRanks` | Generic well-founded rank trees; independent of concrete theories |
| [typed-query-calculus](typed-query-calculus/README.md) | `TypedQueryCalculus` | Finite-kind query language and executable step/macro receipt checks |
| [collapsing-ordinals](collapsing-ordinals/README.md) | `CollapsingOrdinals` | Generic single-collapse finite syntax, initial cuts and boundary theorem |
| [finite-order-collapsing](finite-order-collapsing/README.md) | `FiniteOrderCollapsing` | Arithmetic proof-to-ψ compiler, online source descent, PR numerical programs |
| [laver-algebras](laver-algebras/README.md) | `LaverAlgebras` | Intrinsic generalized LD algebra, multiplication and rank theory |
| [laver-arithmetic-bridge](laver-arithmetic-bridge/README.md) | `LaverArithmeticBridge` (opt-in) | Arithmetic compiler, independent finite-sort upper, original-source PRA descent |
| [veblen-ordinals](veblen-ordinals/README.md) | `VeblenOrdinals` | Intrinsic finite Veblen normal forms, exact Γ₀ interpretation and symbolic operations |
| [ordinal-analysis-examples](ordinal-analysis-examples/README.md) | `OrdinalAnalysisExamples` | Exact comparison, selection, reading, and structural obstruction examples |
| [ordinal-analysis-adapters](ordinal-analysis-adapters/README.md) | separate independent local packages | Concrete witnesses of selected neutral capabilities |

Build an ordinary root with `lake build`. The released canonical package sources come from previously checked library migrations, including the strict canonical-source replay. A source-only release does not constitute a new cold build of every package in a single installation. See the exact theorem statements to determine hypotheses and scope. The original arithmetic proof archives and historical public clients remain separate. The opt-in arithmetic bridge has a complete current-source closure; its [reader guide and replay](laver-arithmetic-bridge/README.md) identify the scope of the checked endpoints. Historical finite-order rank calibration results remain distinct. The source-calculus and clock-order modules do not by themselves implement unrestricted original-source proof printing, a new object-PRA proof compiler, or general same-budget Gentzen normalization.

Original Lean source is MIT-licensed; retain the copyright and permission notice, and any separate third-party terms. See [the repository license scope](../LICENSE.md).

The single-collapse arithmetic adapter includes [literal object-PRA proofs of strict numerical marker descent and closed-source marker legality](finite-order-collapsing/FiniteOrderCollapsing/PRA/README.md). Strict descent has no raw-source guard; legality uses the original closed-source checker.

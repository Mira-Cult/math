# Reusable Lean proof theory and ordinal analysis

The [218 individually named capability contracts and theory matrix](ordinal-analysis-adapters/GRANULAR_MATRIX.md) give the precise API and scoped evidence. The accompanying [research edition](../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/README.md) explains the mathematical distinctions.

These packages provide small reusable interfaces, calculi, proof-building tools, and concrete ordinal-analysis witnesses. They are independent of the research papers' larger source-proof printer and historical proof archives. The generic ordinal-analysis library imports no concrete calculus or ordinal system.

## Getting started

Clone this repository, install Elan, and build from the selected package directory with its `lean-toolchain`. For a new local Lake project, add a dependency such as:

```toml
[[require]]
name = "ordinal_analysis"
path = "/path/to/math/lean/ordinal-analysis"
```

Then import `OrdinalAnalysis` in Lean. For a concrete system, depend on its own package. Do not copy library files into a project or mix their relocated declarations with the same historical flat proof archive in one Lean environment.

The PA, L2, Buchholz, PA analysis, LogicCommon and neutral OrdinalAnalysis packages target Lean 4.33.1. The other packages here target 4.36.0. Neutral sources such as LogicCommon and OrdinalAnalysis are compiled with the requesting toolchain. Build in separate working trees for the two compiler versions; do not share compiled .olean files between versions.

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

# Shared Lean libraries

Original Lean code is [MIT-licensed](../LICENSES/MIT.txt). Third-party
notices and dependencies keep their own terms; see [the scope](../LICENSE.md).

The [Buchholz Hydra beeper](../turing-machines/buchholz-hydra-beeper/README.md)
is the first consumer of this shared library layout. The machine sources and its
proof entry point live in its own package, not in these libraries.

| Package | Modules and role |
| --- | --- |
| [`tmlib`](tmlib/lakefile.toml) | Binary Turing machine semantics, parsing, marked events, and trace refinement. |
| [`pa-logic`](pa-logic/lakefile.toml) | Syntax and derivability for first-order arithmetic, including formulas for literal marked machine traces. |
| [`l2-logic`](l2-logic/lakefile.toml) | Classical second-order arithmetic, the specified comprehension and bar induction schemata, and standard-model soundness. |
| [`buchholz-ordinals`](buchholz-ordinals/lakefile.toml) | Hydra accessibility, proof embeddings, witness bounding, and the generic beeping independence theorem. |

All four use Lean 4.33.1 and have only local package dependencies. From the
repository root, `sh turing-machines/buchholz-hydra-beeper/lean/build.sh`
builds the full dependency closure, checks the literal machines, and audits
the endpoint theorems' axioms. To reuse a library, use its directory as a
local Lake dependency; do not copy its modules into a problem package.

## Problem-specific Lean 4.35.0 projects

Each project pins Mathlib locally. Run its build and audit commands from its own directory.

- [Krzyż’s coefficient conjecture](../notes/analysis/krzyz/lean/README.md)
- [ℤ-Ramsey ultrafilters](../notes/set-theory/z-ramsey-ultrafilters/lean/README.md)
- [Tall analytic ideals](../notes/set-theory/tall-analytic-ideals/lean/README.md)
- [Dynamic regular languages](../notes/logic/dynamic-regular-languages/lean/README.md)

## Reusable proof theory libraries

[Package guide and import instructions](ORDINAL-ANALYSIS.md) · [Capability matrix and adapter entry points](ordinal-analysis-adapters/README.md).

- [Collapsing ordinals](collapsing-ordinals/README.md) and [finite-order collapsing analysis](finite-order-collapsing/README.md): intrinsic finite ψ syntax, exact ordinal calibration and an executable proof-to-notation compiler with [literal object-PRA numerical strict descent and closed-source legality](finite-order-collapsing/FiniteOrderCollapsing/PRA/README.md).
- [Laver algebras](laver-algebras/README.md): intrinsic generalized LD algebra and rank theory.
- [Laver arithmetic bridge](laver-arithmetic-bridge/README.md): arithmetic compiler, calibration, numerical descent.
- [Well-founded ranks](well-founded-ranks/README.md) and [typed query calculus](typed-query-calculus/README.md): independent shared tools.

## Finite-order proof budgets and ordinal calibration

- [Native clock calibration](../notes/logic/arithmetic-clock-calibration/core/README.md) (Lean 4.36.0): fixed levels from Z₂, their strict separations, and the Zω limit comparison, without a Mathlib or BMS import.
- [Optional ε₀ and Goodstein compatibility](../notes/logic/arithmetic-clock-calibration/pa-e0-compat/README.md): imports the public ordinal code and the restricted clock only when explicitly requested.
- [Optional published BMS compatibility](../notes/logic/arithmetic-clock-calibration/published-bm4-book/README.md): proves the same closed Z₂ source and runtime interface from Goucher’s pinned theorem, independently of the native core build.
- [Optional first-order proof budget](../notes/logic/arithmetic-clock-calibration/pa-proof-budget/README.md): computes a guard from a finite PA(P) induction certificate, with checked clock labels under explicit arithmetic edge coverage.

## Laver tables

- [LaverTools finite LD library](laver-tools/README.md) (Lean 4.36.0): computable canonical finite Laver tables, existence and uniqueness, homomorphic projections, least periods and adjacent period growth. No Mathlib dependency.

- [LaverEmbeddingPeriods](laver-embedding-periods/README.md) (Lean 4.36.0): explicit full/relative-rank embedding and normal fine measure hypotheses imply canonical finite generator-period bounds. Depends on LaverTools, not Mathlib.

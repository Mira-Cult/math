# Direct physical Veblen witnesses

This package verifies two independent closed Church terms with literal
physical grade-zero strategies of selected query rank Γ₀ and Γ₀+1.
It reuses the original reader's abstract Veblen tree calculation and
the actual board's mode-aware logical relation, but no theorem about
the original reader-to-CPS compiler enters these results.

- `DirectPureSemantics`: exact numeral, inverse Cantor, indexed iteration
  and Veblen fold semantics under head expansion.
- `DirectPureObservation`: exact pure query observation of the two terms.
- `DirectIR`, `DirectTyping`, `DirectCertificates`: marked typed programs,
  exact pure erasure, mode equality and checked physical choice trees.
- `DirectPhysicalRank`: exact selected strategy rank and lower bounds
  in both all-choice board ranks.

Build with `lake build`.

## Original reader preservation

`CPS.PhysicalRank` separately verifies the actual original annotated CBV
Γ₀ and Γ₀+1 reader terms, through the published Church and optimized
CPS compiler. The proof compares finite reply-stream indices in every
execution, identifies the complete observed tree, and transports it
through the checked mode plan to the actual physical board. The selected
query trees have exact ranks Γ₀ and Γ₀+1. This is not a claim of equality
for all-legal board ranks or for the private-step rank. The generic CPS
semantics reside in `GradedClocks.Realization.CPS`; the source
elaboration here handles the actual `recurringOp` dispatcher, not
an arbitrary supplied primitive-recursive dispatcher.

## General physical source acceptance

The `CPS.TypedPhysicalCompilation` theorem covers every closed
`LevelTyped m [] t .nat` reader and every literal arity-three
primitive-recursive dispatcher. Its certificate contains the actual
annotated source with unchanged erasure, exact named Church/CPS target
erasure, actual factor program, and a genuine checked physical
`TypedFactor`. The width is `certificate.width`, and `rootCompiles`
proves the plan launches at that width. This includes the existing
positive and cut reader constructors at each grade. The scope proof
closes unused free type indices at Nat without changing the erased
term or level. Factor completeness is structural, including the
actual Seal adapter through ordinary and stored universals.

The generic mode correspondence is now proved, not assumed.
The no-shadow theorem for actual generated Church/CPS syntax and
its physical/ordinary pool alignment identify each lookup index,
including dead stored-fold slots. The grade-zero structural Seal
adapter has exactly the same mode tree as the ordinary typed
factor adapter. The original typed inference succeeds and its
pure term is the actual erased CPS code.

`CPS.TypedPhysicalRank` proves that for any actual compiler
certificate and any observed pure target tree, one admitted
physical strategy has exactly that tree. Both actual all-choice
physical ranks dominate the selected query rank. In particular
`positiveReaderPhysicalRank` and `cutReaderPhysicalRank` identify
the selected physical query trees with the original compiled
source trees and provide the two actual-board lower bounds.
The width is the maximum of the finite certificate width and
the ordinary typed realization allowance. No equality of the
full private-step rank is asserted.

## Conventional rank spectra of the physical reader family

`CPS.ConventionalRank` and the intrinsic source-rank
`ParameterFreeReadersRank.ChronologicalTreeRank` identify the original
positive/cut reader query trees with the conventional comparison tree,
including the failed-reply leaf. Each positive finite level therefore
has selected actual physical query ranks cofinal in that level's
classical cut ordinal, with exact spectrum supremum
`finiteLevelOrdinal m` for this reader family; the union has supremum
`countableBuchholzOrdinal`. Both all-choice physical board ranks
dominate these ranks. This is a genuine lower bound for the full
board, not an assertion of fixed-level upper calibration of all
legal plays.

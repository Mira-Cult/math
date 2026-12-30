# Strict descent in object primitive recursive arithmetic

The collapsing ordinal assignment is implemented numerically by the existing finite address, marker and comparison programs. This package establishes that the exact descent monitor returns 1 in primitive recursive arithmetic (PRA) itself. It does not require a well-foundedness axiom.

## The endpoint

`import FiniteOrderCollapsing.PRA`

[LazyPRAGeometryProtocol.lean](LazyPRAGeometryProtocol.lean) contains:

```lean
def descentMatrix : Fm :=
  .eq (Tm.three descentMonitorPR (.var 0) (.var 1) (.var 2)) (.succ .zero)

theorem literalDescentDerives : Derives plain [] descentMatrix
theorem literalClosedDescentDerives : Derives plain [] closedDescentMatrix
```

These are the exact free-variable object-language derivations (not merely propositions about standard natural numbers). There are no extra axioms in the object theory and no assumptions in its context. The derivability proposition is proved through the formalized object-PRA completeness theorem; no separately materialized Hilbert proof tree or proof-byte export is claimed. The unguarded theorem even covers malformed raw source codes. The guarded theorem follows for the canonical closed-source checker.

The three arguments are the raw source code, encoded reply prefix, and next reply. Starting at the actual initial state, the primitive-recursive prefix interpreter consumes replies. The monitor accepts a stopped state or a stopping transition. On a successful transition it applies the actual strict comparator to the new and old literal marker tags. It does not test some alternative easier order or assume that a marker is already legal.

## How the proof works

1. [Model coding](LazyPRAModelCoding.lean), [comparison](LazyPRAModelCompare.lean) and [words](LazyPRAModelWords.lean) establish the exact interpretation and comparator equations in arbitrary PRA models.
2. The [geometry invariant](LazyPRAGeometryInvariant.lean) tracks the finite continuation boundary and strict relative address ordering; the [shape checker](LazyPRAGeometryShape.lean) prevents a bogus witness tag from invoking a fallback marker. Shape is preserved by the actual [environment, finish and open operations](LazyPRAGeometryShapeOps.lean), then by the [continuations](LazyPRAGeometryShapeK.lean). No semantic receipt-validity assumption is needed for strict descent.
3. The model-generic equations for the actual [step](LazyPRAGeometryStep.lean) and [marker](LazyPRAGeometryMarker.lean) programs identify every case. [LazyPRAGeometryDescent.lean](LazyPRAGeometryDescent.lean) proves `geoShapeStep` on exactly those operations: the successor either is stopped or preserves the two invariants and is strictly smaller.
4. [The protocol theorem](LazyPRAGeometryProtocol.lean) proves the initial invariant and induction through an arbitrary reply prefix using legal quantifier-free model induction; the literal object derivations follow by checked completeness.

Generic packed arithmetic, rows, course-of-values recursion and bounded Boolean induction are factored into optional modules of [PRALogic.ModelAutomation](../../../pra-logic/PRALogic/ModelAutomation), in the isolated `Aperture.PRA.Packed` namespace for compatibility with the older recoder. They use no ordinal-analysis or source-calculus imports.

The [host-level legality and descent theorem](../Numeric/LazyClosedSource.lean) connects the numerical programs to actual legal collapsing terms for closed source inputs. The present **literal PRA theorem proves strict comparison, not the additional marker-legality monitor**. The object-language legality derivation is a separate formalization target. The theorem concerns actual compiled source steps, not arbitrary edits of uncompiled sequent derivations.

## Reproduce

From the package root:

```sh
lake update --keep-toolchain
lake build +FiniteOrderCollapsing.PRA:olean
lake env lean -DwarningAsError=true FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean
```

See the [descent replay receipt](../../replay/pra-descent-receipt.json).

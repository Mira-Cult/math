# Laver ordinal-analysis adapter (Lean 4.36)

`import LaverOrdinalAnalysisAdapter`.

This small adapter references checked mathematical theorems from [laver-algebras](../../laver-algebras/README.md) and [laver-arithmetic-bridge](../../laver-arithmetic-bridge/README.md), and instantiates the theory-neutral [ordinal-analysis](../../ordinal-analysis/OrdinalAnalysis.lean) interface.

- `intrinsicOrder`, `intrinsicWF`: well-foundedness of the actual rank quotient of a good carrier with the local staircase property.
- `typedUpper`, `rawUpper`: registry entries carrying the exact neutral `ProofExistence` instances `typedProofExistence` and `rawProofExistence` for admitted inputs and accepted Stock proofs.
- `originalDescent`: registry entry retaining the literal original-source object-PRA descent theorem.

These entries do not invent a stronger generic capability than the underlying theorem. In particular proof existence is not an executable proof-data compiler. No source theorem, product law or proof compiler is implemented here.

See the [capability matrix](../README.md) for the mathematical versus checked-implementation distinction.

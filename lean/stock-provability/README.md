# Stock provability

Literal internal proof-code operations for the finite-order source calculus,
independent of any clock or Laver algebra. These are proofs about the existing
numerical checker in arbitrary Henkin arithmetic models, not a replacement
checker or an assumption that every model is standard.

- `Representation`, `HenkinPRA`, `Logic`: source-calculus arithmetic representation
  and elementary proof logic.
- `Checker`, `ModelTransfer`, `ModusPonens`: exact provability predicate,
  necessitation for fixed accepted closed proofs, and internal modus ponens.
- `NumeralCode`, `LiteralEvaluation`, `DiagonalSyntax`, `DiagonalSemantics`,
  `Diagonal`: literal numeric diagonal construction and its actual checker
  truth equivalence, including arbitrary internal proof codes.
- `Numerals`, `CanonicalNumeralSub`, `CanonicalInstantiation`,
  `RawProofTools`, `RawUniversal`, `InternalInstantiation`: canonical model
  numeral substitution and data-valued raw proof constructors, including
  internal numeral instantiation of an already checked universal proof.

The general second-incompleteness argument in the logic layer is explicitly
conditional on its derivability hypotheses. The positive introspection
condition (D3) for the literal checker is **not** established by this package.
No controlled termination strictness theorem is asserted here.

## Integration

The original `laver-arithmetic-bridge/HenkinPRABridge.lean` is moved unchanged
to `StockProvability.HenkinPRA`; replace that old file by a forwarding import,
and add the `stock_provability` dependency to that package. Do not import
duplicate definitions. All other modules in this package are new. The
`original_seed_recoder` dependency supplies only its existing arithmetic
syntax/checker and transport lemmas in this build; this library imports no
physical clock or Laver definitions.

## Verification

Lean 4.36.0, `-j1 -DwarningAsError=true`, all 17 modules and umbrella replayed
against actual public dependency objects at
`758959da46ae9e6a96e8f4905ddf12b66160e561`, without importing any earlier
Article2 verification modules. The retained `CHECKS.txt` is the two-part
successful replay log after correcting an initial namespace qualification.
All axiom reports contain only Lean's standard logical axioms.
Use `lake build` after installing the local packages in their declared
locations.

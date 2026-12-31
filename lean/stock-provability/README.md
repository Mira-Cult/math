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

- `FormulaTemplate`, `TemplateProof`: exact arbitrary-model numerical substitution,
  source universal closure and certified raw logical inference.
- `GraphTemplate`, `GraphRules`: literal least-relation graph encoding
  (including set quantifiers), with fixed PR constructor proof schemas
  and checked specialized proof data for arbitrary internal numeral codes.
- `TemplateDefinability`: formula witnesses for the existence of a
  canonical checked graph proof, enabling source-level arithmetic induction.
- `PRGraphProof`: full internal PR graph proof existence by syntax
  induction and definable model induction, generic exact boxed-graph
  constructor, and `StockProvability.DerivabilityD3.positiveLaw` for the
  original numerical checker. This discharges positive introspection
  in the actual represented source formula, not a replacement predicate.

The source's concrete D1, D2, D3 and diagonal are now all proved;
`ModelTransfer.second` combines them with ordinary source consistency.
Existence of checked internal proof codes is not an executable proof
compiler or a claim that the whole graph syntax is first-order.
Clock-specific strictness lives in GradedClockReflection, not this library.
- `NumericalPi2`: generic literal Stock representation of PR-expanded
  numerical Π₂ matrices, exact in arbitrary source Henkin models and
  standard semantics; `StandardConsistency.consistent` discharges ordinary
  external source consistency by the verified full-set semantics.
  This does not claim a separate pure +/× bounded computation-transcript
  compiler.

## Integration

The original `laver-arithmetic-bridge/HenkinPRABridge.lean` is moved unchanged
to `StockProvability.HenkinPRA`; replace that old file by a forwarding import,
and add the `stock_provability` dependency to that package. Do not import
duplicate definitions. All other modules in this package are new. The
`original_seed_recoder` dependency supplies only its existing arithmetic
syntax/checker and transport lemmas in this build; this library imports no
physical clock or Laver definitions.

## Verification

Lean 4.36.0, `-j1 -DwarningAsError=true`, all 24 modules and umbrella replayed
against actual public dependency objects at
`758959da46ae9e6a96e8f4905ddf12b66160e561`, without importing any earlier
Article2 verification modules. The retained `CHECKS.txt` covers the original 17 modules; `D3-CHECKS.txt` records the independently replayed six-module extension.
All axiom reports contain only Lean's standard logical axioms.
Use `lake build` after installing the local packages in their declared
locations.

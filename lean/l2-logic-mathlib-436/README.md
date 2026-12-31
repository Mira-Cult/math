# Primitive-recursive second-order arithmetic certificate checking

Optional Mathlib 4.36 package for the existing `L2Logic.ACA0` source
calculus. The numerical validator accepts exactly the original canonical
certificate encoding. It has the same axiom formulas, rule guards,
proof height, and conclusion; malformed raw codes are rejected. The
validator handles a fixed extra axiom formula as well as the arithmetic
comprehension and induction schemas. It does not introduce a new calculus.

* `ProofNumeric.checkRaw_prim` and `checkRaw_exact` prove the actual
  numerical proof verifier primitive recursive and identical on all raw
  proof codes to `Certificate.checkNat`.
* `AxNumeric.axRaw_code` and `axRaw_inv` verify the finite schema table
  in both directions.
* `SyntaxChecks` supplies exact PR variable, substitution, and capture
  checks and `FormulaPrinterPR.compileFamily` certifies the actual
  arithmetic formula generator for every literal PR description.
* `OrdinalAnalysisAdaptersGoodsteinMathlib436.ClosedSourceDiagonal`
  closes the certified diagonal's earlier numerical realization premise.
  This is external coded-omega-model soundness for actual derivations,
  not an object-theory derivation of its model-existence or reflection.

The existing lightweight `l2-logic` package remains independent of Mathlib.

## Arithmetized coded-model assertion

`ModelSentence` constructs the literal closed L2 formula
`omegaSentence` and proves its exact standard-number interpretation
as a coded omega-model with a compositional truth relation and
arithmetical comprehension. `ModelOpening` opens that sentence by
actual ACA₀ object derivations and projects the numerical clauses.
Reusable Hilbert contextual quantifier elimination, arithmetic
relations, and strong induction live in the intrinsic L2 and
logic-common packages. This is not a proof of all internal
arithmetical soundness or a derivation of the diagonal's totality.

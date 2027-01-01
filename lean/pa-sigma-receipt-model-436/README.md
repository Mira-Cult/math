# Original PA Σ₁ receipt introduction (Lean 4.36)

An optional source-level formal proof library for the original PA Hilbert calculus, exact canonical numerical syntax, and actual `PAAnalysis.SigmaReceipt.verifyPR`. Six modules group the related proofs; no additional theory axiom or separate formula language is introduced.

- `TermFormulaModel`: exact original term-evaluation PR constructor equations in arbitrary PRA models, general PA syntax semantics and capture-safe substitution.
- `ReceiptModelIntro`: actual receipt guard constructors for atoms, conjunction/disjunction, existential and bounded universal quantification; exact arbitrary model environment update and row code equations.
- `BoundedCollection`: arithmetic induction over a fixed literal Relation formula builds the internal row roster even for nonstandard bounds.
- `ReceiptCompleteness`: `fixedReceiptIntro` gives an actual accepted truth receipt for any fixed true original Σ₁ body in any model with full arithmetic induction. No assumption that the model is standard.
- `PASoundness`: `paSoundM` verifies all original PA Hilbert proof constructors in those models, including induction.
- `SourceDerivation`: `actualReceiptDerives` sends an original PA theorem `∀n ∃w b(n,w)` to an actual PA derivation of the explicit receipt-acceptance sentence `∀n ∃z verifyPR(encodeFormula(b),packedTwo(n,F(z)),G(z))=1`. `actualReceiptDerivesOfSigma` covers all original `Sigma1Form`; `actualReceiptCertificateExists` starts with an actually admitted original raw PA proof code and produces existence of a raw accepted target certificate.

The PA-only Henkin completeness transfer excludes comprehension; the source conclusion is literal `PALogic.Spec.PA.Derives`, not just standard numerical truth. The certificate-existence endpoint is not yet a uniform primitive-recursive proof-code selector or verified object-PRA source transformation.

All six leaf modules and the umbrella qualified directly at Lean 4.36.0 with `--trust=0 -DwarningAsError=true -DElab.async=false`, all exit 0. Every printed endpoint uses only the standard axioms, and some proofs use fewer. Exact lock validated by `lake --wfail env lean --version`; all dependencies are relative local source packages from public math.

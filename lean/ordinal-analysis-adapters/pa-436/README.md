# Classical CNF notation profiles

[EpsilonZero.lean](OrdinalAnalysisAdaptersPA436/EpsilonZero.lean)
instantiates `WellOrderedNotation` and `EffectiveWellOrderedNotation`
for the actual [PA cut-elimination CNF syntax](../../pa-analysis/PAAnalysis/Ordinal.lean).
The adapter uses the shared arithmetic code decoder, exact raw PR
legality/comparison and a canonical numerical encoding. PA and ACA₀
select separate profiles of the same notation.

[Cutoffs.lean](OrdinalAnalysisAdaptersPA436/Cutoffs.lean) supplies
an exact uniform family of initial cuts, including the finite-exponent
ω^ω normal forms used as the conventional RCA₀/WKL₀ benchmark and
the finite ω-tower family for induction fragments.

[ProofTheory.lean](OrdinalAnalysisAdaptersPA436/ProofTheory.lean) also instantiates the existing PA cut-free proof existence theorem and the actual Pi-2 fast-growing witness bound as neutral contracts. These are actual notation, realization and proof-theoretic instances. The conventional
theory-ordinal identifications and proof reductions are separate
calibration/justification contracts. Build with Lean 4.36.0:
`lake build` (94 jobs passed).

The same module also exposes `normedCutElimination`: an actual cut-free
derivation with resulting height obtained by iterated omega exponentiation,
exact original sequent and parameter, and cut rank zero. It does not
constitute a primitive-recursive proof-code printer.


## Literal Hilbert PA proof certificates

The existing [Hilbert calculus](../../pa-logic/PALogic/Hilbert.lean) now
has an independent [finite certificate syntax and Boolean checker](../../pa-logic/PALogic/ProofCertificate.lean).
The checker tests all 19 literal rule forms, both children of MP,
generalization and the substitution side conditions. Its acceptance
relation is sound and complete for the original `Derives` predicate.

[Certificates.lean](OrdinalAnalysisAdaptersPA436/Certificates.lean)
instantiates the proof-checker, materialization, host reification and
semantic soundness capabilities. Standard arithmetic truth is evaluated
under all assignments; no completeness for standard truth, raw
numerical PR checker, or executable conversion from an erased
`Derives` proof is claimed. Proof reification from that proposition
uses classical choice. The PA adapter package build passed 123 jobs;
the original certificate module and adapter separately passed strict
kernel checks.

[Codecs.lean](OrdinalAnalysisAdaptersPA436/Codecs.lean) instantiates
literal numerical proof, formula and judgment codecs using the intrinsic
[PA syntax codec](../../pa-logic/PALogic/NumericSyntax.lean) and
[certificate codec](../../pa-logic/PALogic/CertificateCode.lean).
Bounded canonical decoding rejects malformed or noncanonical codes;
`rawCheckExact` equates the executable numerical checker with actual
certificate admission. This is not a primitive-recursive realization
theorem.

## Literal primitive-recursive proof and Σ₁ receipt checks

[NumericCheck.lean](OrdinalAnalysisAdaptersPA436/NumericCheck.lean) proves
that the actual primitive-recursive PA certificate checker agrees with the
existing raw checker for every natural-number input, including malformed
encodings. Its syntax, substitution, all nineteen rule cases and arbitrary
numerical-code converse live in [PALogic/NumericCheck](../../pa-logic/PALogic/NumericCheck).
The independent [PA Σ₁ receipt verifier](../../pa-analysis/PAAnalysis/SigmaReceipt/README.md)
recognizes both syntax-only and truth receipts for the original formula
codes in arbitrary packed environments. These exact numerical checks are
not themselves the quantified object-PRA reflection reductions.

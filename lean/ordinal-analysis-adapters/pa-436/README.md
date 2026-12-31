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

These are actual notation and realization instances. The conventional
theory-ordinal identifications and proof reductions are separate
calibration/justification contracts. Build with Lean 4.36.0:
`lake build` (94 jobs passed).

# ACA₀ source calculus adapter

An actual classical Hilbert L2 calculus with arithmetic comprehension
and arithmetic induction, using the same logical and arithmetic axiom
formulas as the existing L2 library (without BI). An arbitrary extra
axiom predicate gives the extension calculus. Independent structural
source admission, executable proof-tree checker, proof materialization
in both directions, and soundness in the literal coded omega-model
semantics are verified.

The names in `OrdinalAnalysisAdaptersACA0436.Certificates` instantiate
`CheckerAccepts`, `CheckerRecognizes`, `CheckerExact`, `DerivationSound`,
`MaterializationSound`, `HostCompleteness`, `MaterializationComplete`,
`CheckerHostSound`, `LiteralProofExists`, `HostReification`,
`ClosedFormulaMeaning`, `ImplicitObjectSoundness`, `SemanticSoundness`,
and `FixedModelSoundness`. The source profile is anchored to the actual
derivation and checker, not to truth of the end formula.

Soundness is relative to finite valuations in a coded standard-number
omega-model satisfying ordinary arithmetic comprehension with a full
compositional satisfaction real. The adapter does not assert semantic
completeness, arbitrary nonstandard model soundness, PRA derivations,
ordinal notation/calibration, or primitive-recursive numerical
realization of checker operations.

The `Codecs` module verifies canonical formula, proof, and judgment encodings and an exact executable raw numerical checker. Primitive-recursive realization of this numerical checker remains a separate obligation.

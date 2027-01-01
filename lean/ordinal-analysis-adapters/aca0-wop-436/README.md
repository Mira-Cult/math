# Literal ACA₀ preservation of ordinary ordinal exponentiation

The original Hilbert ACA₀ calculus proves the uniform assertion that, for every coded strict
linear order given by sets of natural-number domain and comparison codes, its well-ordering
implies well-ordering of the packed finite weakly descending exponent-word presentation.

The exact source formula is `L2Logic.OmegaExponent.preservationFormula` and its closed proof is
`L2Logic.OmegaExponent.preservationDerives`, for every extra-axiom predicate (including none).
`UniformOmegaExponentSentence` identifies the fixed syntax with its coded graph interpretation.
No soundness/comprehension hypothesis is attached to the proof theorem itself. The proof uses
arithmetic comprehension and an arithmetically deterministic trajectory to select strictly
smaller values from a hypothetical bad class, then input well-ordering to obtain a minimum
bad head. The least multiplicity of that head allows a longer common prefix and a strictly
smaller head, a contradiction. The argument works in the literal source calculus, including
nonstandard numerical models, rather than only over standard-number host semantics.

The package uses the shared PRA–L2 trajectory and actual native packed-word arithmetic proofs.

`OrdinalAnalysisAdaptersACA0WOP436.preservationDictionary` instantiates
`Capability.Justification.ObjectOperatorPreservation` using exactly the
existing `OrderFunctor.exponentWords`, the original ACA₀ certificate base,
and all coded strict linear orders. Its meaning explicitly transfers the
actual packed ordinal comparison to and from finite descending exponent
lists. `preservationProof` uses noncomputable certificate reification from
the checked original derivation; it is not a claimed executable printer
or primitive-recursive proof producer.

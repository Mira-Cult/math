# Replaying arithmetic-only proof terms in PA

`PAErasure` is a literal interpretation of L2 formulas in the original PALogic first-order calculus: set membership becomes false, the set quantifier is erased, numeric terms are unchanged, and numerical quantifiers are preserved. Every source logical, PA, and induction axiom except comprehension is mapped to an actual PA Hilbert derivation. Extra axioms are supplied as PA theorems, not contextual hypotheses. No unrestricted conservativity theorem is assumed.

`ProofSpecialization` traverses the actual imported source proof terms and maps the original L2 axioms and derivability constructors to this checked interpretation. It regenerates proof-dependent structures with the specialized field types. The command rejects arithmetical comprehension and unmapped proof-relevant eliminators, and never creates axioms. Each resulting theorem, definition and inductive declaration is checked by the Lean kernel. A failure to type-check is a failed replay, not permission to assume the missing obligation. This is a proof replay of a specified existing theorem, not proof search.

`PAGraphReplay` replays the existing graph totality/functionality proofs and exposes the ordinary source results:

- `PALogic.PRRepresentation.paGraphTotal p ts y fresh` is an actual `PALogic.Spec.PA.Derives (.ex y (compile p ts (.var y)))`, for every actual PR description and finite argument vector, with `y` fresh in the argument terms.
- `PALogic.PRRepresentation.paGraphFunctional p ts a b` is the actual PA derivation of `compile p ts a → compile p ts b → a = b`.

These concern the published original PA graph formulas, not merely ambient interpretation. They do not assert arbitrary ACA₀ proofs are PA proofs. The full quantified reflection reduction still needs the receipt-introduction proof and weak-base extraction.

Strict qualification uses `--trust=0 -DwarningAsError=true`; all final axioms reports contain only the standard Lean axioms.

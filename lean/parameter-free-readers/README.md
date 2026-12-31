# Explicit parameter-free readers (Article 6)

Standalone Lean 4.36 formalization for Article 6 of the [research edition](https://github.com/Mira-Cult/math/tree/758959da46ae9e6a96e8f4905ddf12b66160e561/notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition).

- Language: finite type syntax with explicit restrictions on universal bodies, type substitution, closedness and nesting level. The evaluated terms retain type introduction/opening; every CBV frame, counted iteration and draw choice is a transition. Fixed binary numerical primitive codes use a total operation parameter; arbitrary arities may be represented by coded tuples. This covers the core evaluator, not its numerical cost equivalence to any particular legacy clock microsteps.
- Semantics: value candidates, continuation goodness, semantic renaming and substitution, parameter-free universals independent of older assignments.
- Fundamental: ambient Lean accessibility of the complete explicit transition tree for each admitted closed reader, including arbitrary numerical replies. No additional termination or rank hypotheses.

The statements ParameterFreeReaders.fundamental and ParameterFreeReaders.closedReader_accessible use only propext and Quot.sound in the present strict replay. The semantic independence theorem also uses Classical.choice. This is a host-level result, not a proof in literal object Π¹₁-CA₀ or finite ID. The actual numerical history, grouped alias and conventional finite-cut proofs are developed in the modules described below. The exact ordinal calibration and named object-theory derivations are separate mathematical claims.

The core passed a 38-job Lake build, and the numerical coding adapter passed a complete 44-job Lake build at the matching version. Run sh verify.sh with Lean 4.36.0. No Mathlib or other external dependencies are needed for the core. The optional sibling-layout [coding adapter](coding-adapter/README.md) supplies the actual literal PR history presentation.

## Numerical histories and finite-row infrastructure

The additional History, Comparison and Execution modules prove that the numerical-label relation is functional and covers every actual step, that the explicit next-state computation agrees with that relation, and that executing a finite word is exactly the legal-history test. The generic KB proof is axiom-free. The concrete closedReader_history_wf and closedReader_padded_wf endpoints use the standard Lean axioms only; the latter covers the invalid-first convention for any supplied decoder to legal histories, not an unproved concrete PR encoding. KB comparison is strict, transitive, trichotomous and has a Boolean decision function. The numerical recognizer is executable relative to the given primitive operation; an arity-indexed PR coding theorem is still separate.

Accessibility and LeastNumber formalize the disjoint tagged union of independent accessibility rows, individual slice leastness, the closure of a slice path's complement with all other slices included, and uniform least-child path construction from nonaccessibility. The path function is defined by numerical iteration of a uniquely characterized least child, not a supplied selector. These are host-level lemmas about actual predicates and relations. They do not assert an object ID proof of a reader's accessibility or the ordinal bound.


## Positive named types and checked history orders

`NamedTy.localType/general` are the local/general grammars of Article 6 §6.
`Acyclic.resolve` resolves a finite, closed, backwards-only declaration list;
`Declarations.lookup_eq` checks that resolution realizes each declared
outermost conversion, and `PositiveTyped.expand` erases these conversions
without changing a single runtime instruction. `positiveReader_accessible`
and `positiveReader_history_wf` prove ambient accessibility and history
order well-foundedness for these actual derivations. The ambient proof
uses unrestricted candidate quantification via `RawTyped`; it does **not**
establish the finite-ID or Π¹₁-CA₀ object-theory bounds in Theorem 6.1.
`Accessibility.Tagged.leastSlice` proves the grouping of disjoint tagged
accessibility rows at the predicate level, not their derivability in ID.

## Conventional Buchholz finite cuts (Article 6 §§3–4)

`BuchholzSyntax` defines the actual finite-index words of principal
terms, legal comparison, (F_i) and (G_i) generators. Its proofs
check the generator inclusions, nested-generator implication and
size decreases used in the row construction.
`DecreasingWords` proves lexicographic induction for nonincreasing
finite words over any well-founded alphabet.
`BuchholzRows` constructs the actual least guarded accessibility rows
(W_i), checks closure and leastness, and proves legality of the towers
(B(m,k)=D_m^k0) and cuts (D_0B(m,k)).
`BuchholzWords` handles finite ordered sums of principal slices and
their sorted words. `BuchholzCuts` proves `N_wf`, the simultaneous
row lemma `N_allrows`, `internal_N`, and the resulting exact
`finiteCutWF`. The additional `collapsedTowerCofinal` theorem checks
syntactic cofinality of these cuts below (D_0D_{m+1}0), and
`freshCutWF` checks that whole cut's ambient comparison.

These are genuine kernel-checked host mathematical proofs of the
finite-cut induction, not merely imported ordinal bounds. They do
**not** yet establish encoded finite first-order (ID_m) derivability,
classical ordinal valuation by (psi_0), extraction to addressed
readers, or Appendix A's finite-ID proof normalization and labelling.

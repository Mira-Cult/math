# Tall analytic ideals cannot be Ramsey on every positive set

## Reader’s guide to the Lean formalization

**[`TallIdeal.noTallAnalyticRamsey`](Ideal.lean#L29)** rules out the
analytic case. [`TallIdeal.noTallBorelPairRamsey`](Ideal.lean#L44)
gives the original Borel case with ideal laws expanded and the coloring
defined on actual unordered pairs.

A search of [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec)
and the [Mathlib release used for this proof](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
found no exact declaration of the full question in those snapshots.
The [research note](../README.md#readers-guide-to-the-lean-formalization)
compares the local definitions with the source formulations.

`TallIdeal.noTallBorelPairRamsey` expands the ideal laws and uses the
product Borel σ-algebra on binary sequences. In
[Pairs](Ideal/Pairs.lean), `Pairs X` consists of the two-element subsets
of $`X`$. The requirement on the ideal is

```lean
∀ X ∉ I, ∀ c : Pairs X → Bool, ∃ Y ⊆ X, Y ∉ I ∧ ∃ b : Bool,
  ∀ p : Pairs X, (↑p.val : Set ℕ) ⊆ Y → c p = b
```

The quantifier over every positive $`X`$ matters. `pairRamsey_iff` gives
the equivalent increasing-pair formulation used inside the proof.
[Basic](Ideal/Basic.lean) defines the coding of a family of subsets of
the naturals and its ideal, tallness and Ramsey conditions.

The stronger endpoint is

```lean
theorem noTallAnalyticRamsey :
    ¬ ∃ I : Set (Set ℕ), Law I ∧ Tall I ∧ MeasureTheory.AnalyticSet (codes I) ∧ Ramsey I
```

No definability hypothesis on the coideal is required. This excludes the
analytic case and leaves room for the coanalytic examples discussed in
[the references](../README.md#references).

## Proof route

The [paper](../paper/paper.pdf) constructs a
tree for which every infinite path has small output. The Ramsey property
would produce a path with positive output. The formal argument uses the
same contradiction, with some changes to the intermediate constructions.

1. [Param](Ideal/Param.lean) obtains a continuous parametrization from
   Mathlib's analytic-set definition. [Tower](Ideal/Tower.lean) uses a
   diagonal construction for the ultrafilter argument and proves that
   unions of small entries from a tower are small.
2. [FactA](Ideal/FactA.lean) gives the Baire property for projections
   with Baire-space witnesses. [FactB](Ideal/FactB.lean) proves the
   residual-section argument for streams over a discrete ordered set
   with a least element. The proof uses [local choices on open sets](Ideal/ResidualSelection.lean)
   and allows nonseparable spaces.
3. [Rows](Ideal/Rows.lean) and [Cylinders](Ideal/Cylinders.lean)
   encode the row choices. [Transition](Ideal/Transition.lean)
   establishes the invariant and [Cover](Ideal/Cover.lean) supplies
   the finite cover. [State](Ideal/State.lean) uses convergence of
   witness prefixes to prove smallness on every infinite path.
4. [Path](Ideal/Path.lean) applies Ramsey twice, first to decide
   reservoirs by a lexicographic coloring and then to space the output.
   This yields the contradictory positive path.

## Replay

Use Elan in this directory. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and Mathlib to v4.35.0.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --verbose Ideal
```

[Audit.lean](Audit.lean) reports the axiom dependencies of the indicated
results. They use only a subset of `propext`, `Classical.choice` and
`Quot.sound`. Inspect the statements as well, since theorem parameters
do not appear in the axiom list. To replay the imported libraries too,
run `lake env leanchecker --fresh --verbose Ideal`.

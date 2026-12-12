# Lean proof of selectivity for ℤ-Ramsey ultrafilters

## Reader’s guide to the Lean formalization

**[`Ramsey.resolution`](Ramsey.lean#L34)** gives a member with distinct
distances, selectivity and two P-point conclusions on the original
ultrafilter. [The partition equivalence](Partition.lean#L29) identifies
the constant-or-injective definition of selectivity with meeting every
cell of a countable partition into small sets in at most one point.
This applies [on the integers](Partition.lean#L63) and [after pushing
forward to the naturals](Partition.lean#L68) by absolute value.

A search of [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9c07ad104a66d835e6318480010d5c17f940adec)
and the [Mathlib release used for this proof](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
found no exact declaration of the full question in those snapshots.
The [research note](../README.md#readers-guide-to-the-lean-formalization)
compares the local definitions with the source formulations.

An external definition of the *conclusion* appears in
[`IsRamseyUltrafilter` in Atlas](https://github.com/facebookresearch/atlas-lean/blob/5faf17acdf1a0302c05c508b386ff2b86804bebd/MathlibExt/SetTheory/Ultrafilter/Ramsey.lean#L40-L42).
The proof here uses Mathlib alone. Its main statement is

```lean
theorem resolution (U : Ultrafilter ℤ) (hu : Nonprincipal U) (hr : ZRamsey U) :
    (∃ A ∈ U, DistinctDistances A) ∧ Selective U ∧ PPoint U ∧ HasPseudointersections U
```

The quantifier is over Mathlib ultrafilters on the integers. In
[Basic](Ramsey/Basic.lean), the pair coloring is symmetric and
translation invariant off the diagonal. Selectivity tests every function
to the naturals. The last two conclusions give the partition and
pseudointersection formulations for the original ultrafilter.
[Distinct](Ramsey/Distinct.lean) allows either orientation of each pair.
The proof makes no assumption about the continuum and gives no
existence theorem.

## The three colorings in the [paper](../paper/paper.pdf)

1. [Arithmetic](Ramsey/Arithmetic.lean) strips factors of three from the
   two adjacent gaps in a triple. [Distances](Ramsey/Distances.lean)
   uses the first coloring to force eventual agreement modulo every
   power of three on a single member.
2. For each function $`h`$, the second coloring forbids distances realized
   by $`x<y\le h(x)`$ on that member. Taking $`h(x)=2x`$ gives unique
   positive differences. [Thin](Ramsey/Thin.lean) deduces the gap limit
   for the natural-number version.
3. [Selectivity](Ramsey/Selectivity.lean) encodes agreement of two
   function values as a color of the distance.
   [Integers](Ramsey/Integers.lean) proves the equivalence with distance
   colorings and transfers the conclusion along absolute value restricted
   to a half-line belonging to the ultrafilter.

This project covers the main theorem. The
[companion](../supplementary-colorings.md) on prescribed
families of tests has a separate written proof.

## Replay

Use Elan in this directory. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and Mathlib to v4.35.0.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 Partition.lean
lake env leanchecker --verbose Ramsey
```

[Audit.lean](Audit.lean) reports the axiom dependencies of the indicated
results. They use only a subset of `propext`, `Classical.choice` and
`Quot.sound`. Inspect the statements as well, since theorem parameters
do not appear in the axiom list. To replay the imported libraries too,
run `lake env leanchecker --fresh --verbose Ramsey`.

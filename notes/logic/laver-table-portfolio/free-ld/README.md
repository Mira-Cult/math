# Free Left-Distributive Subalgebras of the Classical Laver Inverse Limit

[Paper (LaTeX)](paper/paper.tex) · [PDF](paper/paper.pdf) · [Lean formalization](formalization/) · [Finite verification](verification/)

Under unbounded first-row periods (LT), the written proof constructs a freely generated subalgebra on continuum many generators in the actual ordinary Laver inverse limit, using finite rank traces. It also proves the arithmetic equivalence of LT with unbounded finite canonical high-factor alignment minima, and existential-theory equivalence for nonempty free LD algebras under LT. The [companion canonical-extension paper](../c1/paper/paper.pdf) proves the nonmonogenic existential comparison in ZFC, leaving the rank-one comparison as the unresolved case without LT. These statements are distinct from actual rank-into-rank embedding realization or an increase in consistency strength. The antecedents and separate embedding-algebra results are credited in the paper.

## Reader’s guide to the Lean formalization

The main theorem is **[`LaverTools.FiniteLD.Doubling.canonical_stream_family_free`](formalization/bridge/CanonicalContinuum.tail.lean)** together with `streamGenerators_injective`. This theorem concerns the actual coherent ordinary Laver table inverse limit, not an abstract algebra with supplied freeness. It assumes ordinary LT and uses binary streams as colors.

- [CanonicalPeriodBridge.tail.lean](formalization/bridge/CanonicalPeriodBridge.tail.lean) and subsequent bridge modules: actual finite row periods, critical ranks and action covariance, transported-block separation, and good coherent actions derived from the upstream canonical finite table proofs.
- [CanonicalFactorUnbounded.tail.lean](formalization/bridge/CanonicalFactorUnbounded.tail.lean): `canonical_factor_no_bounded_witness`, `canonical_factor_minimum_unbounded` under LT.
- [CanonicalFactorExistence.tail.lean](formalization/bridge/CanonicalFactorExistence.tail.lean): `canonical_finite_witness_exists`, `canonical_finite_minimum_exists` for each finite level without LT, and `LT_factor_minima_exist_unbounded`. The preceding [CanonicalFactorIdempotent.tail.lean](formalization/bridge/CanonicalFactorIdempotent.tail.lean) verifies residue-2 modulo 4 uniqueness, not the full arbitrary-valuation result of the paper.
- [CanonicalExistentialQF.tail.lean](formalization/bridge/CanonicalExistentialQF.tail.lean): `canonical_nat_exists_qf_iff`, parameter-free existential quantifier-free formulas in the pure magma equality language (the paper derives the stated full cardinal-rank comparison by finite support).

The written proof of the reverse implication from unbounded minima to LT and the object-PA arithmetization/circuit argument are **not** literal Lean object-PA proofs. The historical source-only v9 replay establishes the indicated mathematical Lean statements, not a proof of LT, the PA biconditional inside object syntax, or an I3 embedding realization.

## Replay

With Lean 4.30.0 (bundled standard libraries), Python 3.10+, and `lean` on PATH or `LEAN` set:

```sh
cd formalization
sh replay.sh
```

This is a portable copy of the historical v9 replay input: all 15 canonical-table components, all 28 bridge components, all eight comparator modules, and the original assembly script. The exact byte hashes are checked before assembly. The original script applies a single checked-in-context Lean 4.30 compatibility rewrite in memory to the upstream modulus proof and suppresses one stylistic warning on C1Comparison; it checks the joined source with the kernel at `--trust=0 -DwarningAsError=true` and rejects `sorryAx`. The historical strict v9 replay succeeded using Lean 4.30.0, only standard Lean axioms reported. Release preparation confirmed exact input bytes and did not use a new Lean 4.30 installation to rerun that historical proof.

The auxiliary finite C++20 canary in [verification/](verification/) checks actual finite residue idempotents, rank actions, and numerical alignment minima through width exponent 18. It is a check of finite cases, not a substitute for the general argument or its Lean proof.

The mathematical development and manuscript were prepared by OpenAI assistants under the author’s research direction.

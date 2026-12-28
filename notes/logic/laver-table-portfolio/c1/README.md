# Elementary Left Translations in the Canonical Extension of the Free Left-Distributive Algebra

[Paper (LaTeX)](paper/paper.tex) · [PDF](paper/paper.pdf) · [Lean formalization](formalization/)

The paper proves elementary left translations in the canonical square-transition direct limit of the one-generator free left-distributive algebra in ZFC. It also gives square-root/range interpolation with explicit finite syntactic bounds, homogeneity of the canonical limit, and a scheduled elementary-translation extension of a countable left-cancellative LD algebra. The expanded paper classifies fair generator-only schedules, gives canonical many-generator extensions with elementary translations and transitive automorphism groups, and proves existential equivalence in ZFC for all nonmonogenic free LD ranks. It answers two conclusions in Question 66 and the existence clause of Question 67 of Cramer–Ho–Miller Edwards–Trang ([arXiv:2604.08768](https://arxiv.org/abs/2604.08768)); their remaining rank-one versus rank-two existential comparison is open in the paper.

The historical Lean development supplies an actual canonical limit, free cancellation, first-order elementarity in the pure magma language, the finite interpolation bounds, and an abstract scheduled extension. Homogeneity, the broader fair-schedule classification, rank comparisons and universality of the canonical limit as presented in the paper are written proofs; no assertion that the full paper is kernel-formalized is made.

## Reader’s guide to the Lean formalization

The principal declaration is **[`C1AcyclicComplete.canonical_C1_elementary`](formalization/C1AcyclicComplete.lean)**. The carrier is the canonical square-transition direct limit of the free monogenic LD term congruence quotient. Its left translations preserve and reflect satisfaction of every finite first-order formula of the equality/magma language, carrying all parameters by the translation. It does not assume LT or any elementary rank embedding.

- [C1Interpolation.lean](formalization/C1Interpolation.lean), [C1Canonical.lean](formalization/C1Canonical.lean): square/range interpolation and the actual quotient limit.
- [C1WitnessBound.lean](formalization/C1WitnessBound.lean): `C1WitnessBound.witness_correct`, `stage_exact`, `witness_bound_closed`, `witness_rho`, `inverse_term`; exact construction of a root and preimage word pair, stage and leaf counts, right-spine/inversion identities. The cancellation premise of the inverse-term argument is discharged for the monogenic quotient by the final cancellation theorem.
- [C1AcyclicComplete.lean](formalization/C1AcyclicComplete.lean): `sigma_nontrivial`, `braid_shelf_acyclic`, `free_cancellation`, and `canonical_C1_elementary`. The proof uses explicit local integral coordinate actions (Dehornoy–Dynnikov–Rolfsen–Wiest, *Ordering Braids*, Ch. XII); 99 finite rational-support factor identities are checked by kernel reduction via [C1DynnikovCertificate.lean](formalization/C1DynnikovCertificate.lean) rather than by an external solver ([authors’ PDF](https://dehornoy.lmno.cnrs.fr/Books/Ordering/Dhr.pdf)).
- [C1FairLimit.lean](formalization/C1FairLimit.lean): `C1FairLimit.countable_elementary`, `schedule_fair`, `scheduled_base_embedding`. The generic extension starts with explicit countable, inhabited, left-cancellative LD data; it does not assert unconditional cancellation for arbitrary many-generator quotients. [C1FairCanonical.lean](formalization/C1FairCanonical.lean) specializes it to the canonical monogenic setting.

## Reproduce

Use Lean 4.30.0 with its bundled standard libraries, with `lean` on PATH or `LEAN` set to the executable. From [formalization/](formalization/):

```sh
sh replay.sh
```

The supplied 12-module core had a clean historical kernel replay at Lean 4.30.0; the two fair-extension files are additional historically checked modules. The source checksums reproduce those exact source bytes. The final declarations of the core reported only `propext`, `Classical.choice`, and `Quot.sound` (the finite certificate itself uses a subset). No `sorryAx`, `native_decide`, external theorem axiom, or supplied proof object is needed. The release preparation verified the historical bytes; it did not rerun the complete Lean 4.30 kernel replay using a fresh toolchain. The replay script checks the pinned source bytes, checks the stated version, and compiles the dependency order; the C1Comparison constructor-name-as-variable style warning alone is suppressed.

The paper and proof files use the ordinary repository provenance and original mathematical credits. The mathematical development and manuscript were prepared by OpenAI assistants under the author’s research direction.

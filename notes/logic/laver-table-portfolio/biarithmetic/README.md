# Full Second-Order Arithmetic in the Ordinary Laver Inverse Limit

[Manuscript](paper/paper.tex) (pdfLaTeX source), by Mira.

The paper constructs a parameter-free bi-interpretation between the full ordinary inverse limit in its original one-operation language and the full standard two-sorted arithmetic structure (natural numbers and all subsets). It is unconditional on the ordinary unbounded-period hypothesis. This is not a theorem about arbitrary Henkin models, proof-theoretic ordinals, or the countable generated subalgebra.

## Verification and scope

The mathematical paper gives both interpretations and the definable round trips. The attached [Lean source](formalization/NativeStandardCarryRoundtrip.lean) independently checks the binary carry/borrow inverse formulas, including the all-ones boundary and a generic unique-composite lemma conditional on the raw mask bijections. This supporting lemma is not a kernel proof of the full bi-interpretation.

Earlier independently reviewed formal verification reported exact forward truth preservation, reverse truth preservation, and natural-code many-one reductions for the actual coherent-row interpretation. The strongest reported declaration was `LaverLimitNaturalTruthDegree.numeric_truth_many_one`, extending `LaverLimitArithmeticEquivalence.truth_equivalence`. The reported dependency closure had 144 source modules. This particular public package does not yet contain that closure; the named results are therefore not independently replayable from this package, and no full kernel-verification claim is made here. The reverse interpretation and operation-preserving structural round trips have the paper proofs.

## Replay

Use Lean 4.36.0 (only bundled Std required).
```sh
cd formalization
lean --trust=0 -DwarningAsError=true NativeStandardCarryRoundtrip.lean
```
The exact source checked successfully with Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. See [recorded axiom audit](formalization/replay-output.txt). No sorryAx.

Build the manuscript with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in the paper directory.

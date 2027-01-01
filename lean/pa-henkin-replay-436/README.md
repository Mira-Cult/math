# PA Henkin replay (Lean 4.36)

Optional source-proof replay package. It specializes the existing arithmetic Henkin term model and full arithmetic-induction proof to the actual first-order PA Hilbert calculus through `L2Logic.PAReplay.PAGraphReplay`. No comprehension axiom is accepted by the replay. Dependencies on `graded-clock-aca-proof` provide the existing generic relation-truth and induction proofs, not any clock principle or extra PA axiom.

* `PAProofReplay.L2Logic.ACA0.ArithmeticHenkin.Seed.diagram`: actual consistent-context saturation in PA-only diagrams.
* `numberModel`: canonical model of actual primitive recursive arithmetic operations.
* `relationTruth`: exact truth of the original arithmetic relation formula in that diagram.
* `L2Logic.PAOnly.diagramComplete`: literal PA derivability from all such saturated diagrams.
* `fullInduction`: full arithmetic induction for a fixed numerical `Relation` and arbitrary model parameters.

The three leaf modules and umbrella were qualified with Lean 4.36.0, `--trust=0 -DwarningAsError=true -DElab.async=false`, all exit 0. Every listed axiom report contains only `propext`, `Classical.choice`, `Quot.sound`. `lake --wfail env lean --version` passed against exact relative path manifest; no new external dependency. This is a completeness/source-proof transfer tool, not a uniform numerical proof-code selector or a reflection theorem by itself.

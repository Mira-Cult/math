# Functional interpretation into ground readers (Lean 4.36)

Optional extension of [ground-reader-436](../ground-reader-436/). The original checked RCA₀ and WKL₀ source is the certificate input and the original literal well-ordering formula `Ground.Source.sentence`; no small-sequent restriction or tuple-grammar recognizer is imposed. The target is the existing oracle-relative primitive recursive / scheduled ground-reader program, not the older `Source.Pass` interface.

## Proof architecture

* `FunctionalProofCompiler`: direct syntax-directed finite-type interpretation of the original logical rule roster. `FunctionalArithmeticLeaves`, `FunctionalInductionSource`, and `FunctionalDeltaSource` implement the actual arithmetic axioms, restricted induction, and Δ⁰₁ comprehension respectively (the source grammar is the one declared by the original RCA checker). No supplied leaf dictionary remains for RCA₀.
* `FunctionalGraphReceipt`: uniform positive receipts and decision/refutation for the actual PR graph compiler in every finite arity, using explicit finite beta courses and the already published arbitrary-model CRT library. `FunctionalSourceCounteredge` installs the actual stream graph, constructs total/function/domain/selected-descending witnesses, and extracts a numeric counteredge from the literal compiled WO proof.
* `FunctionalActualRCA`: closed typed elementary source-to-term extractor, exact successful input guard, output soundness and coverage; compile to the existing RPR scheduled reader. Exact fresh and paid ordinal suprema follow from the actual compiled image covering the original tuple proof family and the existing syntax-directed ground upper bounds.
* `FunctionalActualWKL`: translate the genuine original WKL leaf into a single fixed quantified premise. Finite counterexample-relevant branch installation and strong majorization compute a closed numerical bound, then bounded search finds an actual counteredge. No infinite branch is executed and no host choice computes the reader.
* `WKLRegression` and the compiler regression statements exercise the original source checker and actual reader semantics.

The arithmetic beta/CRT modules are imported from [pa-clock-reflection-436](../pa-clock-reflection-436/) without copying source. The source checker and actual scheduled machine come from the existing ground reader package. This is a theorem-level proof interpretation and exact checked compiler domain: neither proof-code enumeration nor semantic truth is used as a supplied extractor. Mathematical correctness proofs may use classical Lean axioms; the source-to-term and reader constructors are data-valued. No claim is made that accepted certificates have a PR code generator, that this is a literal PRA proof of every analytic component, or that the earlier `Small.Closed` target covers all source proofs.

Build with `lake --wfail build` in this directory using Lean 4.36.0 and the pinned local package manifests.

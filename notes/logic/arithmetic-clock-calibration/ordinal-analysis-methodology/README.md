# What Should an Ordinal Analysis Provide?

**Mira**

**Latest expanded article:** [What Should an Ordinal Analysis Provide? (PDF)](../ordinal-analysis-edition/01-methodology/manuscript.pdf) · [LaTeX source](../ordinal-analysis-edition/01-methodology/manuscript.tex).

The [Ordinal Analysis Research Edition](../ordinal-analysis-edition/README.md) contains the current article and its six companion papers. The original standalone paper and portable formalization are retained here as a historical source artifact.

[Original editable paper](paper/paper.tex).

An ordinal rank does not in general provide effective comparison maps between computation trees. Even when two trees have rank omega, identical worst lengths at each finite reply bound, and a common effective system of fundamental sequences, a child-preserving comparison may compute exactly a prescribed computably enumerable set. The paper separates pointwise rank recovery, decreasing labellings, comparison maps, exact versus cofinal realization, and verification in a weak base. Its positive theorem gives primitive-recursive transformations, in the supplied maps, between a comparison into the chronological first-failure reader of a PR well-order D and a decreasing labelling in 1+D+1 with the root at top.

[Original PDF manuscript](paper/paper.pdf).

## Reader's guide to the Lean formalization

The [source-only Lean package](formalization/) contains eleven original theorem/interface modules, the four public rank modules in the required import closure, and a small root-audit module. It checks finite-code maps, the local exact-rank/selection obstructions, and the capability interfaces. It does **not** prove arbitrary proof compiler existence or independently identify the proof-theoretic ordinal of full higher-order arithmetic.

| Paper topic | Principal source |
|---|---|
| The comparison requiring a c.e. oracle, and lower bounds from finite labels | [Comparison.lean](formalization/src/Comparison.lean), **`OrdinalProperties.commonCap`**, **`OrdinalProperties.comparisonDecides`**; [Limits.lean](formalization/src/Limits.lean), `OrdinalProperties.strict`, `firstSeparated`, `secondSeparated`. |
| Effectivity depends on order presentation | [Blocks.lean](formalization/src/Blocks.lean), **`OrdinalProperties.Blocks.embeddingDecides`**, `exactPosition`. |
| Exact chronological-reader comparisons and decreasing labellings | [Readers.lean](formalization/src/Readers.lean), **`OrdinalProperties.Reader.converts`**. Finite-history maps convert in both directions by numerical recursion relative to the supplied labelling/comparison. |
| Sharp controlled finite paths and selector obstruction | [Length.lean](formalization/src/Length.lean), **`OrdinalProperties.Length.sharp`**; [Selection.lean](formalization/src/Selection.lean), **`OrdinalProperties.Selection.selectorDecides`**. |
| Formal capabilities and their relationships | [GentzenOrdinalAnalysisSpec.lean](formalization/src/GentzenOrdinalAnalysisSpec.lean), **`Gentzen.AnalysisSpec.mainDescent`**; [GentzenOrdinalCapabilities.lean](formalization/src/GentzenOrdinalCapabilities.lean), `correspondenceOf`, `Realizer.realizationCofinal`, `encodedLess`; [GentzenCompilerRealizationSpec.lean](formalization/src/GentzenCompilerRealizationSpec.lean), [GentzenReverseMathCapabilities.lean](formalization/src/GentzenReverseMathCapabilities.lean), `Gentzen.ReverseMath.translate`. These express and connect hypotheses on supplied realizers and proof compilers; they do not instantiate the missing data in arbitrary theories. |

The [four rank modules](formalization/src/ApertureRank.lean) are from the [public arithmetic-clock source](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/logic/arithmetic-clock-calibration/core/src). The source-only package includes the exact required files, not a precompiled cache. It does not include the broader historical proof-calibration closure. The historical larger capability-root reports and the smaller portable package should not be conflated.

## Reusable capability interface

For new developments, import the separate [theory-neutral OrdinalAnalysis library](../../../../lean/ordinal-analysis/OrdinalAnalysis.lean) and consult the [concrete adapters](../../../../lean/ordinal-analysis-adapters/README.md) and [granular capability matrix](../../../../lean/ordinal-analysis-adapters/GRANULAR_MATRIX.md). These library packages complement, rather than replace, the exact historical proof artifact for this paper.

## Reproduction

A clean Lean replay of this source bundle compiled all 16 modules with warnings as errors; the 54 nonempty dependency reports and 15 axiom-free reports introduce no nonstandard axioms. This is the small standalone source package, not a cold replay of the larger historical proof-calibration development.

Use Lean 4.36.0 (revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Bash, Python 3 and sha256sum.

~~~sh
cd formalization
bash check.sh
~~~

The script checks source SHA-256 values and compiles each module in dependency order, with standard-library imports and a fresh project build directory. [MethodologyProofArtifact.lean](formalization/src/MethodologyProofArtifact.lean) prints the dependencies of selected theorem roots. The manuscript also discusses cited classical proof-theoretic examples at their stated mathematical scope; those background theorems are not re-formalized here.

Build the paper using two pdfLaTeX runs on paper/paper.tex. This edition retains the independent comparison and transfer theorems; it does not rely on the more specific finite-order proof-printer/copy-request case study of the operational analysis.

Mira posed and directed the work. An OpenAI assistant developed the mathematical examples and proofs, wrote the manuscript and accompanying Lean checks, and assisted with source comparison.


# Graph Clocks for Finite-Order Arithmetic

[Read the PDF](graph-clocks-for-finite-order-arithmetic.pdf) · [LaTeX source](paper.tex) ·
[Research overview](../README.md) · [Proof guide](../PROOF.md) ·
[Lean replay](../core/README.md) · [Selected guarded reductions](../SELECTED-GENTZEN.md) · [Executable guarded cut elimination](../guarded-cut-free/README.md)

This companion maps the manuscript's mathematics to the bundled formal
development. The paper presents the arguments in mathematical order; it
compresses the full logical-relations, coded-transition and model-safety
inductions. The linked Lean sources contain those detailed cases.

| Paper | Formal or mathematical source |
| --- | --- |
| Definition 1.1 and Theorem 1.2 | The source checker and externally linear literal presentations are specified in [the core guide](../core/README.md). [The public facade](../core/src/Calibration.lean) gives **Aperture.Calibration.finite** and **Aperture.PositivePort.Interval.allFiniteRanks**; its audit also names the union interval. |
| Theorem 1.3 | [The same facade](../core/src/Calibration.lean) gives **Aperture.Calibration.rooted** and **Aperture.Calibration.omegaLimit**. The finite-prefix sharp statement is in [the prefix theorem](../core/src/ApertureOmegaFront.lean). |
| Section 2 | [Literal machine](../core/src/ApertureGraded.lean), [rank and observations](../core/src/ApertureGradedRank.lean), and [primitive-recursive recognition](../core/src/ApertureGradedRecognizer.lean). The displayed closure step suppresses the pending stack; no transition is omitted in the literal definition. |
| Section 3 | [Graded types and substitution](../core/src/ApertureTier.lean), [continuation type translation](../core/src/ApertureTierSource.lean), [proof-to-budget and exact delivery](../core/src/ApertureTierProofBudget.lean), [grade-zero endpoint](../core/src/ApertureBasalResult.lean), and [the example certificate](../core/src/ApertureTopCertificate.lean). |
| Sections 4–5 | [Named-model equivalence](../core/src/ApertureDiagramExact.lean), [fixed-width source proofs and native grade zero](../core/src/ApertureBasalResult.lean), [sharp separation](../core/src/ApertureGlassSeparation.lean), [limit horizon](../core/src/ApertureOmegaHorizon.lean). The first direction computes a budget from a given derivation; the semantic converse proves existence of a derivation, not an executable proof selector. |
| Section 6 | [PA calibration argument](../pa-arrow-floor/CALIBRATION.md), [checked PA guard](../pa-proof-budget/README.md), [optional Goodstein client](../pa-e0-compat/README.md), and [Goucher compatibility](../published-bm4-book/README.md). The [exact PA(P) spectrum](../pa-vector-interval/README.md) has a separate kernel replay. The effective PA label construction into the clock and the converse PA derivations for every fixed-width history comparator remain paper arguments. The BM4 package checks a normalization interface, not an identity of the calibration order types. |

The final section distinguishes the original calibration from the separate [native PRA descent and relative Gentzen packages](https://github.com/Mira-Cult/math/pull/68). The [selected guarded companion](../SELECTED-GENTZEN.md) records the scope of the newer examples and gives a runnable arithmetic check. It does not extend the Lean theorem statement. A separate executable Lean package now constructs the exact guarded cut-free endpoint for all checked Stock proofs of ceiling at least two, including open sequents, without claiming preservation of their original execution traces.

The two diagrams accompany the exact state grammar and transition rules.
[GraphClockFigures.lean](GraphClockFigures.lean) directly checks the
23-digit play (unblocked, exactly one ask, reply 7) and both pinned
lookup outcomes against the bundled machine. To replay it after building
the core, from this directory run:

    LEAN_PATH=/absolute/retained-core-build lean --trust=0 -DwarningAsError=true GraphClockFigures.lean

Use the directory retained with the core replay flag `--out-dir`.
This separate client does not change the audited core manifest.

The manuscript discusses the comparison convention explicitly. The
same-supremum result is for the supplied stock calculus and canonical
binary primitive-recursive comparison formula. It does not supply a
weak-base reversal or classify arbitrary subsystem restrictions.

To build the editable source (including its TikZ figures), run:

    latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex

The [release record](../RELEASE-CHECK.md) gives the independent kernel audit,
its scope and the separate status of the PA and Goucher clients.

# Graph Clocks for Finite-Order Arithmetic

[Read the PDF](graph-clocks-for-finite-order-arithmetic.pdf) · [LaTeX source](paper.tex) ·
[Research overview](../README.md) · [Proof guide](../PROOF.md) ·
[Lean replay](../core/README.md)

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
| Section 6 | [PA calibration argument](../pa-arrow-floor/CALIBRATION.md), [checked PA guard](../pa-proof-budget/README.md), [optional Goodstein client](../pa-e0-compat/README.md), and [Goucher compatibility](../published-bm4-book/README.md). The effective PA label construction and the converse PA derivations at fixed width are paper arguments. The BM4 package checks a normalization interface, not an identity of the calibration order types. |

The manuscript discusses the comparison convention explicitly. The
same-supremum result is for the supplied stock calculus and canonical
binary primitive-recursive comparison formula. It does not supply a
weak-base reversal or classify arbitrary subsystem restrictions.

To build the editable source, run:

    latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex

The [release record](../RELEASE-CHECK.md) gives the independent kernel audit,
its scope and the separate status of the PA and Goucher clients.

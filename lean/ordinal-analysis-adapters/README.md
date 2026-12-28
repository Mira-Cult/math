# Concrete ordinal-analysis capabilities

These **separate** packages instantiate the [theory-neutral contracts](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [comparison and proof contracts](../ordinal-analysis/OrdinalAnalysis/Spec.lean), and [rank calibration](../ordinal-analysis/OrdinalAnalysis/Calibration.lean). Build from the individual subdirectory with its own Lean 4.36.0 toolchain, using `lake build`. Do not treat the parent directory as one Lake package.

The table distinguishes exact witnesses (✓), scoped/conditional evidence (◐), and absent capabilities (—). A blank is not an impossibility theorem. Each row refers to the stated representation and source theory, not all possible analyses of that theory.

| Analysis | Order/WF | PR comparison | Source compile / proof family | Normalization | Rank calibration | Resource laws |
|---|---|---|---|---|---|---|
| PA conventional (direct [PAAnalysis](../pa-analysis/PAAnalysis.lean), not neutral adapter) | ◐ | — | ✓ | ✓ | — | ◐ |
| Buchholz (direct [BuchholzOrdinals](../buchholz-ordinals/BuchholzOrdinals.lean), licensed variants) | ◐ | — | ◐ | ◐ | — | ◐ |
| Graded clock machine | ✓ | ✓ | — | — | ◐ (machine rank ceilings) | — |
| Finite-order source calculus | — | — | ◐ (admission) | — | — | — |
| Guarded source and direct sequent | — | — | ✓ | ✓ (enriched target) | — | — |
| Local checked editor | — | — | ✓ (provided replacement) | — | — | — |
| Funded queue/wallet | ◐ (backed inputs) | — | — | — | — | ✓ |
| Local paid graph histories | ✓ | ✓ | — | — | — | ✓ |

Exact source locators:

- [graded-clocks-436](graded-clocks-436/OrdinalAnalysisAdapters436.lean): fixed-root accessibility `clockRoot`, literal rootless WF and linearity, typed exact PR comparator, checked finite and union source admission.
- [guarded-sequent-436](guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436.lean): actual `stockCompiler`, `directCompiler`, `admittedNormalization`, retaining original admission. This is cut-freeness in the enriched target, not arbitrary same-budget normalization in the original source proof syntax.
- [editor-436](editor-436/OrdinalAnalysisAdaptersEditor436.lean): checked source admission and caller-selected exact scoped edit; no automatic edit search or metered normalization.
- [accounting-436](accounting-436/OrdinalAnalysisAdaptersAccounting436.lean): actual backed queue accounting, exact spend, empty-credit result and duplicate permission prohibition.
- [paid-scripts-436](paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean): local paid receipt histories, strict mark descent, exact PR comparator and answer, and port law. This is not whole-program resource or source compiler calibration.

The finite-order theory calibration leaf is not part of this source release. The graded-clock row concerns the clock machine and its rank ceilings; it is not a theorem identifying the supremum of the provable well-orders of a theory.

The contracts deliberately separate Lean termination from primitive-recursive representation and from an object-theoretic weak-base proof. The latter is not attached merely by proving host-language well-foundedness.

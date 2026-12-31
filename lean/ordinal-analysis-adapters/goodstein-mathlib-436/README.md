# Goodstein descent, Hardy comparison and the PA ordinal notation

An optional Lean 4.36.0 / Mathlib v4.36.0 companion to the existing PA CNF
analysis. It verifies the actual hereditary Goodstein clock in Article 1,
Proposition 7.5 of [Ordinal Analysis of Finite-Order Arithmetic](../../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/01-methodology/manuscript.tex).
The numerical simulator is the existing
[`OrdinalAnalysisExamples.GoodsteinNumerics`](../../ordinal-analysis-examples/OrdinalAnalysisExamples/GoodsteinNumerics.lean);
the ordinal syntax, semantic value, comparator and fundamental sequences
come from [PAAnalysis](../../pa-analysis/PAAnalysis/Ordinal.lean) and the
[PA Mathlib adapter](../pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Interpretation.lean).
No duplicate simulator, ordinal syntax library, or unrelated proof system is
introduced. The coefficient-block view expands into the exact public PA
`RawE0` repeated-summand CNF.

```lean
import OrdinalAnalysisAdaptersGoodsteinMathlib436

#check OrdinalProperties.Goodstein.literalMarkerCertificate
#check OrdinalProperties.Goodstein.hardySandwich
#check OrdinalProperties.Goodstein.modelTowerWO
#check OrdinalProperties.CertifiedDiagonal.diagonalNotCertified
```

## Main checked results

| Module | Exact Lean endpoint(s) and proved content |
|---|---|
| [Blocks](OrdinalAnalysisAdaptersGoodsteinMathlib436/Blocks.lean), [Order](OrdinalAnalysisAdaptersGoodsteinMathlib436/Order.lean) | `BlockTerm.exactComparison`: ordinary comparison and numerical comparison agree for the same finite-base valid CNFs. |
| [Readout](OrdinalAnalysisAdaptersGoodsteinMathlib436/Readout.lean), [CNF](OrdinalAnalysisAdaptersGoodsteinMathlib436/CNF.lean) | `readoutCorrect`, `readoutHigher`, `preservation`, `readoutCNF`: actual hereditary arithmetic, changed-base evaluation, exact ordinary ordinal preservation, published syntax well-formedness. |
| [Termination](OrdinalAnalysisAdaptersGoodsteinMathlib436/Termination.lean), [Tower](OrdinalAnalysisAdaptersGoodsteinMathlib436/Tower.lean) | `strictRawStep`, `strictStep`, `terminates`, `uniqueFirstZero`, `markerBelowEpsilon`, `maximalMove`, `initialMarker`, `markerBound`: literal raw descent, true totality, exact first zero and tower bounds, and maximality of the actual next-base predecessor. |
| [Fundamental](OrdinalAnalysisAdaptersGoodsteinMathlib436/Fundamental.lean), [HardyLower](OrdinalAnalysisAdaptersGoodsteinMathlib436/HardyLower.lean) | `fundRepresented`, `fundamentalBelowMove`, `hardyLower`: the existing PA fundamental sequence fits the new base and the exact all-step Hardy lower length inequality. |
| [FundBound](OrdinalAnalysisAdaptersGoodsteinMathlib436/FundBound.lean), [HardyUpper](OrdinalAnalysisAdaptersGoodsteinMathlib436/HardyUpper.lean) | `boundedBelowFund`, `hardyUpper`, `hardySandwich`: the matching upper and lower bound, \(H_{\omega_{n+1}}(n+2)\le L(n)+n+2\le H_{\omega_{n+1}}(n+3)\). |
| [HardyCompare](OrdinalAnalysisAdaptersGoodsteinMathlib436/HardyCompare.lean) | `hardyBoundedStrict`, `hardyTowerLess`, `dominatesFromTowerBound`: exact bounded term/tower comparison and the implication from a separately supplied fixed Hardy classification bound to eventual domination. |
| [Depth](OrdinalAnalysisAdaptersGoodsteinMathlib436/Depth.lean), [Alphabet](OrdinalAnalysisAdaptersGoodsteinMathlib436/Alphabet.lean) | `depthExact`, `rawLexExact`, `alphabetSuccessor`, `actualAlphabet`: actual finite-depth PA alphabets, list comparison, and membership of every actual marker. |
| [MarkerPR](OrdinalAnalysisAdaptersGoodsteinMathlib436/MarkerPR.lean) | `literalMarkerCertificate`: an actual `PR 2` code producing the published PA marker encoding, with every output accepted by `validCode` and every positive move strict under `strictCode`. |
| [OmegaModel](OrdinalAnalysisAdaptersGoodsteinMathlib436/OmegaModel.lean) | `modelTowerWO`, `modelGoodstein`: the arithmetic-comprehension roster semantic theorem, using the actual PA alphabets and PR marker, not an assumed ambient well-ordering of the input relation. |
| [Generic omega-model list closure](../../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/OmegaLexClosure.lean) | `OmegaList.lexWO`: arithmetic graph/comprehension closure for coordinate extraction, finite least-drop paths and eventual coordinate values; proves the finite decreasing-list well-ordering closure in the specified roster. |
| [Generic certified program diagonal](../../arithmetic-coding-mathlib/ArithmeticCodingMathlib/CertifiedDiagonal.lean) | `CertifiedDiagonal.diagonalComputable`, `strictDomination`, `diagonalNotCertified`: actual universal program evaluation and finite proof/program square maximum-plus-one under the explicitly supplied verifier soundness. |

The Hardy convention used here increments the numerical argument at both
successors and limits. The public PA raw fundamental sequence at index
`x-1` has coefficient `x` for positive `x`. This matches the convention
in [Fernández-Duque and Weiermann, *A Walk with Goodstein*](https://doi.org/10.1017/bsl.2024.1),
Definitions 7.1 and 7.4. The two exact length inequalities are proved here,
not supplied as assumptions from that paper.

## Scope

This is a mathematical and numerical verification of the literal clock,
its ordinary ordinal proof, its Hardy comparison, semantic omega-model
closure, and the conditional certified-program diagonal. The source-theory
classification of provably total functions in induction fragments, ACA₀
conservation over PA, Kreisel invariance, and the literal coded-satisfaction
object-theory derivation for the model argument are not formalized by
this package. In particular, `literalMarkerCertificate` is an actual PR
code and a host-checked numerical theorem, not an object-PRA derivation.
The two generic modules are independently importable from their neutral
packages, without importing the Goodstein or PA adapter.

## Verification

The toolchain and Mathlib revision are pinned in `lean-toolchain` and
`lake-manifest.json`. From this directory, build the package and run the
explicit endpoint driver:

```sh
lake build
lake env lean --trust=0 -DwarningAsError=true -DElab.async=false Verification.lean
```

[`verify.sh`](verify.sh) runs both. The release receipt records the exact
public dependency source pin and strict modular replay; see the JSON
files under `verification/`.

## Capability instances

Import [Capabilities.lean](OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean)
directly for the literal Goodstein application profile. It proves that the
actual positive run steps are accessible, that every assigned PA CNF is
legal, and that every such step strictly descends in the published ε₀ order.
Its `Provides` dictionary was independently checked with trust zero.
This is an application component, not a claim about arbitrary PA proof
reductions.

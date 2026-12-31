# Individually named ordinal-analysis capabilities

**219 individually listed contracts.** The names below are relative to the common Lean prefix `OrdinalAnalysis.Capability.`; e.g. `Notation.FundamentalSequence` means the actual symbol `OrdinalAnalysis.Capability.Notation.FundamentalSequence`. The headings are navigational, not composite yes/no contracts.

[✓](#scopes-and-parameters) = exact Lean witness at the linked declaration (either a law/proof or a typed data witness, as specified by its capability). [●](#scopes-and-parameters) = paper-level or directly matching mathematical/source evidence at the stated scope, not a new adapter. — = not assessed or not populated; it is **not** an unsolved-problem mark. N/A = no such protocol has been fixed. Generic projection lemmas and toy examples are not theory instances.

**[Complete capability guide](CAPABILITY_GUIDE.md):** purpose, exact parameters and Lean definitions for every individually named contract.

See [the mathematical / implementation / protocol classification](CAPABILITY_CATEGORIES.md), [proved capability obstructions](OBSTRUCTIONS.md) for requirements that are impossible at specified parameters, and [coverage assessment](COVERAGE_ASSESSMENT.md) for parameter-dependent estimates. Neither is a primary checkmark.

## Normalized profile comparison

Jump to any domain: [Derivation](#derivation) · [Justification](#justification) · [Notation](#notation) · [Reduction](#reduction) · [Calibration](#calibration) · [Realization](#realization) · [Strategy](#strategy) · [Operator](#operator) · [Resource](#resource) · [Strength](#strength)

### Derivation

34 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Derivation.CheckerAccepts](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L135) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L31) | — | — | — | — | — | — | — | — | — |
| [Derivation.CheckerExact](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L141) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L37) | — | — | — | — | — | — | — | — | — |
| [Derivation.CheckerHostSound](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L150) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L52) | — | — | — | — | — | — | — | — | — |
| [Derivation.CheckerRecognizes](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L138) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L34) | — | — | — | — | — | — | — | — | — |
| [Derivation.ClosedFormulaMeaning](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L181) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L71) | — | — | — | — | — | — | — | — | — |
| [Derivation.ClosedTranslation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L240) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.DerivationReification](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L167) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.DerivationSound](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L147) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L40) | — | — | — | — | — | — | — | — | — |
| [Derivation.FixedModelSoundness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L199) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L79) | — | — | — | — | — | — | — | — | — |
| [Derivation.FormulaSemanticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L279) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.FormulaSemanticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L284) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.FragmentConservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L252) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.HostCompleteness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L155) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L46) | — | — | — | — | — | — | — | — | — |
| [Derivation.HostReification](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L161) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L59) | — | — | — | — | — | — | — | — | — |
| [Derivation.ImplicitObjectCompleteness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L83) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.ImplicitObjectSoundness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L80) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L62) | — | — | — | — | — | — | — | — | — |
| [Derivation.JudgmentSemanticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L269) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.JudgmentSemanticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L274) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.LiteralObjectDerivation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L77) | — | — | — | — | — | — | — | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean#L85) |
| [Derivation.LiteralProof](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L45) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.LiteralProofExists](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L224) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L55) | — | — | — | — | — | — | — | — | — |
| [Derivation.MaterializationComplete](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L91) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L49) | — | — | — | — | — | — | — | — | — |
| [Derivation.MaterializationSound](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L88) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L43) | — | — | — | — | — | — | — | — | — |
| [Derivation.ObjectProof](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L18) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.ProofExistence](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L15) | [✓](pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean#L17) / [✓ bounded cuts](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/CutElimination.lean#L42) | — | — | — | — | — | [✓ embed](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L33) / [✓ cut-free](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L43) / [✓ collapse](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/CutElimination.lean#L65) | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/laver-436/LaverOrdinalAnalysisAdapter.lean#L41) | — |
| [Derivation.ProofFamily](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L21) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.ProofTransformation](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L12) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SemanticCompleteness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L193) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SemanticSoundness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L189) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L75) | — | — | — | — | — | — | — | — | — |
| [Derivation.SourceAdmissionExact](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L23) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L244) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticProofTranslation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L256) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L247) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.UniformProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L12) | — | — | — | — | — | — | — | — | — | — |

### Justification

12 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Justification.BaseImplication](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L40) | — | — | — | — | — | — | — | — | — | — |
| [Justification.BaseProof](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L36) | — | — | — | — | — | — | — | — | — | — |
| [Justification.FormulaMeaning](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L31) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ImplicationSemantics](../ordinal-analysis/OrdinalAnalysis/Capability/Justification.lean#L18) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ImplicitRelativeWF](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L109) | — | — | — | — | — | — | — | — | — | — |
| [Justification.LiteralArithmeticDescent](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L99) | — | — | — | — | — | — | — | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44) | [● raw clock-native](PAPER_EVIDENCE.md#raw-clock-native-pra) |
| [Justification.ObjectCheckerSound](../ordinal-analysis/OrdinalAnalysis/Capability/Justification.lean#L12) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ObjectDilatorPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L156) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ObjectRelativeWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L47) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ObjectWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L56) | — | — | — | — | — | — | — | — | — | — |
| [Justification.RelativeWellFoundedness](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L10) | — | — | — | — | — | — | — | — | — | — |
| [Justification.UniformTheoryHierarchy](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L224) | — | — | — | — | — | — | — | — | — | — |

### Notation

26 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Notation.CofinalEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L19) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L122) | — |
| [Notation.ComparisonCheckExact](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L30) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L20) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L18) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L18) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L20) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L27) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L25) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L18) | [✓](laver-436/MarkerCapabilities.lean#L23) | — |
| [Notation.ComparisonPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L68) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L134) | — |
| [Notation.ComparisonReflected](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L74) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L140) | — |
| [Notation.FundamentalBelow](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L86) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L239) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L255) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L257) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L244) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L46) | [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L163) | — | — | — | — |
| [Notation.FundamentalCofinal](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L98) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L239) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L255) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L257) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L244) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L46) | [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L163) | — | — | — | — |
| [Notation.FundamentalIncreasing](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L92) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L239) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L255) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L257) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L244) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L46) | [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L163) | — | — | — | — |
| [Notation.FundamentalSequence](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L40) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L239) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L255) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L257) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L244) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L46) | [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L163) | — | — | — | — |
| [Notation.HostEmbeddingExists](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L50) | — | — | — | — | — | — | — | — | — | — |
| [Notation.InitialSegmentExhaustion](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L189) | — | — | — | — | [✓](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L65) | — | — | — | — | [● aggregate](PAPER_EVIDENCE.md#aggregate-operator-closure) |
| [Notation.IntrinsicOperatorGeneration](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L165) | — | — | — | — | — | — | — | — | — | — |
| [Notation.AggregateOperatorGeneration](../ordinal-analysis/OrdinalAnalysis/Aggregate.lean#L424) | — | — | — | — | — | — | — | — | — | [● aggregate](PAPER_EVIDENCE.md#aggregate-operator-closure) |
| [Notation.LegalCheckExact](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L24) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L20) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L18) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L18) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L20) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L27) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L21) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L15) | [✓](laver-436/MarkerCapabilities.lean#L19) | — |
| [Notation.MapCofinal](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L80) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L146) | — |
| [Notation.MapInjective](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L62) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L130) | — |
| [Notation.NotationOperation](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L51) | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | — | — | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L95) / [✓ succ](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L49) | — | — | — | — | — |
| [Notation.NotationOperationDomain](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L104) | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | — | — | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L95) / [✓ succ](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L49) | — | — | — | — | — |
| [Notation.NotationOperationValue](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L108) | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | — | — | [✓ +](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L79) / [✓ ω^](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L90) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L95) / [✓ succ](veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean#L49) | — | — | — | — | — |
| [Notation.OrderComparable](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L45) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L17) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L41) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L27) | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L88) | [✓ fixed marker](collapse-436/CollapseMarkerCapabilities.lean#L15) |
| [Notation.OrderEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L22) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L162) | — |
| [Notation.OrderIrreflexive](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L36) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L17) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L33) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L30) | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L80) | [✓ fixed marker](collapse-436/CollapseMarkerCapabilities.lean#L15) |
| [Notation.OrderIsomorphism](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L101) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L102) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L110) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L114) | [✓ CNF](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean#L106) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L42) | [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L97) | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L72) | [✓ fixed marker](collapse-436/CollapseMarkerCapabilities.lean#L18) / [✓ raw/host](collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/VerifiedCollapseNotation.lean#L16) |
| [Notation.OrderTransitive](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L39) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L17) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L37) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L24) | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L84) | [✓ fixed marker](collapse-436/CollapseMarkerCapabilities.lean#L15) |
| [Notation.StrictEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L16) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L119) | — |
| [Notation.SymbolicComparison](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L105) | — | — | — | — | — | — | — | — | — | — |
| [Notation.WellFoundedSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L13) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L27) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L28) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean#L17) | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L29) | [✓ reduction](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/CutElimination.lean#L27) | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean#L34) | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/laver-436/LaverOrdinalAnalysisAdapter.lean#L18) | [✓ fixed marker](collapse-436/CollapseMarkerCapabilities.lean#L15) |

### Reduction

62 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Reduction.ActualSourceEdit](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L175) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.CompiledEntry](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L40) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.CompiledTyping](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L34) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.CompilerExactDomain](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L22) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.CompilerOutputSound](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L28) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ConsumptionMonotone](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L101) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ContradictionAdmission](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L163) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ContradictionCannotFinish](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L133) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.DescentLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L307) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L151) | — |
| [Reduction.DescentSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L14) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L98) | — |
| [Reduction.DescentStrict](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L311) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L156) | — |
| [Reduction.DriverInitialization](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L214) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.DriverProgress](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L220) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.EditJudgmentPreservation](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L181) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.EditScope](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L169) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.EveryLegalReply](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L107) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.EveryOwedEdit](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L196) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FamilyAllStatesWF](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L271) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FamilyIncludesSourceSteps](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L283) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FamilyLaunchLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L277) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FamilyMoveClosed](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L265) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FamilyRootLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L259) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FragmentPreservingCompilation](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L61) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.HostDescentLabelExists](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L75) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.InitialInvariant](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L139) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.InitialValidity](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L145) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.InvariantPreservation](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L151) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.LimitChildDecreases](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L238) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Reduction.LimitChildRealized](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L232) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Reduction.LimitChildrenCofinal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L251) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Reduction.LimitChildrenIncreasing](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L244) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Reduction.LimitReplyLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L226) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Reduction.NonemptyEditHistory](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L188) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.PolicyDriverRetention](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L98) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.PolicyQuietRetention](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L69) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.PolicyReplyRetention](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L91) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.QuoteLegality](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L202) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ReplyAtWaitingPort](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L66) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ReplyConsumption](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L94) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ReplyFreshness](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L87) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ReplyLegality](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L80) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ReplyOwnership](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L73) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionLegalSubset](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L295) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionSameRoot](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L289) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionStepSubset](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L301) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RootedAccessibility](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L17) | — | — | — | — | — | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L93) | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean#L12) | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L105) | — |
| [Reduction.RuntimeCorrespondence](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L46) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RuntimeProgress](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L114) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceAdmissionPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L40) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceAdmissionReflected](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L44) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceContradictionPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L57) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceInferenceCommutes](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L49) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceJudgmentInjective](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L53) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceNormalizationReflected](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L85) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceTerminalLift](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L78) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.StepSimulationComplete](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L59) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.StepSimulationForward](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L52) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.StrictMachineDescent](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L208) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalJudgmentPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L127) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalNormalization](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L121) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalZero](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L20) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.ValidityPreservation](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L157) | — | — | — | — | — | — | — | — | — | — |

### Calibration

15 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Calibration.CalibratedStrictMap](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L28) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.CalibratedUpperBound](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L22) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.CofinalAttainment](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L40) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.CutExhaustion](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L20) | — | — | — | — | — | — | — | [✓ reader host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L52) / [✓ union host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L95) | — | [● orbit](PAPER_EVIDENCE.md#orbit-selector) |
| [Calibration.ExactRankMap](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L69) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L33) | — |
| [Calibration.ExactRankSelector](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L90) | — | — | — | — | — | — | — | [✓ reader host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L51) / [✓ union host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L94) | — | [● orbit](PAPER_EVIDENCE.md#orbit-selector) |
| [Calibration.NoLargerAttainment](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L34) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.PointwiseRankLower](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L50) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L114) | — |
| [Calibration.PointwiseRankUpper](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L46) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L109) | — |
| [Calibration.RankEquivalence](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L17) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.RankRecursion](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L62) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L14) | — |
| [Calibration.RestrictionBenchmark](../ordinal-analysis/OrdinalAnalysis/Families.lean#L95) | — | — | — | — | — | — | — | — | — | — |
| [Calibration.SupremumCalibration](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L14) | [●](https://doi.org/10.1007/978-3-642-66473-1) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | — | [✓ reader](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L32) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L38) | [✓ visible](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L35) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L41) / [✓ physical](laver-ordinal-436/PhysicalChartCapabilities.lean#L44) / [✓ physical union](laver-ordinal-436/PhysicalChartCapabilities.lean#L48) | [●](PAPER_EVIDENCE.md#finite-order-calibration) |
| [Calibration.SupremumLeast](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L68) | [●](https://doi.org/10.1007/978-3-642-66473-1) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | — | [✓ reader](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L51) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L63) | [✓ visible](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L54) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L66) / [✓ physical](laver-ordinal-436/PhysicalChartCapabilities.lean#L56) / [✓ physical union](laver-ordinal-436/PhysicalChartCapabilities.lean#L64) | [●](PAPER_EVIDENCE.md#finite-order-calibration) |
| [Calibration.SupremumUpperBound](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L64) | [●](https://doi.org/10.1007/978-3-642-66473-1) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | [●](https://doi.org/10.1017/CBO9780511581007) | — | [✓ reader](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L45) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L57) | [✓ visible](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L48) / [✓ union](laver-ordinal-436/NativeGradeCalibrationCapabilities.lean#L60) / [✓ physical](laver-ordinal-436/PhysicalChartCapabilities.lean#L52) / [✓ physical union](laver-ordinal-436/PhysicalChartCapabilities.lean#L60) | [●](PAPER_EVIDENCE.md#finite-order-calibration) |

### Realization

40 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Realization.AritySpec](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L19) | — | — | — | — | — | — | — | — | — | — |
| [Realization.CodecCanonical](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L33) | — | — | — | — | — | — | — | — | — | — |
| [Realization.CodecRoundTrip](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L27) | — | — | — | — | — | — | — | — | — | — |
| [Realization.ComputationDeterministic](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L19) | — | — | — | — | — | — | — | — | — | — |
| [Realization.EffectiveDescentLabel](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L81) | — | — | — | — | — | — | — | — | — | — |
| [Realization.EffectiveEmbedding](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L56) | — | — | — | — | — | — | — | — | — | — |
| [Realization.FormulaCodec](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L206) | — | — | — | — | — | — | — | — | — | — |
| [Realization.FunctionRealization](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L13) | — | — | — | — | — | — | — | — | — | — |
| [Realization.GraphFunctionRealization](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L25) | — | — | — | — | — | — | — | — | — | — |
| [Realization.JudgmentCodec](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L205) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L43) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericProofTranslation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L262) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericReification](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L173) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalCompare](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L82) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalCompareMeaning](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L88) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalComparison](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L45) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalCompile](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L52) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalDescentLabel](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L87) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalEmbedding](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L64) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalInit](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L58) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalLegality](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L39) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalMachineTranslation](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L103) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalQuote](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L76) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalUpdate](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L70) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalView](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L64) | — | — | — | — | — | — | — | — | — | — |
| [Realization.PairDecoding](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L57) | — | — | — | — | — | — | — | — | — | — |
| [Realization.PredicateRealization](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L16) | — | — | — | — | — | — | — | — | — | — |
| [Realization.PrimitiveFunction](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L25) | — | — | — | — | — | — | — | — | — | — |
| [Realization.PrimitivePredicate](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L22) | — | — | — | — | — | — | — | — | — | — |
| [Realization.ProofCodec](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L204) | — | — | — | — | — | — | — | — | — | — |
| [Realization.ProofDecoderRealization](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L220) | — | — | — | — | — | — | — | — | — | — |
| [Realization.ProofEncoderRealization](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L216) | — | — | — | — | — | — | — | — | — | — |
| [Realization.RawArithmeticDecision](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L65) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L63) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L60) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L60) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L63) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Effective.lean#L36) | [✓ Buchholz cut](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteCuts.lean#L83) / [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L40) | — | [✓ histories](graded-clocks-436/OrdinalAnalysisAdapters436/VerifiedClockNotation.lean#L61) / [✓ padded](graded-clocks-436/OrdinalAnalysisAdapters436/VerifiedClockNotation.lean#L86) / [✓ reader names](laver-charts-436/NativeRankNameNotation.lean#L59) / [✓ union names](laver-charts-436/NativeRankNameNotation.lean#L65) | [✓ fixed chart](laver-charts-436/NativeLaverEffectiveNotation.lean#L36) | [✓ raw/host](collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/ClockNativeArithmeticDecision.lean#L43) |
| [Realization.RawFunctionRealization](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L25) | — | — | — | — | — | — | — | — | — | — |
| [Realization.RawNumericalDescentLabel](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L93) | — | — | — | — | — | — | — | — | — | — |
| [Realization.RawNumericalEmbedding](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L70) | — | — | — | — | — | — | — | — | — | — |
| [Realization.RawProofCheck](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L230) | — | — | — | — | — | — | — | — | — | — |
| [Realization.TypedComparisonProgram](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L102) | — | — | — | — | — | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L90) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L33) | [✓](laver-436/MarkerCapabilities.lean#L58) | — |
| [Realization.TypedLegalityProgram](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L96) | — | — | — | — | — | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L88) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L32) | [✓](laver-436/MarkerCapabilities.lean#L56) | — |
| [Realization.TypedNumericalRealization](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L35) | — | — | — | — | — | — | — | — | — | — |

### Strategy

8 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Strategy.AllCorrectStrategyTreesWF](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L28) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.ExactStrategyRankRecursion](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L34) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.RestrictedStrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L50) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.StrategyAnswersCorrectly](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L13) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.StrategyLowerBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L40) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L56) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyRanks](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L48) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyTerminates](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L10) | — | — | — | — | — | — | — | — | — | — |

### Operator

15 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Operator.DilatorSpec](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L64) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L15) |
| [Operator.FiniteSupport](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L47) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L9) |
| [Operator.FunctorEmbedding](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L69) | — | — | — | — | — | — | — | — | — | — |
| [Operator.HigherFiniteSupport](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L129) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L32) |
| [Operator.HigherOperatorCompositionLaw](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L44) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L49) |
| [Operator.HigherOperatorIdentityLaw](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L38) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L46) |
| [Operator.HigherSupportExactRange](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L73) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L41) |
| [Operator.HigherSupportNatural](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L58) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L36) |
| [Operator.HigherWellOrderPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L150) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L52) |
| [Operator.NaturalFunctorEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L51) | — | — | — | — | — | — | — | — | — | — |
| [Operator.OperatorCompositionLaw](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L31) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L29) |
| [Operator.OperatorIdentityLaw](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L25) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L26) |
| [Operator.OperatorSupportExactRange](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L18) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L22) |
| [Operator.OperatorSupportNatural](../ordinal-analysis/OrdinalAnalysis/Capability/Operator.lean#L11) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L18) |
| [Operator.WellOrderPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L58) | — | — | — | — | — | — | — | — | — | [✓](collapse-436/OperatorCapabilities.lean#L12) |

### Resource

5 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Resource.HistoryCostAttained](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L30) | — | — | — | — | — | — | — | — | — | — |
| [Resource.HistoryCostUpper](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L24) | — | — | — | — | — | — | — | — | — | — |
| [Resource.StaticWidth](../ordinal-analysis/OrdinalAnalysis/Families.lean#L45) | — | — | — | — | — | — | — | [●](PAPER_EVIDENCE.md#finite-order-calibration) | — | — |
| [Resource.TraceCostAttained](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L18) | — | — | — | — | — | — | — | — | — | — |
| [Resource.TraceCostUpper](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L12) | — | — | — | — | — | — | — | — | — | — |

### Strength

2 independent IDs in this domain.

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Strength.IndependenceSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L14) | — | — | — | — | — | — | — | — | — | — |
| [Strength.WitnessBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L11) | [✓](pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean#L33) | — | — | — | — | — | [✓](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L62) | — | — | — |

## Cross-cutting reading-strategy evidence

Article 5 characterizes the intrinsic information cost of finding a failure of descent in a well-order. It is not a fourth ordinal-analysis profile. The following results concern the independently specified reading problem; they are not credited to the three finite-order analyses until a corresponding transfer or exact instance has been proved. Checkmarks below are actual ordinary ordinal rank and optimality instances on arbitrary infinite numerical well-orders, for finite-batch requests and the singleton-query subfamily. The oracle-relative effective-subfamily theorem is still separately scoped.

| Capability ID | Mathematical evidence |
|---|---|
| [Calibration.SupremumCalibration](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L14) | [●](PAPER_EVIDENCE.md#reading-strategies) |
| [Calibration.SupremumLeast](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L68) | [●](PAPER_EVIDENCE.md#reading-strategies) |
| [Calibration.SupremumUpperBound](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L64) | [●](PAPER_EVIDENCE.md#reading-strategies) |
| [Strategy.AllCorrectStrategyTreesWF](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L28) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingRanks.lean#L268) |
| [Strategy.ExactStrategyRankRecursion](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L34) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingRanks.lean#L295) |
| [Strategy.RestrictedStrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L50) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/SingleRanks.lean#L162) / [✓ ω+1, X](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/EffectiveOptimality.lean#L120) / [✓ proof output](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ProofOutputRanks.lean#L98) |
| [Strategy.StrategyAnswersCorrectly](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L13) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingCapabilities.lean#L20) |
| [Strategy.StrategyLowerBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L40) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingCapabilities.lean#L8) |
| [Strategy.StrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L56) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingRanks.lean#L539) / [✓ proof output](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ProofOutputRanks.lean#L69) |
| [Strategy.StrategyRanks](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L48) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingRanks.lean#L305) / [✓ proof output](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ProofOutputRanks.lean#L42) |
| [Strategy.StrategyTerminates](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L10) | [✓](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingCapabilities.lean#L14) |

## Checked component profiles

These are deliberately separate from the full finite-order analyses. The simple aggregate is a genuine simply typed semantic operator grammar with joins and iterated Orbit (host order embeddings and entire stage-union WF), not the full impredicative grammar. E.g. a checked guarded cut-free compiler does not on its own establish all-runtime reduction, arbitrary optimality, or literal PRA descent.

| Capability ID | Stock source admission | Guarded target | Caller-selected editor | Funded wallet | Paid script/dial | Native chart | Goodstein run | Simple aggregate |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [Derivation.CheckerAccepts](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L135) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L80) | — | — | — | — | — | — | — |
| [Derivation.CheckerRecognizes](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L138) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L83) | — | — | — | — | — | — | — |
| [Derivation.ObjectProof](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L18) | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/graded-clocks-436/OrdinalAnalysisAdapters436/ArithmeticSource.lean#L18) | — | — | — | — | — | — | — |
| [Derivation.ProofTransformation](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L12) | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436/Guarded.lean#L28) | — | — | — | — | — | — |
| [Notation.ComparisonCheckExact](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L30) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L185) | — | — | — |
| [Notation.InitialSegmentExhaustion](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L189) | — | — | — | — | — | — | — | [✓](aggregate-436/OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean#L40) |
| [Notation.AggregateOperatorGeneration](../ordinal-analysis/OrdinalAnalysis/Aggregate.lean#L424) | — | — | — | — | — | — | — | [✓](aggregate-436/OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean#L34) |
| [Notation.LegalCheckExact](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L24) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L182) | — | — | — |
| [Notation.OrderIrreflexive](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L36) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L188) | — | — | — |
| [Notation.WellFoundedSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L13) | — | — | — | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean#L20) | — | — | [✓](aggregate-436/OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean#L37) |
| [Reduction.CompilerExactDomain](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L22) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L97) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L155) | — | — | — | — | — |
| [Reduction.CompilerOutputSound](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L28) | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L102) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L160) | — | — | — | — | — |
| [Reduction.DescentLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L307) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L193) | — | [✓](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean#L23) | — |
| [Reduction.DescentSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L14) | — | — | — | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean#L76) | — | [✓](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean#L44) | — |
| [Reduction.DescentStrict](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L311) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L197) | — | [✓](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean#L26) | — |
| [Reduction.RootedAccessibility](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L17) | — | — | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/accounting-436/OrdinalAnalysisAdaptersAccounting436.lean#L41) | — | — | [✓](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean#L38) | — |
| [Calibration.CutExhaustion](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L20) | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L41) | — | — |
| [Realization.TypedComparisonProgram](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L102) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L191) | — | — | — |
| [Realization.TypedLegalityProgram](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L96) | — | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L190) | — | — | — |
| [Resource.HistoryCostUpper](../ordinal-analysis/OrdinalAnalysis/Capability/Resource.lean#L24) | — | — | — | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L174) | — | — | — | — |

## Operational dictionaries (opt-in)

The capability itself is a Lean type, not a string or a lookup result. Some capability witnesses supply algorithms or other data; some supply only propositions. The thin [Adapters API](../ordinal-analysis/OrdinalAnalysis/Adapters.lean) uses an explicitly selected, dependent profile and a local typeclass dictionary. The entries below link actual dictionaries and their operation checks; they are not extra capability IDs or global instances.

| Operation | Selected concrete profile | Actual dictionary | Checked invocation |
|---|---|---|---|
| compare | graded-clock literal rootless numeric order | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L51) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L65) (explicit and local-instance calls both evaluated) |
| compile | guarded signed cut-free source compiler | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L118) | [✓](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean#L125) (explicit and local-instance calls both evaluated) |
| fundamental | PA / ACA₀ CNF, RCA₀ / WKL₀ cuts, conventional Buchholz finite-index union | [✓](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean#L239) / [✓](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L163) | checked dictionaries |
| translate | no concrete calculus translation dictionary registered through this façade yet | — | typed input contract available |
| produceProof | no concrete uniform proof family registered through this façade yet | — | requires data, not proof existence |
| selectExact | fixed-grade and union native typed reader names | [✓ reader host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L51) / [✓ union host](laver-ordinal-436/NativeRankSelectorCapabilities.lean#L94) | executable Lean term selection, host rank dictionary |

The [source-transport mechanism](../ordinal-analysis/TRANSPORT.md) reuses actual machine operations and laws along a supplied source translation and an explicitly retained runtime policy. Eleven new individually listed transport assumptions are unscored for actual theories until a concrete bridge is installed. The checked examples are toy profiles, not PA or higher-order arithmetic witnesses.

The evaluated rootless numeric comparison has a proved equivalence to the pre-existing mathematical relation; compile uses the admitted proof of 0=0 at source ceiling 2. A Lean Type-valued dictionary can still be noncomputable: the existing clock typedLegal and typedCompare are noncomputable records witnessing actual typed-program data and its laws, not the separately executable rootlessDictionary above. These executions test the actual selected algorithms; they do not automatically confer PR syntax, raw-code correctness, or weak-base proof materialization.


## Scopes and parameters

- **Theory/profile.** PA means the ordinary classical first-order theory and conventional ε₀ analysis; the five subsystem ordinals are the usual standard reverse-mathematical conventions, not full induction variants. The ✓ Hilbert cells refer to the existing classical PA object calculus and actual finite certificate checker (semantic soundness for the standard arithmetic model under every valuation; host proof reification uses choice, not a PR printer). The qualified ✓ CNF cells are actual primitive-recursive classical CNF notation contracts for PA, ACA₀, RCA₀ and WKL₀, not object-theory calibration theorems. The ✓ Veblen cells concern the exact Γ₀ finite Veblen normal forms with literal PR legality/comparison, PR fundamental sequences and stage tower, and verified initial exhaustion; not ATR₀ object derivability. The qualified ✓ Buchholz cells check the actual finite conventional cuts and their finite-index countable union; these do not prove the exact semantic ψ₀(Ωω) identification or the full Π¹₁-CA₀ calibration. The Π¹₁-CA+BI column is the distinct literal Hilbert calculus with bar induction and textbook Buchholz licensed infinitary reductions: the reduction well-foundedness mark concerns the actual T₀ reduction relation, not a linear notation order; proof existence and witness bounds are actual source-theory results, not a blanket Π¹₁-CA₀ calibration. The qualified ✓ PF host cells concern the actual parameter-free reader of Article 6 (ambient WF and exact literal PR numerical presentation), not a checked object-Π¹₁-CA₀ ordinal calibration or object-theory derivation. Zₖ means the stated full finite-order arithmetic with k≥2 and its finite-proof union; the three columns distinguish the graded clock, native Laver quotient, and derived collapsing notation. The physical chart calibration checks the actual finite-width and union ranks using the established fair source/reader spectrum, separately from the independent visible chart calibration. The independent well-ordering demand game is recorded separately as cross-cutting capability evidence.
- **Weak base.** For comparable numerical descent, proof-checking, and consistency reduction the default object base is first-order **PRA**, with exact arities/codes, source acceptance, literal numeric comparator and quantified/free-variable convention fixed. A checked result relative to ZFC, ACA₀, or another base is a differently parameterized instance; it is not credited as PRA. The library itself is fully parameterized by the chosen base and formula/checker. A first-order PRA reduction statement on numbers is not a direct second-order assertion WO(D) about all set-coded descents. For WO or a relative well-ordering principle, record the actual expressive object theory (e.g. RCA₀), formula and interpretation in a separate qualified profile. No new object-WF claim is scored simply because the library now expresses it. The literal arithmetic descent paper/source marks link the existing exact PRA Derives plain [] contradiction-trajectory statements for the original seed recoder and intrinsic graph marker. The collapsing notation has literal object derivability of the continuing-step raw-source/reply-prefix descent monitor (stopped branches pass) and separate [closed-source guard legality](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRASemanticProtocol.lean#L85), and a separate paper derivation of LiteralArithmeticDescent for the raw clock-native syntax (not typed-cost or computation-record padding). These are Prop-valued object derivability results, not newly instantiated materialized ObjectProof records, nonstopping proofs or direct WO proofs.
- **Presentation.** The Clock order/comparison checks refer to the valid-history subdomain of the public rootless order. Its rooted accessibility is not automatically AllLegalFamily; its typed PR syntax comparator is not automatically RawArithmeticDecision on malformed pair codes. Laver intrinsicWF refers to a fixed good carrier/local staircase, typedProofExistence to admitted typed roots; neither is a literal executable printer of all source proofs. The older Laver arithmetic bridge has existing public source but was not freshly replayed in this pass. The new concrete Laver rank recursion, rank map and chart history isomorphism are kernel-checked for actual good charts and their compiled fair source histories (ordinary Mathlib ordinal interpretation, host-level isomorphism). The exact class-order and descent dictionaries use the actual actors and their intrinsic quotient; the history-embedding instances are host-level and cofinal in a fixed compiled quotient, not a grade-wide cofinality or effective algorithm. The numerical legality/comparison instances use the existing literal marker-address PR syntax on each given interface and root. The fixed-quotient cut-exhaustion check is a component only, not a claim about the sparse designated-root spectrum. The collapsing column is a distinct notation calibration, not an asserted independent proof-theory construction. Its checked operator dictionaries refer to the actual clock-native decorated history operator at each finite grade and its second-type orbit; the higher finite support laws are parameterized on the predilator admission family. No claim on unsupported input functors, object-theoretical preservation, or all pure action syntax follows from these marks.
- **Scope of paper marks.** The standard ordinals follow the conventional literature (Simpson, chapter IX; Schütte); upper and least-upper-bound clauses are the two halves of the exact supremum statement. The finite-order calibration marks point to the precise combined paper theorems. The reading results for all deterministic finite-batch strategies are checked neutral StrategyRanks and StrategyOptimality instances, with exact ordinal minimum and earliest-failure output. The singleton-query minimum and the oracle-relative effective-subfamily dichotomy have checked RestrictedStrategyOptimality witnesses at their separate scopes. No novel result is inferred from an empty cell.
- **Data vs evidence.** Calculus/JudgmentPresentation/CalculusSemantics/NamedBase/ComputationPresentation/Order/Target/RuleFamily/NumericABI identify theory, syntax, judgment, semantics, numeric model, or rule-family data. They do not by themselves earn a theorem checkmark. Registry.Profile and ProfileEntry group witnesses for one fixed target. HostCompleteness concerns an independently specified host derivability predicate; SemanticCompleteness concerns quantified semantic validity; neither is assumed without an actual proof. LiteralObjectDerivation is the specified object derivability proposition; LiteralProofExists asserts existence of separately checked proof data. HostReification may use noncomputable choice, DerivationReification takes actual host evidence data, and NumericReification describes a checked code in a fixed numerical ABI. Those are different rows.
- **Restricted strategy optimality.** This contract keeps the same independently specified query-tree rank, but quantifies only over correct strategies with a witness in the supplied realization family; the chosen strategy carries its own witness. The checkmark is the exact singleton-query family; the qualified ✓ ω+1, X mark is a separate kernel-checked theorem for computable copies of omega+1 under an auxiliary oracle X, not a calibration for all theories. It characterizes the batch minimum as 2 exactly when X computes a finite-position upper bound, otherwise omega; individual minimum is omega. The unrestricted host family True recovers the ordinary optimum. No extra ID is created for PR or oracle computability.
- **Exact rank selection.** CutExhaustion is an existential spectrum claim and CofinalAttainment a cofinal lower bound. ExactRankSelector supplies an actual typed selection map with independently specified name and program rank maps, equivalence, and a parameterized realization evidence family. Host data (possibly noncomputable), exact code in a deterministic recursive-machine ComputationPresentation, typed numerical ABI (PR only when the ABI is established as PR), and a numerical code with checked object proof are examples of that family, not different selector IDs. A source/output subtype may delimit the legal/admitted domain. Only a concrete interpreted syntax and computation law warrant an effective claim; host data or a freely chosen relation called an evaluator do not. A sparse name domain proves neither spectral exhaustion nor cofinality. The ✓ reader host and ✓ union host marks refer to exact selected-query source ranks with fixed-grade and union PR numerical name comparators, and an executable Lean selector; the registered realization backend is host. The ● orbit mark refers to ordinary scalar values of pure Orbit expressions without G. Neither selector is claimed PR, and the clock column does not assert selection of arbitrary physical history ranks. The native Laver designated-root spectrum is sparse (2 and positive powers of omega), so it does not receive an unrestricted cut-exhaustion mark.
- **Cross-representation comparison.** A scalar rank equality or exact cofinal supremum does not construct an embedding of presentations or decreasing labels. HostEmbeddingExists and HostDescentLabelExists do not supply effective algorithms. EffectiveEmbedding and EffectiveDescentLabel require a fixed deterministic recursive machine semantics with a concrete program index; NumericalEmbedding and NumericalDescentLabel require the chosen total numerical syntax (e.g. PR) with exact denotation. Strictness of the underlying map is an independently supplied witness. Raw numerical versions require correctness on malformed inputs as well.
- **Structural benchmark vs proof listing.** StructuralRestriction and RestrictionBenchmark certify specified subrules and benchmark ranks, not a Boolean claim of naturalness. The generic checked boundedListingCalibration (Examples.lean) demonstrates why a finite proof listing can still satisfy bare exact supremum calibration. No analysis is marked as 'not a proof searcher' from these properties alone. IntrinsicOperatorGeneration, InitialSegmentExhaustion and UniformTheoryHierarchy express the stronger autonomous-notation objective. See [the precise autonomous-calibration contract](../ordinal-analysis/AUTONOMOUS.md); the aggregate theorem now proves per-grade initial exhaustion and recursive lower embeddings at paper level; the stronger canonical bare-term and single-master initial-grade contracts still require their own instances.
- **Higher operators.** FiniteSupport and WellOrderPreservation, and the optional higher versions, state concrete naturality/range/WOP laws for chosen order functors. ObjectDilatorPreservation binds named-base proof, input functor, higher operator, and formulas. None of the actual finite-order analyses is given an unproved independent ptyx or relative-WF checkbox.

## Reproduction

Run `python3 generate-granular-matrix.py` in the adapter directory within the released public repository. The canonical [ID manifest](CAPABILITY_IDS.json) and exact declaration scan generate both the matrix links and the fail-fast Lean audit. Individual source links use stable file names and line anchors. The checked projection adapter is [granular-checks-436](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean). Older public sources are pinned explicitly. For the integrated source/API/axiom receipt see [the check receipt](../ordinal-analysis/CHECKS.md).

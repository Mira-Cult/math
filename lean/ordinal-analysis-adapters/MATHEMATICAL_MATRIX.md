# Mathematical capabilities across ordinal analyses

This view shows the 116 contracts classified as general mathematical or proof-theoretic goals. The [full matrix](GRANULAR_MATRIX.md) also records implementation and protocol laws. The [classification](CAPABILITY_CATEGORIES.md) is editorial, not a necessary-and-sufficient definition.

[✓](GRANULAR_MATRIX.md#scopes-and-parameters) = exact Lean witness; [●](GRANULAR_MATRIX.md#scopes-and-parameters) = scoped mathematical/source evidence. — = not assessed or not populated. N/A = no fixed protocol.

## Derivation

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Derivation.DerivationSound](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L147) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L40) | — | — | — | — | — | — | — | — | — |
| [Derivation.FixedModelSoundness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L199) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L79) | — | — | — | — | — | — | — | — | — |
| [Derivation.FormulaSemanticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L279) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.FormulaSemanticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L284) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.FragmentConservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L252) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.JudgmentSemanticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L269) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.JudgmentSemanticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L274) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.LiteralObjectDerivation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L77) | — | — | — | — | — | — | — | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean#L85) |
| [Derivation.ProofExistence](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L15) | [✓](pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean#L17) / [✓ bounded cuts](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/CutElimination.lean#L42) | — | — | — | — | — | [✓ embed](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L33) / [✓ cut-free](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L43) / [✓ collapse](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/CutElimination.lean#L65) | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/laver-436/LaverOrdinalAnalysisAdapter.lean#L41) | — |
| [Derivation.ProofFamily](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L21) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.ProofTransformation](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L12) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SemanticCompleteness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L193) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SemanticSoundness](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L189) | [✓ Hilbert](pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean#L75) | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticPreservation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L244) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticProofTranslation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L256) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.SyntacticReflection](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L247) | — | — | — | — | — | — | — | — | — | — |
| [Derivation.UniformProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L12) | — | — | — | — | — | — | — | — | — | — |

## Justification

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Justification.BaseImplication](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L40) | — | — | — | — | — | — | — | — | — | — |
| [Justification.BaseProof](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L36) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ImplicitRelativeWF](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L109) | — | — | — | — | — | — | — | — | — | — |
| [Justification.LiteralArithmeticDescent](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L99) | — | — | — | — | — | — | — | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41) | [●](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44) | [● raw clock-native](PAPER_EVIDENCE.md#raw-clock-native-pra) |
| [Justification.ObjectDilatorPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L156) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ObjectRelativeWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L47) | — | — | — | — | — | — | — | — | — | — |
| [Justification.ObjectWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L56) | — | — | — | — | — | — | — | — | — | — |
| [Justification.RelativeWellFoundedness](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L10) | — | — | — | — | — | — | — | — | — | — |
| [Justification.UniformTheoryHierarchy](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean#L224) | — | — | — | — | — | — | — | — | — | — |

## Notation

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Notation.CofinalEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L19) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L122) | — |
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

## Reduction

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Reduction.ContradictionCannotFinish](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L133) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.DescentLegal](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L307) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L151) | — |
| [Reduction.DescentSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L14) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L98) | — |
| [Reduction.DescentStrict](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L311) | — | — | — | — | — | — | — | — | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L156) | — |
| [Reduction.FamilyAllStatesWF](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L271) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.FragmentPreservingCompilation](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L61) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.HostDescentLabelExists](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L75) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionLegalSubset](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L295) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionSameRoot](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L289) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RestrictionStepSubset](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L301) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.RootedAccessibility](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L17) | — | — | — | — | — | [✓ PF host](parameter-free-436/ReaderCapabilities.lean#L93) | — | [✓](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean#L12) | [✓](laver-ordinal-436/LaverConcreteCapabilities.lean#L105) | — |
| [Reduction.SourceContradictionPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L57) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.SourceNormalizationReflected](../ordinal-analysis/OrdinalAnalysis/Capability/SourceTransport.lean#L85) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalJudgmentPreserved](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L127) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalNormalization](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L121) | — | — | — | — | — | — | — | — | — | — |
| [Reduction.TerminalZero](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L20) | — | — | — | — | — | — | — | — | — | — |

## Calibration

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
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

## Realization

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Realization.EffectiveDescentLabel](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L81) | — | — | — | — | — | — | — | — | — | — |
| [Realization.EffectiveEmbedding](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L56) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L43) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericProofTranslation](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L262) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalComparison](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L45) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalDescentLabel](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L87) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalEmbedding](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean#L64) | — | — | — | — | — | — | — | — | — | — |
| [Realization.NumericalLegality](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L39) | — | — | — | — | — | — | — | — | — | — |
| [Realization.RawArithmeticDecision](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L65) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L63) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L60) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean#L60) | [✓ CNF](pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean#L63) | [✓ Veblen](veblen-436/OrdinalAnalysisAdaptersVeblen436/Effective.lean#L36) | [✓ Buchholz cut](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteCuts.lean#L83) / [✓ finite-index union](parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean#L40) | — | [✓ histories](graded-clocks-436/OrdinalAnalysisAdapters436/VerifiedClockNotation.lean#L61) / [✓ padded](graded-clocks-436/OrdinalAnalysisAdapters436/VerifiedClockNotation.lean#L86) / [✓ reader names](laver-charts-436/NativeRankNameNotation.lean#L59) / [✓ union names](laver-charts-436/NativeRankNameNotation.lean#L65) | [✓ fixed chart](laver-charts-436/NativeLaverEffectiveNotation.lean#L36) | [✓ raw/host](collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/ClockNativeArithmeticDecision.lean#L43) |
| [Realization.RawProofCheck](../ordinal-analysis/OrdinalAnalysis/Derivations.lean#L230) | — | — | — | — | — | — | — | — | — | — |

## Strategy

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Strategy.AllCorrectStrategyTreesWF](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L28) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.ExactStrategyRankRecursion](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L34) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.RestrictedStrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L50) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.StrategyAnswersCorrectly](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L13) | — | — | — | — | — | — | — | — | — | — |
| [Strategy.StrategyLowerBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L40) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L56) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyRanks](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L48) | N/A | N/A | N/A | N/A | N/A | N/A | N/A | — | — | N/A |
| [Strategy.StrategyTerminates](../ordinal-analysis/OrdinalAnalysis/Capability/Strategy.lean#L10) | — | — | — | — | — | — | — | — | — | — |

## Operator

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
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

## Strength

| Capability ID | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Zₖ clock | Zₖ Laver | Zₖ collapse |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [Strength.IndependenceSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L14) | — | — | — | — | — | — | — | — | — | — |
| [Strength.WitnessBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L11) | [✓](pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean#L33) | — | — | — | — | — | [✓](buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/ProofTheory.lean#L62) | — | — | — |

See the [full parameter and presentation notes](GRANULAR_MATRIX.md#scopes-and-parameters) for the meaning of checked scopes, and the [cross-cutting reading-strategy results](GRANULAR_MATRIX.md#cross-cutting-reading-strategy-evidence).

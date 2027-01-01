# What the capabilities measure

This is an editorial classification for comparing substantially different ordinal analyses, not a theorem that every other field is dispensable. Each ID is still a separately typed contract. Classifications may change as the interface is refined.

Of 240 contracts: 136 general mathematical or proof-theoretic goals; 70 reusable implementation and formalization laws; 34 contracts tied to the chosen operational protocol.

The mathematical group includes optional research directions such as higher order operators and optimal information strategies, as well as familiar criteria such as weak-base descent and exact calibration. It is not a checklist that every legitimate ordinal analysis must satisfy.

Implementation laws are theory-neutral: source and target admission, exact proof checking, codings, and correspondence. These make formalizations reliable without being independent ordinal calculations. Protocol contracts concern replies, freshness, editing, the particular runtime, and resource accounting. A traditional analysis need not use that architecture.

| Domain | Mathematical | Implementation | Protocol |
|---|---:|---:|---:|
| Derivation | 17 | 17 | 0 |
| Justification | 11 | 3 | 0 |
| Notation | 26 | 2 | 0 |
| Reduction | 17 | 24 | 23 |
| Calibration | 17 | 0 | 0 |
| Realization | 10 | 24 | 6 |
| Strategy | 8 | 0 | 0 |
| Operator | 18 | 0 | 0 |
| Resource | 2 | 0 | 5 |
| Strength | 10 | 0 | 0 |
| **Total** | 136 | 70 | 34 |

## Individual classifications

| Capability ID | Category |
|---|---|
| Derivation.CheckerAccepts | Implementation |
| Derivation.CheckerExact | Implementation |
| Derivation.CheckerHostSound | Implementation |
| Derivation.CheckerRecognizes | Implementation |
| Derivation.ClosedFormulaMeaning | Implementation |
| Derivation.ClosedTranslation | Implementation |
| Derivation.DerivationReification | Implementation |
| Derivation.DerivationSound | Mathematical |
| Derivation.FixedModelSoundness | Mathematical |
| Derivation.FormulaSemanticPreservation | Mathematical |
| Derivation.FormulaSemanticReflection | Mathematical |
| Derivation.FragmentConservation | Mathematical |
| Derivation.HostCompleteness | Implementation |
| Derivation.HostReification | Implementation |
| Derivation.ImplicitObjectCompleteness | Implementation |
| Derivation.ImplicitObjectSoundness | Implementation |
| Derivation.JudgmentSemanticPreservation | Mathematical |
| Derivation.JudgmentSemanticReflection | Mathematical |
| Derivation.LiteralObjectDerivation | Mathematical |
| Derivation.LiteralProof | Implementation |
| Derivation.LiteralProofExists | Implementation |
| Derivation.MaterializationComplete | Implementation |
| Derivation.MaterializationSound | Implementation |
| Derivation.ObjectProof | Implementation |
| Derivation.ProofExistence | Mathematical |
| Derivation.ProofFamily | Mathematical |
| Derivation.ProofTransformation | Mathematical |
| Derivation.SemanticCompleteness | Mathematical |
| Derivation.SemanticSoundness | Mathematical |
| Derivation.SourceAdmissionExact | Implementation |
| Derivation.SyntacticPreservation | Mathematical |
| Derivation.SyntacticProofTranslation | Mathematical |
| Derivation.SyntacticReflection | Mathematical |
| Derivation.UniformProofFamily | Mathematical |
| Justification.BaseImplication | Mathematical |
| Justification.BaseProof | Mathematical |
| Justification.FormulaMeaning | Implementation |
| Justification.ImplicationSemantics | Implementation |
| Justification.ImplicitRelativeWF | Mathematical |
| Justification.LiteralArithmeticDescent | Mathematical |
| Justification.ObjectCheckerSound | Implementation |
| Justification.ObjectDilatorPreservation | Mathematical |
| Justification.ObjectRelativeWF | Mathematical |
| Justification.ObjectWF | Mathematical |
| Justification.RelativeWellFoundedness | Mathematical |
| Justification.UniformTheoryHierarchy | Mathematical |
| Justification.ObjectOperatorPreservation | Mathematical |
| Justification.ObjectReflectionCalibration | Mathematical |
| Notation.CofinalEmbedding | Mathematical |
| Notation.ComparisonCheckExact | Implementation |
| Notation.ComparisonPreserved | Mathematical |
| Notation.ComparisonReflected | Mathematical |
| Notation.FundamentalBelow | Mathematical |
| Notation.FundamentalCofinal | Mathematical |
| Notation.FundamentalIncreasing | Mathematical |
| Notation.FundamentalSequence | Mathematical |
| Notation.HostEmbeddingExists | Mathematical |
| Notation.IndexedOrdinalGeneration | Mathematical |
| Notation.InitialSegmentExhaustion | Mathematical |
| Notation.IntrinsicOperatorGeneration | Mathematical |
| Notation.AggregateOperatorGeneration | Mathematical |
| Notation.LegalCheckExact | Implementation |
| Notation.MapCofinal | Mathematical |
| Notation.MapInjective | Mathematical |
| Notation.NotationOperation | Mathematical |
| Notation.NotationOperationDomain | Mathematical |
| Notation.NotationOperationValue | Mathematical |
| Notation.OrderComparable | Mathematical |
| Notation.OrderEmbedding | Mathematical |
| Notation.OrderIrreflexive | Mathematical |
| Notation.OrderIsomorphism | Mathematical |
| Notation.OrderTransitive | Mathematical |
| Notation.StrictEmbedding | Mathematical |
| Notation.SymbolicComparison | Mathematical |
| Notation.WellFoundedSpec | Mathematical |
| Notation.FirstOrderOrdinalSemantics | Mathematical |
| Reduction.ActualSourceEdit | Protocol |
| Reduction.CompiledEntry | Implementation |
| Reduction.CompiledTyping | Implementation |
| Reduction.CompilerExactDomain | Implementation |
| Reduction.CompilerOutputSound | Implementation |
| Reduction.ConsumptionMonotone | Protocol |
| Reduction.ContradictionAdmission | Implementation |
| Reduction.ContradictionCannotFinish | Mathematical |
| Reduction.DescentLegal | Mathematical |
| Reduction.DescentSpec | Mathematical |
| Reduction.DescentStrict | Mathematical |
| Reduction.DriverInitialization | Protocol |
| Reduction.DriverProgress | Protocol |
| Reduction.EditJudgmentPreservation | Protocol |
| Reduction.EditScope | Protocol |
| Reduction.EveryLegalReply | Protocol |
| Reduction.EveryOwedEdit | Protocol |
| Reduction.OwedSiteDischarge | Protocol |
| Reduction.OwedEditMeasureDecrease | Mathematical |
| Reduction.FamilyAllStatesWF | Mathematical |
| Reduction.FamilyIncludesSourceSteps | Implementation |
| Reduction.FamilyLaunchLegal | Implementation |
| Reduction.FamilyMoveClosed | Implementation |
| Reduction.FamilyRootLegal | Implementation |
| Reduction.FragmentPreservingCompilation | Mathematical |
| Reduction.HostDescentLabelExists | Mathematical |
| Reduction.InitialInvariant | Implementation |
| Reduction.InitialValidity | Implementation |
| Reduction.InvariantPreservation | Implementation |
| Reduction.LimitChildDecreases | Protocol |
| Reduction.LimitChildRealized | Protocol |
| Reduction.LimitChildrenCofinal | Protocol |
| Reduction.LimitChildrenIncreasing | Protocol |
| Reduction.LimitReplyLegal | Protocol |
| Reduction.NonemptyEditHistory | Protocol |
| Reduction.PolicyDriverRetention | Protocol |
| Reduction.PolicyQuietRetention | Protocol |
| Reduction.PolicyReplyRetention | Protocol |
| Reduction.QuoteLegality | Implementation |
| Reduction.ReplyAtWaitingPort | Protocol |
| Reduction.ReplyConsumption | Protocol |
| Reduction.ReplyFreshness | Protocol |
| Reduction.ReplyLegality | Protocol |
| Reduction.ReplyOwnership | Protocol |
| Reduction.RestrictionLegalSubset | Mathematical |
| Reduction.RestrictionSameRoot | Mathematical |
| Reduction.RestrictionStepSubset | Mathematical |
| Reduction.RootedAccessibility | Mathematical |
| Reduction.RuntimeCorrespondence | Implementation |
| Reduction.RuntimeProgress | Implementation |
| Reduction.SourceAdmissionPreserved | Implementation |
| Reduction.SourceAdmissionReflected | Implementation |
| Reduction.SourceContradictionPreserved | Mathematical |
| Reduction.SourceInferenceCommutes | Implementation |
| Reduction.SourceJudgmentInjective | Implementation |
| Reduction.SourceNormalizationReflected | Mathematical |
| Reduction.SourceTerminalLift | Implementation |
| Reduction.StepSimulationComplete | Implementation |
| Reduction.StepSimulationForward | Implementation |
| Reduction.StrictMachineDescent | Implementation |
| Reduction.TerminalJudgmentPreserved | Mathematical |
| Reduction.TerminalNormalization | Mathematical |
| Reduction.TerminalZero | Mathematical |
| Reduction.ValidityPreservation | Implementation |
| Calibration.CalibratedStrictMap | Mathematical |
| Calibration.CalibratedUpperBound | Mathematical |
| Calibration.CofinalAttainment | Mathematical |
| Calibration.CutExhaustion | Mathematical |
| Calibration.ExactRankMap | Mathematical |
| Calibration.ExactRankSelector | Mathematical |
| Calibration.NoLargerAttainment | Mathematical |
| Calibration.PointwiseRankLower | Mathematical |
| Calibration.PointwiseRankUpper | Mathematical |
| Calibration.RankEquivalence | Mathematical |
| Calibration.RankRecursion | Mathematical |
| Calibration.RestrictionBenchmark | Mathematical |
| Calibration.SupremumCalibration | Mathematical |
| Calibration.SupremumLeast | Mathematical |
| Calibration.SupremumUpperBound | Mathematical |
| Calibration.FirstOrderLeastClosure | Mathematical |
| Calibration.StrictNormGrowth | Mathematical |
| Realization.AritySpec | Implementation |
| Realization.CodecCanonical | Implementation |
| Realization.CodecRoundTrip | Implementation |
| Realization.ComputationDeterministic | Implementation |
| Realization.EffectiveDescentLabel | Mathematical |
| Realization.EffectiveEmbedding | Mathematical |
| Realization.FormulaCodec | Implementation |
| Realization.FunctionRealization | Implementation |
| Realization.GraphFunctionRealization | Implementation |
| Realization.JudgmentCodec | Implementation |
| Realization.NumericProofFamily | Mathematical |
| Realization.NumericProofTranslation | Mathematical |
| Realization.NumericReification | Implementation |
| Realization.NumericalCompare | Protocol |
| Realization.NumericalCompareMeaning | Implementation |
| Realization.NumericalComparison | Mathematical |
| Realization.NumericalCompile | Protocol |
| Realization.NumericalDescentLabel | Mathematical |
| Realization.NumericalEmbedding | Mathematical |
| Realization.NumericalInit | Protocol |
| Realization.NumericalLegality | Mathematical |
| Realization.NumericalMachineTranslation | Implementation |
| Realization.NumericalQuote | Protocol |
| Realization.NumericalUpdate | Protocol |
| Realization.NumericalView | Protocol |
| Realization.PairDecoding | Implementation |
| Realization.PredicateRealization | Implementation |
| Realization.PrimitiveFunction | Implementation |
| Realization.PrimitivePredicate | Implementation |
| Realization.ProofCodec | Implementation |
| Realization.ProofDecoderRealization | Implementation |
| Realization.ProofEncoderRealization | Implementation |
| Realization.RawArithmeticDecision | Mathematical |
| Realization.RawFunctionRealization | Implementation |
| Realization.RawNumericalDescentLabel | Implementation |
| Realization.RawNumericalEmbedding | Implementation |
| Realization.RawProofCheck | Mathematical |
| Realization.TypedComparisonProgram | Implementation |
| Realization.TypedLegalityProgram | Implementation |
| Realization.TypedNumericalRealization | Implementation |
| Strategy.AllCorrectStrategyTreesWF | Mathematical |
| Strategy.ExactStrategyRankRecursion | Mathematical |
| Strategy.RestrictedStrategyOptimality | Mathematical |
| Strategy.StrategyAnswersCorrectly | Mathematical |
| Strategy.StrategyLowerBound | Mathematical |
| Strategy.StrategyOptimality | Mathematical |
| Strategy.StrategyRanks | Mathematical |
| Strategy.StrategyTerminates | Mathematical |
| Operator.DilatorSpec | Mathematical |
| Operator.FiniteSupport | Mathematical |
| Operator.FunctorEmbedding | Mathematical |
| Operator.HigherFiniteSupport | Mathematical |
| Operator.HigherOperatorCompositionLaw | Mathematical |
| Operator.HigherOperatorIdentityLaw | Mathematical |
| Operator.HigherSupportExactRange | Mathematical |
| Operator.HigherSupportNatural | Mathematical |
| Operator.HigherWellOrderPreservation | Mathematical |
| Operator.NaturalFunctorEmbedding | Mathematical |
| Operator.OperatorCompositionLaw | Mathematical |
| Operator.OperatorIdentityLaw | Mathematical |
| Operator.OperatorSupportExactRange | Mathematical |
| Operator.OperatorSupportNatural | Mathematical |
| Operator.WellOrderPreservation | Mathematical |
| Operator.GroundBasisExpansion | Mathematical |
| Operator.NormalSupportCut | Mathematical |
| Operator.InitialEmbeddingPreservation | Mathematical |
| Resource.HistoryCostAttained | Protocol |
| Resource.HistoryCostUpper | Protocol |
| Resource.StaticWidth | Protocol |
| Resource.TraceCostAttained | Protocol |
| Resource.TraceCostUpper | Protocol |
| Resource.LeastWitnessCost | Mathematical |
| Resource.FeasibleCostEquivalence | Mathematical |
| Strength.IndependenceSpec | Mathematical |
| Strength.WitnessBound | Mathematical |
| Strength.ReflectionCalibration | Mathematical |
| Strength.ProvablyTotalDominance | Mathematical |
| Strength.NextStageDominance | Mathematical |
| Strength.ReflectionProgression | Mathematical |
| Strength.LimitTheoryUnion | Mathematical |
| Strength.StageFeasibility | Mathematical |
| Strength.StageCoherence | Mathematical |
| Strength.FiniteWFReduction | Mathematical |

See the [complete capability guide](CAPABILITY_GUIDE.md) for the formal definitions and the [matrix](GRANULAR_MATRIX.md) for checked evidence.

import OrdinalAnalysisMathlib.ReadingRanks

/-! Individually named capability witnesses for the actual optimal
finite-batch information problem. -/
namespace OrdinalAnalysisMathlib.ReadingCapabilities
open OrdinalAnalysis OrdinalAnalysisMathlib.ReadingRanks

theorem optimalLower (r : Nat → Nat → Prop) [DecidableRel r]
    [IsWellOrder Nat r] (h : Ordinal.omega0 ≤ Ordinal.type r) :
    Capability.Strategy.StrategyLowerBound (ReadingAdversary.batchProblem r)
      (· ≤ ·) (strategyRank r) (allInfiniteBatchOptimality r h).strategy :=
  Capability.Strategy.lower_ofStrategyOptimality (allInfiniteBatchOptimality r h)

theorem optimalTerminates (r : Nat → Nat → Prop) [DecidableRel r]
    [IsWellOrder Nat r] (h : Ordinal.omega0 ≤ Ordinal.type r) :
    Capability.Strategy.StrategyTerminates (ReadingAdversary.batchProblem r)
      (allInfiniteBatchOptimality r h).strategy :=
  Capability.Strategy.termination_ofStrategyCorrect (allInfiniteBatchOptimality r h).correct

theorem optimalAnswers (r : Nat → Nat → Prop) [DecidableRel r]
    [IsWellOrder Nat r] (h : Ordinal.omega0 ≤ Ordinal.type r) :
    Capability.Strategy.StrategyAnswersCorrectly (ReadingAdversary.batchProblem r)
      (allInfiniteBatchOptimality r h).strategy :=
  Capability.Strategy.answers_ofStrategyCorrect (allInfiniteBatchOptimality r h).correct

#print axioms optimalLower
#print axioms optimalTerminates
#print axioms optimalAnswers
end OrdinalAnalysisMathlib.ReadingCapabilities

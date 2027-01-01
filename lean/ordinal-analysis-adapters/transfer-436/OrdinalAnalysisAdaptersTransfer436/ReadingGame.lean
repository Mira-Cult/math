import FiniteOrderAnalysis.Internal.ApertureHeightSup
import OrdinalAnalysisMathlib.ReadingCapabilities
import OrdinalAnalysisMathlib.SingleRanks

/-!
# Optimal queries on Stock well-order inputs

Search terms · failed edge | finite batches | single-position requests |
query-tree rank | Stock well-order proofs | shared reader input

The clock and Laver readers accept the same numerical comparison here.
`Aperture.Levels.order i` uses the literal test in
`laver-ordinal-mathlib/NativeHistoricalTypedUpper.lean`, presentRelation.
The proof that it is well founded comes from the checked Stock input.
For nonempty examples at each k ≥ 2 see `numericPresent` in
`FiniteOrderAnalysis/TaggedPresentations.lean`.

An adversary supplies any stream of naturals. A solution returns an index
of a failed descending edge. Each nonempty finite batch costs one query.
We also minimize over strategies restricted to singleton requests.
These are host strategies for an independent information problem.
Neither optimization identifies an implementation of the reader.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.ReadingGame
open Aperture.Levels Aperture.Bridge OrdinalAnalysis
open OrdinalAnalysisMathlib OrdinalAnalysisMathlib.ReadingRanks

variable {k : Nat} (i : Present k)

abbrev game := ReadingAdversary.batchProblem (order i).lt

local instance orderWellOrder : IsWellOrder Nat (order i).lt where
  wf := (order i).wf
  trichotomous x y h h' := (i.linear x y).resolve_right (fun e => e.elim h h')

private theorem infiniteInput : Ordinal.omega0 ≤ Ordinal.type (order i).lt := by
  apply le_trans _ (Cardinal.ord_card_le (Ordinal.type (order i).lt))
  apply Cardinal.omega0_le_ord.mpr
  rw [Ordinal.card_type, Cardinal.mk_nat]

theorem wellFounded : Capability.Strategy.AllCorrectStrategyTreesWF (game i) :=
  allCorrectTreesWF (order i).lt

theorem recursion : Capability.Strategy.ExactStrategyRankRecursion (game i)
    (· ≤ ·) Order.succ (strategyRank (order i).lt) :=
  exactStrategyRank (order i).lt

theorem ranks : Capability.Strategy.StrategyRanks (game i)
    (· ≤ ·) Order.succ (strategyRank (order i).lt) :=
  ⟨wellFounded i, recursion i⟩

def batch : Capability.Strategy.StrategyOptimality (game i)
    (· ≤ ·) Order.succ (strategyRank (order i).lt) (ranks i) :=
  allInfiniteBatchOptimality _ (infiniteInput i)

def single : Capability.Strategy.RestrictedStrategyOptimality (game i)
    (· ≤ ·) Order.succ (strategyRank (order i).lt) (ranks i) SingleAdversary.Single :=
  SingleRanks.allInfiniteSingleOptimality _ (infiniteInput i)

theorem lower : Capability.Strategy.StrategyLowerBound (game i)
    (· ≤ ·) (strategyRank (order i).lt) (batch i).strategy :=
  (batch i).lower

theorem terminates : Capability.Strategy.StrategyTerminates (game i) (batch i).strategy :=
  Capability.Strategy.termination_ofStrategyCorrect (batch i).correct

theorem answers : Capability.Strategy.StrategyAnswersCorrectly (game i) (batch i).strategy :=
  Capability.Strategy.answers_ofStrategyCorrect (batch i).correct

theorem batchRank : strategyRank (order i).lt (batch i).strategy [] =
    1 + Ordinal.type (order i).lt / Ordinal.omega0 :=
  allInfiniteBatchRank _ (infiniteInput i)

theorem singleRank : strategyRank (order i).lt (single i).strategy [] =
    Ordinal.omega0 + (Ordinal.type (order i).lt / Ordinal.omega0 - 1) :=
  SingleRanks.allInfiniteSingleRank _ (infiniteInput i)

/-- Both selected policies actually identify the first zero of the literal
edge test, even though arbitrary competitors may return any failed edge. -/
theorem firstZero (s : (game i).Strategy)
    (selected : s = (batch i).strategy ∨ s = (single i).strategy)
    (f : Nat → Nat) (t : (game i).Transcript) (n : Nat)
    (reached : (game i).Reachable s f t) (answer : s t = .answer n) :
    test i.code (f (n+1)) (f n) = 0 ∧
      ∀ j : Nat, j < n → test i.code (f (j+1)) (f j) = 1 := by
  have edge : ¬ (order i).lt (f (n+1)) (f n) ∧
      ∀ j : Nat, j < n → (order i).lt (f (j+1)) (f j) := by
    rcases selected with rfl | rfl
    · exact allInfiniteBatchFirst _ (infiniteInput i) f t n reached answer
    · exact SingleRanks.optimalSingleFirst (order i).lt f t n reached answer
  exact ⟨(i.binary _ _).resolve_right edge.1, edge.2⟩

end OrdinalAnalysisAdapters.ReadingGame
end

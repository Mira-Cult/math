import OrdinalAnalysis.Strategies

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-! Canonical strategy capability contracts. The individual obligations are independently instantiable. -/

abbrev Capability.Strategy.StrategyTerminates (P : ReadingProblem) (S : P.Strategy) : Prop :=
  ∀ o, ∃ t a, P.Reachable S o t ∧ S t = .answer a

abbrev Capability.Strategy.StrategyAnswersCorrectly (P : ReadingProblem) (S : P.Strategy) : Prop :=
  ∀ o t a, P.Reachable S o t → S t = .answer a → P.correct o a

theorem Capability.Strategy.termination_ofStrategyCorrect {P : ReadingProblem} {S : P.Strategy}
    (H : P.Correct S) : Capability.Strategy.StrategyTerminates P S :=
  fun o => (H o).1

theorem Capability.Strategy.answers_ofStrategyCorrect {P : ReadingProblem} {S : P.Strategy}
    (H : P.Correct S) : Capability.Strategy.StrategyAnswersCorrectly P S :=
  fun o => (H o).2

theorem Capability.Strategy.strategyCorrect_ofSeparate {P : ReadingProblem} {S : P.Strategy}
    (terminal : Capability.Strategy.StrategyTerminates P S) (sound : Capability.Strategy.StrategyAnswersCorrectly P S) :
    P.Correct S := fun o => ⟨terminal o, sound o⟩

abbrev Capability.Strategy.AllCorrectStrategyTreesWF (P : ReadingProblem) : Prop :=
  ∀ S, P.Correct S → WellFounded (P.step S)

theorem Capability.Strategy.wf_ofStrategyRanks {Rank : Type v} {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank} {rank : P.Strategy → P.Transcript → Rank} (H : Capability.Strategy.StrategyRanks P le succ rank) : Capability.Strategy.AllCorrectStrategyTreesWF P :=
  H.wf

abbrev Capability.Strategy.ExactStrategyRankRecursion {Rank : Type v} (P : ReadingProblem) (le : Rank → Rank → Prop) (succ : Rank → Rank) (rank : P.Strategy → P.Transcript → Rank) : Prop :=
  ∀ S, P.Correct S → Capability.Calibration.RankRecursion (P.step S) le succ (rank S)

theorem Capability.Strategy.rank_ofStrategyRanks {Rank : Type v} {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank} {rank : P.Strategy → P.Transcript → Rank} (H : Capability.Strategy.StrategyRanks P le succ rank) : Capability.Strategy.ExactStrategyRankRecursion P le succ rank :=
  H.exact

abbrev Capability.Strategy.StrategyLowerBound {Rank : Type v} (P : ReadingProblem) (le : Rank → Rank → Prop) (rank : P.Strategy → P.Transcript → Rank) (optimal : P.Strategy) : Prop :=
  ∀ S, P.Correct S → le (rank optimal []) (rank S [])

theorem Capability.Strategy.lower_ofStrategyOptimality {Rank : Type v} {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank} {rank : P.Strategy → P.Transcript → Rank} {R : Capability.Strategy.StrategyRanks P le succ rank} (H : Capability.Strategy.StrategyOptimality P le succ rank R) : Capability.Strategy.StrategyLowerBound P le rank H.strategy :=
  H.lower


/-- Exact rank optimality among correct strategies carrying the chosen
realization evidence. The evidence family is an open parameter, not
an assertion of computability merely from a host function. -/
structure Capability.Strategy.RestrictedStrategyOptimality {Rank : Type v}
    (P : ReadingProblem) (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : P.Strategy → P.Transcript → Rank)
    (ranks : Capability.Strategy.StrategyRanks P le succ rank)
    (Realizes : P.Strategy → Sort u) where
  strategy : P.Strategy
  correct : P.Correct strategy
  realization : Realizes strategy
  lower : ∀ S, P.Correct S → Realizes S → le (rank strategy []) (rank S [])

theorem Capability.Strategy.RestrictedStrategyOptimality.agree {Rank : Type v}
    {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : P.Strategy → P.Transcript → Rank}
    {ranks : Capability.Strategy.StrategyRanks P le succ rank}
    {Realizes : P.Strategy → Sort u}
    (A B : Capability.Strategy.RestrictedStrategyOptimality P le succ rank ranks Realizes) :
    RankEquivalence le (rank A.strategy []) (rank B.strategy []) :=
  ⟨A.lower _ B.correct B.realization, B.lower _ A.correct A.realization⟩

def Capability.Strategy.StrategyOptimality.restrict {Rank : Type v}
    {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : P.Strategy → P.Transcript → Rank}
    {ranks : Capability.Strategy.StrategyRanks P le succ rank}
    {Realizes : P.Strategy → Sort u}
    (H : Capability.Strategy.StrategyOptimality P le succ rank ranks)
    (w : Realizes H.strategy) :
    Capability.Strategy.RestrictedStrategyOptimality P le succ rank ranks Realizes :=
  ⟨H.strategy,H.correct,w,fun S h _ => H.lower S h⟩

def Capability.Strategy.RestrictedStrategyOptimality.unrestricted {Rank : Type v}
    {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : P.Strategy → P.Transcript → Rank}
    {ranks : Capability.Strategy.StrategyRanks P le succ rank}
    (H : Capability.Strategy.RestrictedStrategyOptimality P le succ rank ranks (fun _ => True)) :
    Capability.Strategy.StrategyOptimality P le succ rank ranks :=
  ⟨H.strategy,H.correct,fun S h => H.lower S h trivial⟩

theorem Capability.Strategy.RestrictedStrategyOptimality.lowerBound {Rank : Type v}
    {P : ReadingProblem} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : P.Strategy → P.Transcript → Rank}
    {ranks : Capability.Strategy.StrategyRanks P le succ rank}
    {Realizes : P.Strategy → Sort u}
    (H : Capability.Strategy.RestrictedStrategyOptimality P le succ rank ranks Realizes)
    (S : P.Strategy) (h : P.Correct S) (w : Realizes S) :
    le (rank H.strategy []) (rank S []) := H.lower S h w

end OrdinalAnalysis

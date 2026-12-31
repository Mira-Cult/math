import OrdinalAnalysis.Notation

set_option autoImplicit false
namespace OrdinalAnalysis
universe v

/-- The task, allowed requests (e.g. individual vs batched positions),
oracle replies and answer condition are given independently. The caller
must choose the oracle type to quantify over the intended total oracles. -/
structure ReadingProblem where
  Oracle : Type
  Request : Type
  Reply : Type
  Answer : Type
  respond : Oracle → Request → Reply
  correct : Oracle → Answer → Prop

abbrev ReadingProblem.Transcript (P : ReadingProblem) := List (P.Request × P.Reply)

inductive ReadingProblem.Action (P : ReadingProblem) where
  | request (q : P.Request)
  | answer (a : P.Answer)

/-- All deterministic strategies, without a computability or time bound. -/
def ReadingProblem.Strategy (P : ReadingProblem) := P.Transcript → P.Action

inductive ReadingProblem.Reachable (P : ReadingProblem) (S : P.Strategy)
    (o : P.Oracle) : P.Transcript → Prop where
  | initial : Reachable P S o []
  | query {t : P.Transcript} {q : P.Request} :
      Reachable P S o t → S t = .request q →
      Reachable P S o (t ++ [(q, P.respond o q)])

def ReadingProblem.Correct (P : ReadingProblem) (S : P.Strategy) : Prop :=
  ∀ o, (∃ t a, P.Reachable S o t ∧ S t = .answer a) ∧
    ∀ t a, P.Reachable S o t → S t = .answer a → P.correct o a

/-- Child-first relation: a round must occur on an actual transcript with
one oracle. This keeps repeated answers consistent. -/
def ReadingProblem.step (P : ReadingProblem) (S : P.Strategy)
    (child parent : P.Transcript) : Prop :=
  ∃ o q, P.Reachable S o parent ∧ S parent = .request q ∧
    child = parent ++ [(q, P.respond o q)]

/-- External access to the rank for each correct strategy: the assignment
must satisfy the actual query-tree recursion. Correctness alone does not
assert well-foundedness of the union tree for an arbitrary oracle type. -/
structure Capability.Strategy.StrategyRanks {Rank : Type v}
    (P : ReadingProblem) (le : Rank → Rank → Prop)
    (succ : Rank → Rank) (rank : P.Strategy → P.Transcript → Rank) : Prop where
  wf : ∀ S, P.Correct S → WellFounded (P.step S)
  exact : ∀ S, P.Correct S → Capability.Calibration.RankRecursion (P.step S) le succ (rank S)

/-- An optimal rank among all correct deterministic strategies for the
fixed problem and independently fixed rank interpretation. -/
structure Capability.Strategy.StrategyOptimality {Rank : Type v} (P : ReadingProblem)
    (le : Rank → Rank → Prop) (succ : Rank → Rank)
    (rank : P.Strategy → P.Transcript → Rank)
    (ranks : Capability.Strategy.StrategyRanks P le succ rank) where
  strategy : P.Strategy
  correct : P.Correct strategy
  lower : ∀ S, P.Correct S → le (rank strategy []) (rank S [])

theorem Capability.Strategy.StrategyOptimality.agree {Rank : Type v} {P : ReadingProblem}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : P.Strategy → P.Transcript → Rank} {ranks : Capability.Strategy.StrategyRanks P le succ rank}
    (A B : Capability.Strategy.StrategyOptimality P le succ rank ranks) :
    RankEquivalence le (rank A.strategy []) (rank B.strategy []) :=
  ⟨A.lower _ B.correct, B.lower _ A.correct⟩

end OrdinalAnalysis

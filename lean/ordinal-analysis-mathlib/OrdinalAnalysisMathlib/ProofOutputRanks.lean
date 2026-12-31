import OrdinalAnalysis.ProofOutputTransport
import OrdinalAnalysisMathlib.SingleRanks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysisMathlib.ProofOutputRanks
open OrdinalAnalysis OrdinalAnalysis.ProofOutput OrdinalAnalysis.ReadingAdversary
open OrdinalAnalysis.ReadingCertificates ReadingRanks SingleRanks

universe u
noncomputable section
variable {lt : Nat→Nat→Prop} (C : CellCalculus.{u} lt)

theorem rankRelationEq {A : Type} {r s : A→A→Prop}
    (hr : WellFounded r) (hs : WellFounded s) (e : r=s) (x : A) :
    @WellFounded.rank _ r hr x = @WellFounded.rank _ s hs x := by
  subst s
  rfl

theorem indexRankEq (S T : (batchProblem lt).Strategy)
    (hs : (batchProblem lt).Correct S) (ht : (batchProblem lt).Correct T)
    (e : (batchProblem lt).step S=(batchProblem lt).step T)
    (t : (batchProblem lt).Transcript) :
    strategyRank lt S t=strategyRank lt T t := by
  rw [strategyRank_actual lt _ hs,strategyRank_actual lt _ ht]
  exact rankRelationEq _ _ e t

def proofRank (S : (certificateProblem C).Strategy) (t : (certificateProblem C).Transcript) :
    Ordinal.{0} := strategyRank lt (toIndex C S) t

theorem proofWF (S : (certificateProblem C).Strategy) (H : (certificateProblem C).Correct S) :
    WellFounded ((certificateProblem C).step S) := by
  rw [←toIndexStep C S]
  exact correct_wf (toIndexCorrect C S H)

theorem proofRankActual (S : (certificateProblem C).Strategy)
    (H : (certificateProblem C).Correct S) (t : (certificateProblem C).Transcript) :
    proofRank C S t = @WellFounded.rank _ ((certificateProblem C).step S) (proofWF C S H) t := by
  rw [proofRank,strategyRank_actual lt _ (toIndexCorrect C S H)]
  exact rankRelationEq _ _ (toIndexStep C S) t

theorem proofRanks :
    Capability.Strategy.StrategyRanks (certificateProblem C) (· ≤ ·) Order.succ (proofRank C) := by
  refine ⟨proofWF C,?_⟩
  intro S H
  constructor
  intro t r
  have rq := (exactStrategyRank lt (toIndex C S) (toIndexCorrect C S H)).exact t r
  change (proofRank C S t≤r ↔ ∀ u, (certificateProblem C).step S u t → Order.succ (proofRank C S u)≤r)
  rw [←toIndexStep C S]
  exact rq

theorem toProofRankEq (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (H : (batchProblem lt).Correct S)
    (endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable S f t → S t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)))
    (t : (batchProblem lt).Transcript) :
    proofRank C (toProof C dummy S) t=strategyRank lt S t := by
  unfold proofRank
  apply indexRankEq
  · exact toIndexCorrect C _ (toProofCorrect C dummy S H endpoints)
  · exact H
  · exact (toIndexStep C _).trans (toProofStep C dummy S)

def dummy [IsWellOrder Nat lt] : Certificate C :=
  pairCertificate C 0 0 0 (irrefl 0)

def batchProofOptimality [DecidableRel lt] [IsWellOrder Nat lt] (hi : Ordinal.omega0≤Ordinal.type lt) :
    Capability.Strategy.StrategyOptimality (certificateProblem C) (· ≤ ·) Order.succ
      (proofRank C) (proofRanks C) := by
  let A := allInfiniteBatchOptimality lt hi
  have endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable A.strategy f t → A.strategy t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
    intro f t i ht ha
    exact batchEndpoints _ f t i ht ha
  refine ⟨toProof C (dummy C) A.strategy,toProofCorrect C _ _ A.correct endpoints,?_⟩
  intro S H
  rw [toProofRankEq C _ _ A.correct endpoints]
  exact A.lower (toIndex C S) (toIndexCorrect C S H)

theorem batchProofRank [DecidableRel lt] [IsWellOrder Nat lt] (hi : Ordinal.omega0≤Ordinal.type lt) :
    proofRank C (batchProofOptimality C hi).strategy [] = 1+Ordinal.type lt/Ordinal.omega0 := by
  let A := allInfiniteBatchOptimality lt hi
  have endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable A.strategy f t → A.strategy t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
    intro f t i ht ha
    exact batchEndpoints _ f t i ht ha
  change proofRank C (toProof C (dummy C) A.strategy) []=_
  rw [toProofRankEq C _ _ A.correct endpoints]
  exact allInfiniteBatchRank _ hi

def singleFamily (S : (certificateProblem C).Strategy) : Prop :=
  ∀ t q, S t=.request q → ∃ i, (show Batch from q).val=[i]

def singleProofOptimality [DecidableRel lt] [IsWellOrder Nat lt] (hi : Ordinal.omega0≤Ordinal.type lt) :
    Capability.Strategy.RestrictedStrategyOptimality (certificateProblem C)
      (· ≤ ·) Order.succ (proofRank C) (proofRanks C) (singleFamily C) := by
  let A := allInfiniteSingleOptimality lt hi
  have endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable A.strategy f t → A.strategy t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
    intro f t i ht ha
    exact singleEndpoints _ (fun a b c=>IsTrans.trans a b c) f t i ht ha
  refine ⟨toProof C (dummy C) A.strategy,toProofCorrect C _ _ A.correct endpoints,
    toProofSingle C _ _ A.realization,?_⟩
  intro S H one
  rw [toProofRankEq C _ _ A.correct endpoints]
  exact A.lower (toIndex C S) (toIndexCorrect C S H) (toIndexSingle C S one)

theorem singleProofRank [DecidableRel lt] [IsWellOrder Nat lt] (hi : Ordinal.omega0≤Ordinal.type lt) :
    proofRank C (singleProofOptimality C hi).strategy []=Ordinal.omega0+(Ordinal.type lt/Ordinal.omega0-1) := by
  let A := allInfiniteSingleOptimality lt hi
  have endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable A.strategy f t → A.strategy t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
    intro f t i ht ha
    exact singleEndpoints _ (fun a b c=>IsTrans.trans a b c) f t i ht ha
  change proofRank C (toProof C (dummy C) A.strategy) []=_
  rw [toProofRankEq C _ _ A.correct endpoints]
  exact allInfiniteSingleRank _ hi

theorem chronologicalProofRank [DecidableRel lt] [IsWellOrder Nat lt] (hi : Ordinal.omega0≤Ordinal.type lt) :
    proofRank C (toProof C (dummy C) (Chronological.strategy lt)) []=Ordinal.type lt := by
  have H := Chronological.correct lt IsWellOrder.wf
  rw [toProofRankEq C _ _ H (fun f t i ht ha=>chronologicalEndpoints f t i ht ha)]
  rw [strategyRank_actual lt _ H]
  exact chronological lt hi

#print axioms proofRankActual
#print axioms batchProofRank
#print axioms singleProofRank
#print axioms chronologicalProofRank
end
end OrdinalAnalysisMathlib.ProofOutputRanks

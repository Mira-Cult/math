import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessPair
import ParameterFreeReadersCoding.GuardedGraphTransport
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
attribute [local instance] Classical.propDecidable
variable {B : Bank} {truth : Nat→List Nat→Bool}
def graphTransportRoster (src dst : Nat) (as bs : List NTerm) (gs : List Guard) : Sequent :=
  .arith dst (bs.map (NTerm.rename Nat.succ)++[.var 0]) true ::
    .arith src (as.map (NTerm.rename Nat.succ)++[.var 0]) false ::
      (gs.map (fun g=>g.shift 1)).map Guard.falseLit

theorem graphTransportRosterOf (i src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (h : ∀ env c,(∀ g∈gs,g.holds truth env)→truth src (as.map (NTerm.eval env)++[c])=true→
      truth dst (bs.map (NTerm.eval env)++[c])=true)
    (history : PR 2) (op : PR 3) (hc : ClauseProof history op (graphTransportRoster src dst as bs gs)) :
    PRAReady history op (graphTransportGuarded (B:=B) i src dst as bs gs h) := by
  unfold graphTransportGuarded
  all_goals (repeat' first
    | assumption | strip_ready_id | strip_ready_cast | apply_proof_ready
    | apply_ready_assumption | rfl | apply PRAReady.atomic | exact hc
    | simp only [graphOK_shift,Formula.neg_rename,Formula.rename,Guard.shiftFalse, List.map_map,List.map_cons,
      List.map_nil, Function.comp_def,Formula.neg_neg,graphBadBodyAt])

theorem graphTransportClauseOfModel (history : PR 2) (op : PR 3) (src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M) (c : M),
      (∀ g∈gs,(praLiteral history op g.literal).holds ν) →
      directModel history op src (termValues ν as++[c]) →
      directModel history op dst (termValues ν bs++[c])) :
    ClauseProof history op (graphTransportRoster src dst as bs gs) := by
  unfold graphTransportRoster
  let pre := Formula.arith src (as.map (NTerm.rename Nat.succ)++[.var 0]) true ::
    (gs.map (fun g=>g.shift 1)).map Guard.literal
  have e : pre.map Formula.neg=.arith src (as.map (NTerm.rename Nat.succ)++[.var 0]) false ::
      (gs.map (fun g=>g.shift 1)).map Guard.falseLit := by simp [pre, List.map_map,Guard.falseLit,Formula.neg,Function.comp_def]
  rw [←e]
  apply arithmeticImpModel history op _ pre (by trivial)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · trivial
    · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp ha
      trivial
  · intro M _ _ ν h
    have hg : ∀ g∈gs,(praLiteral history op g.literal).holds (ν ∘ Nat.succ) := by
      intro g hg
      have e : (g.shift 1).literal=g.literal.rename Nat.succ := rfl
      apply (modelArithRename ν history op g.literal (by trivial) Nat.succ).mp
      rw [←e]
      apply h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g.shift 1,List.mem_map.mpr ⟨g,hg,rfl⟩,rfl⟩)
    have h1 := (directModelRead history op src _ ν).mp (h _ List.mem_cons_self)
    apply (directModelRead history op dst (bs.map (NTerm.rename Nat.succ)++[NTerm.var 0]) ν).mpr
    have hm (xs : List NTerm) : termValues ν (xs.map (NTerm.rename Nat.succ)++[.var 0])=
        termValues (ν ∘ Nat.succ) xs++[ν 0] := by
      unfold termValues
      rw [List.map_append,List.map_map]
      congr 1
      congr 1
      funext t
      exact modelNTermRename ν t _
    rw [hm] at h1 ⊢
    exact law M (ν ∘ Nat.succ) (ν 0) hg h1

namespace PRAReady
theorem polyOpenTransport (history : PR 2) (op : PR 3) (i t : Nat) (e v k : NTerm) :
    PRAReady history op (Candidates.polyOpenTransport (B:=B) history op i t e v k) := by
  unfold Candidates.polyOpenTransport
  apply graphTransportRosterOf
  apply graphTransportClauseOfModel
  intro M _ _ ν c hg h1
  have hv := hg _ List.mem_cons_self
  have eq : polyValuePR=constructorPR 2 2 := rfl
  rw [eq] at hv
  have hv := (constructorGuardModel history op 2 2 [.num t,e] rfl v ν).mp hv
  simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 hv ⊢
  rw [directOpenM,hv] at h1
  rw [directEvalM]
  simpa only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using h1

#print axioms polyOpenTransport
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

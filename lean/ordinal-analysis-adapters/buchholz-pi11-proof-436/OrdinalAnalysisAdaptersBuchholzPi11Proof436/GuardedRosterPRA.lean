import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeRawModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCastTactic
import ParameterFreeReadersCoding.VirtualReaderClosureCore
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
def guardedShift (xs : List NTerm) : List NTerm := xs.map (NTerm.rename (fun n=>n+3))
def guardedStepRoster (step src dst : Nat) (as bs : List NTerm) (gs : List Guard) : Sequent :=
    .arith dst (guardedShift bs++[.var 0]) true :: .arith step [.var 0,.var 2,.var 1] false ::
      .arith src (guardedShift as++[.var 2]) false :: (gs.map (fun g=>g.shift 3)).map Guard.falseLit

theorem guardedRosterOf (i step src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, (∀ g∈gs,g.holds truth env) → truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true)
    (history : PR 2) (op : PR 3)
    (hc : ∀ Γ u d, PRAReady history op d → PRAReady history op (hB Γ u d))
    (hClause : ClauseProof history op (guardedStepRoster step src dst as bs gs)) :
    PRAReady history op (Closure.backwardGraphGuarded i step src dst as bs gs hB hi h) := by
  unfold Closure.backwardGraphGuarded
  apply PRAReady.weaken
  apply PRAReady.all
  apply PRAReady.mergeDisj
  apply hc
  apply PRAReady.all
  apply PRAReady.all
  apply PRAReady.weaken
  all_goals (repeat' first
    | assumption
    | strip_ready_cast
    | apply PRAReady.disj
    | apply PRAReady.weaken
    | apply PRAReady.conj
    | apply PRAReady.ex
    | apply PRAReady.identity
    | apply PRAReady.atomic
    | exact hClause
    | rfl
    | simp only [List.map_nil,List.append_nil,List.map_map,Guard.shiftFalse3,Formula.neg_rename,
        Formula.rename_comp,NTerm.rename_comp,Function.comp_def,Formula.neg_neg,graphBadBodyAt,
        Formula.rename,Formula.subst,NTerm.rename,argSub,subLift])
  all_goals simp [List.map_map,List.map_cons,List.map_append,Formula.rename,graphOK_shift,Formula.neg_rename,
    NTerm.rename_comp,Function.comp_def,Nat.succ_eq_add_one]
  all_goals refine ⟨rfl,?_,?_⟩
  · have hh := Formula.rename_comp (graphOK i dst (bs.map (NTerm.rename Nat.succ))) Nat.succ Nat.succ
    change ((graphOK i dst (bs.map (NTerm.rename Nat.succ))).rename Nat.succ).rename Nat.succ =
      (graphOK i dst (bs.map (NTerm.rename Nat.succ))).rename (fun x=>x+1+1) at hh
    rw [←hh,graphOK_shift,graphOK_shift,List.map_map,List.map_map]
    congr 2
    congr 1
    funext t
    cases t <;> rfl
  · intro a ha
    rw [Formula.rename_comp]
    congr 1
#print axioms guardedRosterOf
end ParameterFreeReaders.Buchholz.ID.Candidates

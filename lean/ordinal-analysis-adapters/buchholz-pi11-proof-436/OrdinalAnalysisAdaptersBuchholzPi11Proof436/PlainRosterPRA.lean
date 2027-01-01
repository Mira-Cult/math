import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeRawModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.GuardedClauseModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCastTactic
import ParameterFreeReadersCoding.VirtualReaderClosureCore
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem graphOK_rename2 (i dst : Nat) (xs : List NTerm) :
    (graphOK i dst xs).rename (fun x=>x+1+1)=
      graphOK i dst (xs.map (NTerm.rename (fun x=>x+1+1))) := by
  have hh := Formula.rename_comp (graphOK i dst xs) Nat.succ Nat.succ
  change ((graphOK i dst xs).rename Nat.succ).rename Nat.succ = (graphOK i dst xs).rename (fun x=>x+1+1) at hh
  rw [←hh,graphOK_shift,graphOK_shift,List.map_map]
  congr 2
  funext t
  cases t <;> rfl

theorem plainRosterOf (i step src dst : Nat) (as bs : List NTerm)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true)
    (history : PR 2) (op : PR 3)
    (hc : ∀ Γ u d, PRAReady history op d → PRAReady history op (hB Γ u d))
    (hClause : ClauseProof history op (guardedStepRoster step src dst as bs [])) :
    PRAReady history op (Closure.backwardGraph i step src dst as bs hB hi h) := by
  unfold Closure.backwardGraph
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
  all_goals try simp only [graphOK_rename2,List.map_map,Function.comp_def,NTerm.rename_comp]
  all_goals (repeat' first | rfl | apply And.intro | (intro))
  all_goals first
    | (rename_i a ha; cases a <;> rfl)
    | (congr 2; congr 1; funext a; cases a <;> rfl)
#print axioms plainRosterOf
end ParameterFreeReaders.Buchholz.ID.Candidates

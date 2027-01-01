import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RecSourcePRA
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open ParameterFreeReaders.Numeric (field)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem primRGuardModel (history : PR 2) (op : PR 3) (c : Nat) (v k b : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphGuard primRFramePR [.num c,v,k] b).literal).holds ν ↔
      (praNTerm b).val ν=packM [modelNumeral 10,modelNumeral c,slot (modelNumeral 1) ((praNTerm v).val ν),(praNTerm k).val ν] := by
  change (praLiteral history op (graphAtom primRFramePR [.num c,v,k] b)).holds ν ↔ _
  rw [graphAtomModel history op primRFramePR [.num c,v,k] rfl b ν]
  unfold primRFramePR
  rw [mkMList]
  simp only [List.map_cons,List.map_nil,fieldM,Equations.proj,modelValuationExact [.num c,v,k] ν 3 rfl,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,numeralTermM]
  change (praNTerm b).val ν = packM [modelNumeral 10,(praNTerm (.num c)).val ν,slot (modelNumeral 1) ((praNTerm v).val ν),(praNTerm k).val ν] ↔ _
  rw [numeralTermM]

theorem primValueGuardModel (history : PR 2) (op : PR 3) (c : Nat) (v w z : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphGuard (primValuePR op) [.num c,v,w] z).literal).holds ν ↔
      (praNTerm z).val ν=packM [modelNumeral 0,eval op (push (modelNumeral c) (push
        (slot (modelNumeral 1) ((praNTerm v).val ν)) (push (slot (modelNumeral 1) ((praNTerm w).val ν)) Fin.elim0)))] := by
  change (praLiteral history op (graphAtom (primValuePR op) [.num c,v,w] z)).holds ν ↔ _
  rw [graphAtomModel history op (primValuePR op) [.num c,v,w] rfl z ν]
  unfold primValuePR
  rw [mkMList]
  simp only [List.map_cons,List.map_nil,threeM,fieldM,Equations.proj,modelValuationExact [.num c,v,w] ν 3 rfl,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,numeralTermM]
  change (praNTerm z).val ν = packM [modelNumeral 0,eval op (push ((praNTerm (.num c)).val ν) (push
    (slot (modelNumeral 1) ((praNTerm v).val ν)) (push (slot (modelNumeral 1) ((praNTerm w).val ν)) Fin.elim0)))] ↔ _
  rw [numeralTermM]

namespace PRAReady
variable {B : Bank}
theorem primLeftBack (history : PR 2) (op : PR 3) (i c u : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.primLeftBack history op i c u hB hi v e k q b) := by
  unfold Closure.primLeftBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro N _ _ ν x d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have eq : primLFramePR=constructorPR 9 4 := rfl
    rw [eq] at hq
    have hq := (constructorGuardModel history op 9 4 [.num c,.num u,e,k] rfl q ν).mp hq
    have hb := (primRGuardModel history op c v k b ν).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq h1 ⊢
    rw [directRetM,hq] at h1
    rw [directStepM,h1,primLeftRM] at h2
    rw [directEvalM,hb]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem primRightBack (history : PR 2) (op : PR 3) (i c : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v w k b z : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.primRightBack history op i c hB hi v w k b z) := by
  unfold Closure.primRightBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro N _ _ ν x d l hg h1 h2
    have hb := (primRGuardModel history op c v k b ν).mp (hg _ List.mem_cons_self)
    have hz := (primValueGuardModel history op c v w z ν).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 ⊢
    rw [directRetM,hb] at h1
    rw [directStepM,h1,primRightRM] at h2
    rw [directRetM,hz]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)
#print axioms primRightBack
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

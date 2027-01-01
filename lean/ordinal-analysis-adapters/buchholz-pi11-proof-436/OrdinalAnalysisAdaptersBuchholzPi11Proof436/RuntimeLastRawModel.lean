import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeRawModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR field tag mk evalPR retPR callPR loopPR numPR three)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
local notation "m#" n => modelNumeral n

theorem varEvalRM (p : PR 3) (j e k d c : M) :
    at2 (runtimePR p) (packM [m#0,packM [m#0,j],e,k]) d=S c →
      c=packM [m#1,slot j e,k] := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    simp only [twoE,iterE,fieldM,tag,Equations.proj,finCasesOneM,push,Fin.cases_zero,slotPackM,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,headE]
    change cond (drop j e) Z (S (packM [m#1,slot j e,k])) = S c → _
    by_cases h:drop j e=Z
    · rw [h,condZ]
      intro e1; exact False.elim (Equations.nz c e1.symm)
    · rw [condNZ h]
      intro e1; exact (Equations.inj _ _ e1).symm
  · runtime_model_simp
    rw [condNZ hd]
    intro e1; exact False.elim (Equations.nz c e1.symm)

theorem threeM {n : Nat} (p : PR 3) (a b c : PR n) (v : Fin n→M) :
    eval (ParameterFreeReaders.Numeric.three p a b c) v=eval p (push (eval a v) (push (eval b v) (push (eval c v) Fin.elim0))) := by
  unfold ParameterFreeReaders.Numeric.three
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun z => Fin.elim0 z) k) j) i <;> rfl

theorem primRightRM (p : PR 3) (c v w k d : M) :
    at2 (runtimePR p) (packM [m#1,w,packM [m#10,c,slot (m#1) v,k]]) d =
      if d=Z ∧ slot (m#0) w=m#0 then
        S (packM [m#1,packM [m#0,eval p (push c (push (slot (m#1) v) (push (slot (m#1) w) Fin.elim0)))],k]) else Z := by
  unfold at2
  by_cases hd:d=Z
  · rw [hd]
    runtime_model_simp
    by_cases hs:slot (modelNumeral 0) w=modelNumeral 0
    · simp only [true_and,hs,ite_eq_left]
      rw [threeM]
      simp only [fieldM,tag,Equations.proj,finCasesOneM,push,Fin.cases_zero,slotPackM,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · simp only [true_and,hs,ite_eq_right,not_false_eq_true]
  · runtime_model_simp
    rw [condNZ hd]
    simp only [hd,false_and,ite_eq_right,not_false_eq_true]
#print axioms varEvalRM
#print axioms primRightRM
end ParameterFreeReaders.Buchholz.ID.Candidates

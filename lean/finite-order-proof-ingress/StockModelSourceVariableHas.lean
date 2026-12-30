import StockD4SourceHeight
import StockSponsorPRACells
import SourceProofTransport.Indexed.StockIndexedSourcePRTermCheck

/-! Actual original source check for one higher-sort variable in any
PRA model. Its real signed guard owner is licensed by these two precise
numeric fits, not by a guessed runtime index. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.StockModelSourceVariableHas
open StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (inc)
open StockIndexedSourcePRTermCheck (termHasPR allowed)
open StockIndexedSourcePRScope (srcField srcTag testTag levelPR termPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRScaffold (valuePR)
open StockD4LeafInfer (tag_eval tagWord)
open StockD4SourceHeight (field_raw tag_head)
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
open StockRawAppend (value_model)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem declared (sort index ctx : M) :
    at3 termHasPR (node2M 1 sort index) (S sort) ctx = O ↔
      (S sort <ₚ at1 lenPR ctx ∧ index <ₚ valAtM (S sort) ctx) := by
  let t := node2M 1 sort index
  let v := push t (push (S sort) (push ctx Fin.elim0))
  have v0 : v 0 = t := rfl
  have v1 : v 1 = S sort := rfl
  have v2 : v 2 = ctx := rfl
  have ht : eval (srcTag (.proj 0)) v = O := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = O
    rw [tag_eval,Equations.proj,v0,tag_head t (Equations.nz _)]
    change Aperture.PRA.head (node2M 1 sort index) = O
    rw [node2M,headCons,lit_one]
  have af (j : Nat) : eval (srcField (.proj 0) j) v = fieldM t (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    rw [field_raw _ _ _ (by rw [Equations.proj,v0]; exact Equations.nz _),Equations.proj,v0]
    have e := StockWordFields.field_model (M:=M) (k:=1) (.proj 0) (j+1) (push t Fin.elim0)
    rw [fieldE,Equations.proj] at e
    exact e.symm
  have a0 : eval (srcField (.proj 0) 0) v = sort := by rw [af]; exact fieldM_node2_1 ..
  have a1 : eval (srcField (.proj 0) 1) v = index := by rw [af]; exact fieldM_node2_2 ..
  have lev : eval (levelPR (.proj 0)) v = S sort := by
    unfold levelPR testTag
    rw [equalEval,ht,const_model,lit_zero,ite_eq_right oneNeZero,incE,a0]
  have need : eval (termPR (.proj 0) (inc (inc (.proj 1)))) v = S index := by
    have n0 : S (S (S sort)) ≠ Z := Equations.nz _
    have n1 : S (S (S sort)) ≠ S Z := fun e => Equations.nz _ (Equations.inj _ _ e)
    unfold termPR testTag
    simp only [equalEval,incE,Equations.zero,Equations.proj,v1,lev,ht,const_model,
      lit_zero,ite_eq_right oneNeZero,n0,n1,ite_false,ite_true,a1]
  have d : eval (valuePR (.proj 1) (.proj 2)) v = valAtM (S sort) ctx := by
    rw [value_model,Equations.proj,Equations.proj,v1,v2]
    rfl
  change eval termHasPR v = O ↔ _
  unfold termHasPR
  rw [equalEval,lev,Equations.proj,v1,ite_eq_left rfl,chooseE,subE,need,d,Equations.zero]
  by_cases h : index <ₚ valAtM (S sort) ctx
  · change S index ⊖ₚ valAtM (S sort) ctx = Z at h
    rw [h,condZ]
    change eval (allowed (.proj 1) (.proj 2)) v = O ↔ _
    unfold allowed
    rw [chooseE,subE,incE,Equations.proj,v1,oneE,Equations.proj,v2,incE,Equations.zero]
    by_cases k : S sort <ₚ at1 lenPR ctx
    · change S (S sort) ⊖ₚ at1 lenPR ctx = Z at k
      rw [k,condZ]
      exact ⟨fun _ => ⟨k,h⟩,fun _ => rfl⟩
    · change S (S sort) ⊖ₚ at1 lenPR ctx ≠ Z at k
      rw [condNZ k]
      exact ⟨fun no => False.elim (zeroNeOne no),fun yes => False.elim (k yes.1)⟩
  · change S index ⊖ₚ valAtM (S sort) ctx ≠ Z at h
    rw [condNZ h]
    exact ⟨fun no => False.elim (zeroNeOne no),fun yes => False.elim (h yes.2)⟩

#print axioms declared
end Aperture.PRA.StockModelSourceVariableHas

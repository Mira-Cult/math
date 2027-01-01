import OrdinalAnalysisAdaptersPAModel436.SourceGroundingLaws

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR termHeightPR freePR numeralRaw wordGetDPR

theorem groundRangeUpdate (a e e' x n:M)(ha:at1 formHeightPR a≠Z)
    (hu:∀ i:M,at2 wordGetDPR i e'=if i=x then n else at2 wordGetDPR i e):
    ∀ k:M,(k≤ₚx→groundRange k a e'=groundExceptRange k a e x) ∧
      (x<ₚk→groundRange k a e'=groundSub x n (groundExceptRange k a e x)):=by
  apply Aperture.PRA.Model.induction (fun k:M=>
    (k≤ₚx→groundRange k a e'=groundExceptRange k a e x) ∧
    (x<ₚk→groundRange k a e'=groundSub x n (groundExceptRange k a e x)))
    (by unfold LEq LTh;pra_matrix)
  · constructor
    · intro _;rw [groundRangeZero,groundExceptZero]
    · intro h;exact False.elim (noSuccZ _ h)
  · intro k ih
    rw [groundRangeSucc,groundExceptSucc,hu]
    by_cases hx:k=x
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl]
      constructor
      · intro h;exact False.elim (notLT x h)
      · intro _;rw [ih.1 (leR x)]
    · rw [ite_eq_right hx,ite_eq_right hx]
      constructor
      · intro h;rw [ih.1 (leTrans (leStep k) h)]
      · intro h
        have hxk:x<ₚk:=by
          rcases ltOrEq (lePred h) with l|eq
          · exact l
          · exact False.elim (hx eq.symm)
        rw [ih.2 hxk]
        exact groundSubCommute x n k _ _ (Ne.symm hx) (groundExceptValid a e x ha k)

theorem groundUpdate (a e e' x n:M)(ha:at1 formHeightPR a≠Z)
    (hu:∀ i:M,at2 wordGetDPR i e'=if i=x then n else at2 wordGetDPR i e):
    groundSub x n (groundExcept a e x)=ground a e':=by
  unfold ground groundExcept
  have h:=groundRangeUpdate a e e' x n ha hu (S a)
  rcases leOrLt (S a) x with l|l
  · rw [h.1 l]
    exact formSubAbsent _ _ _ (groundExceptValid a e x ha _)
      (groundExceptFreePreserved a e x x ha (formFreeAbove _ _ l ha) _)
  · exact (h.2 l).symm

#print axioms groundRangeUpdate
#print axioms groundUpdate
end PALogic.Spec.PA.NumericSyntax.Model

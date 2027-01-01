import OrdinalAnalysisAdaptersPAModel436.SourceGroundingConnectives
import OrdinalAnalysisAdaptersPAModel436.PAModelSubAbsent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR termHeightPR formSubPR termSubPR freePR varPR numeralRaw


attribute [local instance] Classical.propDecidable
theorem groundExceptRangeImp (a b e x:M):
    ∀ k:M,groundExceptRange k (rawImp a b) e x=
      rawImp (groundExceptRange k a e x) (groundExceptRange k b e x) := by
  apply Model.induction (fun k:M=>groundExceptRange k (rawImp a b) e x=
    rawImp (groundExceptRange k a e x) (groundExceptRange k b e x)) (by pra_matrix)
  · rw [groundExceptZero,groundExceptZero,groundExceptZero]
  · intro k ih
    rw [groundExceptSucc,groundExceptSucc,groundExceptSucc,ih]
    by_cases z:k=x
    · rw [ite_eq_left z,ite_eq_left z,ite_eq_left z]
    · rw [ite_eq_right z,ite_eq_right z,ite_eq_right z];exact subImp ..

theorem groundExceptImp (a b e x:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):
    groundExcept (rawImp a b) e x=rawImp (groundExcept a e x) (groundExcept b e x) := by
  unfold groundExcept
  rw [groundExceptRangeImp]
  have h1:a<ₚS (rawImp a b):=leSucc (leTrans (fstSmall a b) (sndSmall _ _))
  have h2:b<ₚS (rawImp a b):=leSucc (leTrans (sndSmall a b) (sndSmall _ _))
  rw [groundExceptAt a e x _ ha h1,groundExceptAt b e x _ hb h2]

/-- An absent excluded variable makes the actual masked and unmasked
grounding computations identical, including when the cutoff lies below
the excluded index. -/
theorem groundExceptAbsent (a e x:M)(ha:at1 formHeightPR a≠Z)(hf:at2 freePR a x=Z):groundExcept a e x=ground a e:=by
  have u:∀ i:M,at2 wordGetDPR i e=if i=x then at2 wordGetDPR x e else at2 wordGetDPR i e:=by intro i;by_cases h:i=x;rw [h,ite_eq_left rfl];rw [ite_eq_right h]
  have h:=groundRangeUpdate a e e x (at2 wordGetDPR x e) ha u (S a)
  unfold groundExcept ground
  rcases leOrLt (S a) x with l|l
  · exact (h.1 l).symm
  · rw [h.2 l]
    symm
    exact formSubAbsent _ _ _ (groundExceptValid a e x ha _) (groundExceptFreePreserved a e x x ha hf _)


#print axioms groundExceptImp
#print axioms groundExceptAbsent
end PALogic.Spec.PA.NumericSyntax.Model

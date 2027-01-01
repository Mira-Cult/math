import OrdinalAnalysisAdaptersPAModel436.SourceGroundingUpdate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Packed.WordIndex Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.NumericSyntax
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR formSubPR

theorem groundRangeAt (a e k:M)(ha:at1 formHeightPR a≠Z)(h:a<ₚk):
    groundRange k a e=ground a e:=by
  unfold ground
  have q:=groundRangeStable a e (S a) ha (leR (S a)) (k⊖ₚS a)
  rw [invSub _ _ h] at q;exact q

theorem groundExceptAt (a e x k:M)(ha:at1 formHeightPR a≠Z)(h:a<ₚk):
    groundExceptRange k a e x=groundExcept a e x:=by
  unfold groundExcept
  have q:=groundExceptStable a e x (S a) ha (leR (S a)) (k⊖ₚS a)
  rw [invSub _ _ h] at q;exact q

theorem groundImp (a b e:M)(ha:at1 formHeightPR a≠Z)(hb:at1 formHeightPR b≠Z):
    ground (rawImp a b) e=rawImp (ground a e) (ground b e):=by
  unfold ground
  rw [groundRangeImp]
  have h1:a<ₚS (rawImp a b):=leSucc (leTrans (fstSmall a b) (sndSmall _ _))
  have h2:b<ₚS (rawImp a b):=leSucc (leTrans (sndSmall a b) (sndSmall _ _))
  rw [groundRangeAt a e _ ha h1,groundRangeAt b e _ hb h2]

theorem groundNeg (a e:M)(ha:at1 formHeightPR a≠Z):
    ground (rawNeg a) e=rawNeg (ground a e):=by
  unfold ground
  rw [groundRangeNeg,groundRangeAt a e _ ha (leSucc (sndSmall _ _))]

theorem groundAll (x a e:M)(ha:at1 formHeightPR a≠Z):
    ground (rawAll x a) e=rawAll x (groundExcept a e x):=by
  unfold ground
  rw [groundRangeAll,groundExceptAt a e x _ ha (leSucc (leTrans (sndSmall x a) (sndSmall _ _)))]

#print axioms groundImp
#print axioms groundNeg
#print axioms groundAll
end PALogic.Spec.PA.NumericSyntax.Model

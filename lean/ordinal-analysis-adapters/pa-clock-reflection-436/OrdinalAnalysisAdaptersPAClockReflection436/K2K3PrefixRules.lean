import OrdinalAnalysisAdaptersPAClockReflection436.K2K3Core
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Every actual principal of the K2 prefix is present in the exact
retained side sequent. The final two conditional branches are visited
only when earlier branches do not already close by identity. -/
theorem k2PrefixRules (p q r w i j:M)(h:member (Signed.rawPos (impN (impN p (impN q r)) (impN (impN p q) (impN p r)))) w):
    let A:=impN p (impN q r)
    let B:=impN p q
    let C:=impN p r
    let w0:=disjExtend (impN A (impN B C)) w
    let w1:=disjExtend (impN B C) w0
    let w2:=disjExtend C w1
    let w3:=conjExtend A w2 i
    let w4:=conjExtend (impN q r) w3 j
    member (Signed.rawPos (impN A (impN B C))) w ∧
    member (Signed.rawPos (impN B C)) w0 ∧
    member (Signed.rawPos C) w1 ∧
    member (Signed.rawNeg A) w2 ∧
    (i≠Z→member (Signed.rawNeg (impN q r)) w3) ∧
    (i≠Z→j=Z→member (Signed.rawNeg B) w4):=by
  dsimp only
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [disjExtendImp,disjExtendImp,disjExtendImp]
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))
  · intro hi;rw [conjExtendImp,ite_eq_right hi];exact memberHead _ _
  · intro hi hj;rw [conjExtendImp,ite_eq_left hj,conjExtendImp,ite_eq_right hi,disjExtendImp,disjExtendImp]
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))

theorem k3PrefixRules (p q w i:M)(h:member (Signed.rawPos (impN (impN (negN q) (negN p)) (impN p q))) w):
    let A:=impN (negN q) (negN p)
    let B:=impN p q
    let w0:=disjExtend (impN A B) w
    let w1:=disjExtend B w0
    let w2:=conjExtend A w1 i
    member (Signed.rawPos (impN A B)) w ∧
    member (Signed.rawPos B) w0 ∧
    member (Signed.rawNeg A) w1 ∧
    (i=Z→member (Signed.rawPos (negN q)) w2) ∧
    (i≠Z→member (Signed.rawNeg (negN p)) w2):=by
  dsimp only
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [disjExtendImp,disjExtendImp];exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · intro hi;rw [conjExtendImp,ite_eq_left hi];exact memberHead _ _
  · intro hi;rw [conjExtendImp,ite_eq_right hi];exact memberHead _ _
#print axioms k2PrefixRules
#print axioms k3PrefixRules
end PALogic.Spec.PA.Signed.Identity

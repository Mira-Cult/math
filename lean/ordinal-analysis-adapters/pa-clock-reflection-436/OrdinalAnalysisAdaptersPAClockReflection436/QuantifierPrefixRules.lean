import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Every local universal-distribution rule uses the indicated literal
principal in the actual retained sequent. In particular the final
negative implication is exactly the substitution of the original
implication; no logical-equivalence shortcut replaces its code. -/
theorem allDistPrefixRules (x p q w i:M)(h:member (Signed.rawPos (impN (allN x (impN p q)) (impN (allN x p) (allN x q)))) w):
    let A:=allN x (impN p q)
    let B:=allN x p
    let C:=allN x q
    let w0:=disjExtend (impN A (impN B C)) w
    let w1:=disjExtend (impN B C) w0
    let w2:=quantExtend (Signed.rawPos C) w1 i
    let w3:=quantExtend (Signed.rawNeg B) w2 i
    let w4:=quantExtend (Signed.rawNeg A) w3 i
    member (Signed.rawPos (impN A (impN B C))) w ∧
    member (Signed.rawPos (impN B C)) w0 ∧
    member (Signed.rawPos C) w1 ∧
    member (Signed.rawNeg B) w2 ∧
    member (Signed.rawNeg A) w3 ∧
    member (Signed.rawNeg (impN (instRaw x p i) (instRaw x q i))) w4:=by
  dsimp only
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [quantExtendPos,disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
  · rw [quantExtendNeg,quantExtendPos,disjExtendImp,disjExtendImp]
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))
  · rw [quantExtendNeg,instRawImp];exact memberHead _ _

theorem allVacuousPrefixRules (x p w:M)(h:member (Signed.rawPos (impN p (allN x p))) w):
    member (Signed.rawPos (impN p (allN x p))) w∧member (Signed.rawPos (allN x p)) (disjExtend (impN p (allN x p)) w):=by
  refine ⟨h,?_⟩;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)
#print axioms allDistPrefixRules
#print axioms allVacuousPrefixRules
end PALogic.Spec.PA.Signed.Identity

import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofValidity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR formHeightPR memberPR' logicalSizePR
def idCheckPR :PR 1:=
  let a:=formP
  let w:=seqP
  let ph:=phaseP
  let r:=two principalPR (positivePR a) replyP
  let t:=one first r
  chooseZero (one formHeightPR a) .zero
    (eqIf (two memberPR' (positivePR a) w) (constant 1)
      (eqIf (two memberPR' (negativePR a) w) (constant 1)
        (chooseZero ph (constant 1)
          (eqIf ph (constant 1)
            (chooseZero t .zero
              (eqIf (two memberPR' (lhsView r) w) (constant 1)
                (eqIf t (constant 2) (eqIf (two memberPR' (rhsView r) w) (constant 1) (constant 1) .zero) (constant 1)) .zero))
            .zero)) .zero) .zero)
def identityAdmitted (p:M):Prop:=at1 idCheckPR p=O
private theorem condIf (a b c:M):cond a b c=if a=Z then b else c := by
  by_cases h:a=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [condNZ h,ite_eq_right h]
theorem identityAdmittedExact (p:M):identityAdmitted p↔validIdentity p := by
  unfold identityAdmitted idCheckPR at1
  rw [chooseE,oneE]
  change cond (at1 formHeightPR (formM p)) _ _=O↔_
  rw [condIf]
  by_cases hf:at1 formHeightPR (formM p)=Z
  · rw [ite_eq_left hf,Equations.zero]
    simp [validIdentity,hf,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [ite_eq_right hf,eqIfE']
    simp only [twoE,positivePR,pairE,Equations.zero,constE]
    change (if member (rawPos (formM p)) (seqM p) then _ else (Z:M))=O↔_
    by_cases mp:member (rawPos (formM p)) (seqM p)
    · rw [ite_eq_left mp,eqIfE']
      simp only [twoE,negativePR,pairE,constE,Equations.zero]
      change (if member (rawNeg (formM p)) (seqM p) then _ else (Z:M))=O↔_
      by_cases mn:member (rawNeg (formM p)) (seqM p)
      · rw [ite_eq_left mn,chooseE]
        change cond (phM p) _ _=O↔_
        rw [condIf]
        by_cases z:phM p=Z
        · rw [ite_eq_left z,constE]
          simp [validIdentity,hf,mp,mn,z,show (Z:M)≠O from fun e=>Equations.nz _ e.symm];rfl
        · rw [ite_eq_right z,eqIfE',constE,Equations.zero]
          change (if phM p=O then _ else (Z:M))=O↔_
          by_cases o:phM p=O
          · simp only [ite_eq_left o,chooseE,oneE,fE,twoE,positivePR,pairE,Equations.zero]
            change cond (F (positiveView p)) _ _=O↔_
            rw [condIf]
            by_cases rz:F (positiveView p)=Z
            · rw [ite_eq_left rz]
              simp [validIdentity,positivePending,hf,mp,mn,o,rz,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
            · rw [ite_eq_right rz,eqIfE']
              simp only [twoE,lhsView,oneE,fE,gE,positivePR,pairE,Equations.zero,constE]
              change (if member (F (G (positiveView p))) (seqM p) then _ else (Z:M))=O↔_
              by_cases m:member (F (G (positiveView p))) (seqM p)
              · rw [ite_eq_left m,eqIfE']
                simp only [oneE,fE,twoE,positivePR,pairE,Equations.zero,constE]
                change (if F (positiveView p)=lit 2 then _ else (lit 1:M))=O↔_
                by_cases two:F (positiveView p)=lit 2
                · rw [ite_eq_left two,eqIfE']
                  simp only [twoE,rhsView,oneE,gE,positivePR,pairE,Equations.zero,constE]
                  change (if member (G (G (positiveView p))) (seqM p) then (O:M) else Z)=O↔_
                  by_cases mr:member (G (G (positiveView p))) (seqM p) <;>
                    simp [validIdentity,positivePending,hf,mp,mn,o,rz,m,two,mr,show (Z:M)≠O from fun e=>Equations.nz _ e.symm,show (lit 2:M)≠Z from Equations.nz _]
                · rw [ite_eq_right two]
                  simp [validIdentity,positivePending,hf,mp,mn,o,rz,m,two];rfl
              · rw [ite_eq_right m]
                simp [validIdentity,positivePending,hf,mp,mn,o,rz,m,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
          · rw [ite_eq_right o]
            simp [validIdentity,hf,mp,mn,z,o,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
      · rw [ite_eq_right mn]
        simp [validIdentity,hf,mp,mn,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [ite_eq_right mp]
      simp [validIdentity,hf,mp,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem identityStartAdmitted (a w:M)(h:at1 formHeightPR a≠Z):identityAdmitted (at2 startPR a w):=
  (identityAdmittedExact _).mpr (startValid a w h)
theorem identityStepAdmitted (p i:M)(h:identityAdmitted p)(nz:F (ruleM p i)≠Z):
    identityAdmitted (nextM p i)∧countM (nextM p i)<ₚcountM p := by
  have q:=identityStepPreserve p i ((identityAdmittedExact _).mp h) nz
  exact ⟨(identityAdmittedExact _).mpr q.1,q.2⟩
#print axioms identityAdmittedExact
#print axioms identityStepAdmitted
end PALogic.Spec.PA.Signed.Identity

import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCases
import OrdinalAnalysisAdaptersPAClockReflection436.CutOrientationCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem properOrdinalNZ (leaf:PR 1)(p:M)(h:properCore leaf p):ordM p≠Z := by
  have f:=(properCoreFields _ _ h).2.1
  intro z
  rw [z,lessZeroRight] at f
  exact Equations.nz _ f.symm

theorem properLeafIntro (leaf:PR 1)(p:M)(t:tM p=lit 7)(h:at1 leaf p=O)
    (v:validM (ordM p)=O)(big:lessM (consN Z Z) (ordM p)=O)(a:accM p=Z∨accM p=O):
    properCore leaf p := by
  apply (properCoreRoster _ _).mpr
  refine ⟨v,big,a,.inr (.inr (.inr (.inr (.inr (.inr ?_)))))⟩
  simp only [checkedLeafG,holdsM,oneBit,Equations.proj]
  have a7:at1 (constant 7) p=lit 7:=by unfold at1;rw [constE]
  have a1:at1 (constant 1) p=O:=by unfold at1;rw [constE];rfl
  rw [a7,a1]
  exact ⟨t,h⟩

theorem properPadInverted (leaf:PR 1)(i A l r:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)
    (tags:viewTag (flipM A) i=O∨viewTag (flipM A) i=lit 3∨viewTag (flipM A) i=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O):
    properCore leaf (atPad i A l r) := by
  rw [padInvertedExact]
  let p:=logicalInvert i (flipM A) l
  let s:=at2 padLeftReceiptPR (ordM l) (ordM r)
  have hp:=properInvertIntro leaf i (flipM A) l hl (flipValid _ v) tags
  change properCore leaf (actualAcc Z s p)
  have vi:ordM p=ordM l:=(logicalInvertFields _ _ _).2.1
  let k:=guardBase (accEnd Z (endM p)) (accM p)
  have info:=padLeftReceiptInfo (ordM l) (ordM r) k
    (properCoreFields _ _ hr).1 (properOrdinalNZ _ _ hr) mesh
  apply properAccIntro leaf Z s p _ hp
  rw [vi]
  exact info

theorem properResourceCut (leaf:PR 1)(i A l r:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (univ:viewTag (flipM A) i=lit 3)(mesh:validM (appendM (ordM l) (ordM r))=O):
    properCore leaf (rResourceChild i A l r) := by
  rw [rResourceExact]
  apply properCutIntro leaf
  · exact properPadInverted _ _ _ _ _ hl hr v (.inr (.inl univ)) mesh
  · exact properReduceIntro _ _ _ _ hl hr v degree tags mesh
  · apply (signedValidExact _).mpr
    exact .inr (.inl (fstPair _ _))
  · exact (padInvertedFields i A l r Z (properCoreFields _ _ hr).1 (properOrdinalNZ _ _ hr) mesh).2.1

theorem properMatrixCut (leaf:PR 1)(A l r:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O):
    properCore leaf (rMatrixChild A l r) := by
  rw [rMatrixExact]
  let p:=logicalReduceM A l r
  let top:=appendM (ordM p) (consN Z Z)
  let s:=Aperture.PRA.LiteralDiagonal.StepDown.identityReceipt top
  change properCore leaf (actualAcc Z s p)
  have hp:=properReduceIntro leaf A l r hl hr v degree tags mesh
  have h:=Aperture.PRA.LiteralDiagonal.StepDown.identityInfo top (appendOneValid _ (properCoreFields _ _ hp).1)
  exact properAccIntro _ _ _ _ top hp ⟨h.1,h.2.1,h.2.2.1,by rw [h.2.2.2];exact leZ _⟩

theorem properUnaryChild (leaf:PR 1)(i A l r j:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (inv:viewTag (flipM A) i=O∨viewTag (flipM A) i=lit 3∨viewTag (flipM A) i=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O):
    properCore leaf (rUnaryChild i A l r j) := by
  rw [rUnaryChildExact]
  by_cases z:j=Z
  · rw [ite_eq_left z];exact properPadInverted _ _ _ _ _ hl hr v inv mesh
  · rw [ite_eq_right z];exact properReduceIntro _ _ _ _ hl hr v degree tags mesh

theorem properECut (leaf:PR 1)(A l r:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(hi:cutRank A≠Z)
    (eq:ordM l=ordM r):properCore leaf (eCutOrient A l r) := by
  have tags:=orientedTag A v hi
  have dv:Z<ₚcutRank A:=by rw [← pos hi];exact leSucc (leZ _)
  have le:=properEliminateIntro leaf l hl
  have re:=properEliminateIntro leaf r hr
  rw [eCutOrientExact]
  by_cases s:swapCut A
  · rw [ite_eq_left s,eCutOfExact]
    unfold orientedShape orientedFormula at tags
    rw [ite_eq_left s] at tags
    exact properReduceIntro leaf _ _ _ re le (flipValid _ v)
      (by rw [cutRankFlip _ v];exact dv) tags
      (eCutOfMesh _ _ eq.symm (properCoreFields _ _ hr).1)
  · rw [ite_eq_right s,eCutOfExact]
    unfold orientedShape orientedFormula at tags
    rw [ite_eq_right s] at tags
    exact properReduceIntro leaf _ _ _ le re v dv tags (eCutOfMesh _ _ eq (properCoreFields _ _ hl).1)
#print axioms properPadInverted
#print axioms properResourceCut
#print axioms properMatrixCut
#print axioms properECut
end PALogic.Spec.PA.Signed.Preproof

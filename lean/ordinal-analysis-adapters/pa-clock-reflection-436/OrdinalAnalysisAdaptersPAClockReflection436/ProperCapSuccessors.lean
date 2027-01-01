import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem capPadInverted (cap leaf:PR 1)(i A l r c:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)
    (tags:viewTag (flipM A) i=O∨viewTag (flipM A) i=lit 3∨viewTag (flipM A) i=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O)
    (hi:i≤ₚc)(hc:coreCap cap l≤ₚc)(hb:F (branchOf (flipM A) i)≠lit 3):
    coreCap cap (atPad i A l r)≤ₚc := by
  have hp:=properPadInverted leaf i A l r hl hr v tags mesh
  rw [padInvertedExact] at hp ⊢
  exact capLogicalAcc cap leaf Z _ _ c hp (by rw [predZ];exact leZ _)
    (capLogicalInvert _ _ _ _ _ _ (properInvertIntro leaf i _ l hl (flipValid _ v) tags) hi hc hb)

theorem capResourceChild (cap leaf:PR 1)(i A l r c:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (univ:viewTag (flipM A) i=lit 3)(mesh:validM (appendM (ordM l) (ordM r))=O)
    (hi:i≤ₚc)(hc1:coreCap cap l≤ₚc)(hc2:coreCap cap r≤ₚc)(hb:F (branchOf (flipM A) i)≠lit 3):
    coreCap cap (rResourceChild i A l r)≤ₚc := by
  have hp:=properResourceCut leaf i A l r hl hr v degree tags univ mesh
  rw [rResourceExact] at hp ⊢
  apply capLogicalCut cap leaf _ _ _ c hp
  · unfold cutResourceIndex
    rw [fstPair,ite_eq_left (.inl rfl),sndPair]
    exact hi
  · exact capPadInverted _ _ _ _ _ _ _ hl hr v (.inr (.inl univ)) mesh hi hc1 hb
  · exact capLogicalReduce _ _ _ _ _ _ (properReduceIntro leaf A l r hl hr v degree tags mesh) hc1 hc2

theorem capMatrixChild (cap leaf:PR 1)(A l r c:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O)
    (hc1:coreCap cap l≤ₚc)(hc2:coreCap cap r≤ₚc):coreCap cap (rMatrixChild A l r)≤ₚc := by
  have hp:=properMatrixCut leaf A l r hl hr v degree tags mesh
  rw [rMatrixExact] at hp ⊢
  exact capLogicalAcc cap leaf Z _ _ c hp (by rw [predZ];exact leZ _)
    (capLogicalReduce _ _ _ _ _ _ (properReduceIntro leaf A l r hl hr v degree tags mesh) hc1 hc2)

theorem capUnaryChild (cap leaf:PR 1)(i A l r j c:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (inv:viewTag (flipM A) i=O∨viewTag (flipM A) i=lit 3∨viewTag (flipM A) i=lit 5)
    (mesh:validM (appendM (ordM l) (ordM r))=O)
    (hi:i≤ₚc)(hc1:coreCap cap l≤ₚc)(hc2:coreCap cap r≤ₚc)(hb:F (branchOf (flipM A) i)≠lit 3):
    coreCap cap (rUnaryChild i A l r j)≤ₚc := by
  rw [rUnaryChildExact]
  by_cases z:j=Z
  · rw [ite_eq_left z];exact capPadInverted _ _ _ _ _ _ _ hl hr v inv mesh hi hc1 hb
  · rw [ite_eq_right z];exact capLogicalReduce _ _ _ _ _ _
      (properReduceIntro leaf A l r hl hr v degree tags mesh) hc1 hc2

theorem capECut (cap leaf:PR 1)(A l r c:M)
    (hl:properCore leaf l)(hr:properCore leaf r)(v:signedValid A)(hi:cutRank A≠Z)
    (eq:ordM l=ordM r)(hc1:coreCap cap l≤ₚc)(hc2:coreCap cap r≤ₚc):
    coreCap cap (eCutOrient A l r)≤ₚc := by
  have hp:=properECut leaf A l r hl hr v hi eq
  have lc:=capLogicalEliminate cap leaf l c (properEliminateIntro leaf l hl) hc1
  have rc:=capLogicalEliminate cap leaf r c (properEliminateIntro leaf r hr) hc2
  rw [eCutOrientExact] at hp ⊢
  by_cases s:swapCut A
  · rw [ite_eq_left s,eCutOfExact] at hp ⊢
    exact capLogicalReduce _ _ _ _ _ _ hp rc lc
  · rw [ite_eq_right s,eCutOfExact] at hp ⊢
    exact capLogicalReduce _ _ _ _ _ _ hp lc rc
#print axioms capPadInverted
#print axioms capResourceChild
#print axioms capMatrixChild
#print axioms capUnaryChild
#print axioms capECut
end PALogic.Spec.PA.Signed.Preproof

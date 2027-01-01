import OrdinalAnalysisAdaptersPAClockReflection436.LogicalCutDegree
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExistential
import OrdinalAnalysisAdaptersPAClockReflection436.MeshAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo eUnaryReceiptInfo eCutReceiptInfo eExistentialReceiptInfo twoRepeatValid singletonValid)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def eCutOfPR :PR 3 :=
  three logicalReducePR (.proj 0) (one eliminatePR (.proj 1)) (one eliminatePR (.proj 2))
def eCutOf (A l r:M):M:=at3 eCutOfPR A l r
theorem eCutOfExact (A l r:M):eCutOf A l r=logicalReduceM A (eliminate l) (eliminate r) := by
  unfold eCutOf eCutOfPR at3
  rw [Aperture.PRA.Packed.Parametric.threeEActual]
  simp only [oneE,Equations.proj]
  rfl
theorem eCutOfEnd (A l r p:M)
    (hl:unaryIntro (flipM A) (endM p) (endM l))(hr:unaryIntro A (endM p) (endM r)):
    subSeq (endM (eCutOf A l r)) (endM (eliminate p)) := by
  rw [eCutOfExact,(logicalReduceFields _ _ _).1]
  unfold eliminate
  rw [(eliminateFields l).1,(eliminateFields r).1,(eliminateFields p).1]
  intro b hb
  rcases (memberCut _ _ _ _).mp hb with ⟨h,ne⟩|⟨h,ne⟩
  · exact ((memberCons _ _ _).mp (hl b h)).resolve_left (fun q=>ne q.symm)
  · exact ((memberCons _ _ _).mp (hr b h)).resolve_left (fun q=>ne q.symm)
theorem eCutOfDegree (A l r p:M)(hA:cutRank A≤ₚcutM p)(hl:cutM l≤ₚcutM p)(hr:cutM r≤ₚcutM p):
    cutM (eCutOf A l r)≤ₚcutM (eliminate p) := by
  rw [eCutOfExact,(logicalReduceFields _ _ _).2.2.1]
  unfold eliminate
  rw [(eliminateFields l).2.2.1,(eliminateFields r).2.2.1,(eliminateFields p).2.2.1]
  apply (normMaxLe _ _ _).mpr
  exact ⟨predMono _ _ hA,(normMaxLe _ _ _).mpr ⟨predMono _ _ hl,predMono _ _ hr⟩⟩

theorem eCutOfOrdinal (A l r:M)(h:ordM l=ordM r):
    ordM (eCutOf A l r)=consN (ordM l) (consN (ordM l) Z) := by
  rw [eCutOfExact,(logicalReduceFields _ _ _).2.1]
  unfold eliminate
  rw [(eliminateFields l).2.1,(eliminateFields r).2.1,←h,
    plusCons (ordM l) Z (consN (ordM l) Z) (show consN (ordM l) Z≠Z from Equations.nz _),headCons,lessIrreflexive,ite_eq_left rfl,plusZeroLeft]
theorem eCutOfMesh (l r:M)(h:ordM l=ordM r)(v:validM (ordM l)=O):
    validM (appendM (ordM (eliminate l)) (ordM (eliminate r)))=O := by
  unfold eliminate
  rw [(eliminateFields l).2.1,(eliminateFields r).2.1,←h,appendCons,appendZero]
  exact twoRepeatValid _ v

/-- E's actual high-cut local rule: exact child, end inclusion and
degree above, now genuine original step-down receipt with the
required successor of the actual child ordinal. -/
theorem eCutOfReceipt (s A l r p k:M)(h:ReceiptInfo s (ordM p) (appendM (ordM l) (consN Z Z)) k)
    (eq:ordM l=ordM r)(v:validM (ordM l)=O)(hk:lit 2≤ₚk):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.eCutReceiptPR s (ordM l))
      (ordM (eliminate p)) (appendM (ordM (eCutOf A l r)) (consN Z Z)) k := by
  rw [eCutOfOrdinal _ _ _ eq]
  unfold eliminate
  rw [(eliminateFields p).2.1]
  exact eCutReceiptInfo _ _ _ _ h v hk

/-- Non-cut or rank-zero cut: E keeps the actual rule and applies
to its selected premise. The ordinary local ordinal debt is exact. -/
theorem ePassDegree (p child:M)(h:cutM child≤ₚcutM p):
    cutM (eliminate child)≤ₚcutM (eliminate p) := by
  unfold eliminate
  rw [(eliminateFields child).2.2.1,(eliminateFields p).2.2.1]
  exact predMono _ _ h
theorem ePassEnd (p child b:M)(h:unaryIntro b (endM p) (endM child)):
    unaryIntro b (endM (eliminate p)) (endM (eliminate child)) := by
  unfold eliminate
  rw [(eliminateFields p).1,(eliminateFields child).1]
  exact h
theorem ePassReceipt (s p child k:M)
    (h:ReceiptInfo s (ordM p) (appendM (ordM child) (consN Z Z)) k)
    (v:validM (ordM child)=O)(hk:O≤ₚk):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.eUnaryReceiptPR s (ordM child))
      (ordM (eliminate p)) (appendM (ordM (eliminate child)) (consN Z Z)) k := by
  unfold eliminate
  rw [(eliminateFields p).2.1,(eliminateFields child).2.1]
  exact eUnaryReceiptInfo _ _ _ _ h v hk
theorem ePassExistentialReceipt (s p child k:M)
    (h:ReceiptInfo s (ordM p) (appendM (appendM (ordM child) (consN Z Z)) (consN Z Z)) k)
    (v:validM (ordM child)=O)(nz:ordM child≠Z)(hk:O≤ₚk):
    ReceiptInfo (at2 Aperture.PRA.LiteralDiagonal.StepDown.eExistentialReceiptPR s (ordM child))
      (ordM (eliminate p)) (appendM (appendM (ordM (eliminate child)) (consN Z Z)) (consN Z Z)) k := by
  unfold eliminate
  rw [(eliminateFields p).2.1,(eliminateFields child).2.1]
  exact eExistentialReceiptInfo _ _ _ _ h v nz hk
#print axioms eCutOfEnd
#print axioms eCutOfDegree
#print axioms eCutOfMesh
#print axioms eCutOfReceipt
#print axioms ePassEnd
#print axioms ePassReceipt
#print axioms ePassExistentialReceipt
end PALogic.Spec.PA.Signed.Preproof

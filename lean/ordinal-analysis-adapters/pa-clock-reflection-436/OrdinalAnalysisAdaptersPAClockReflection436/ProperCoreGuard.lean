import OrdinalAnalysisAdaptersPAClockReflection436.GuardReady
import OrdinalAnalysisAdaptersPAClockReflection436.CutOrientation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def largeOrdinalG : BoundedReceiptGuard := oneBit (two rawLess (inc (pair .zero .zero)) ordP)
def logicalCutG : BoundedReceiptGuard :=
  .both (.equal tag (constant 3)) (.both (.prior leftP) (.both (.prior rightP)
    (.both (oneBit (one signedValidPR dataP))
      (.both (.equal (one ordP leftP) (one ordP rightP)) (eqSelf (three logicalCutPR dataP leftP rightP))))))
def logicalInvTag : PR 1:=one first (two principalPR dataP auxP)
def logicalInversionG : BoundedReceiptGuard :=
  .both (.equal tag (constant 4)) (.both (.prior leftP)
    (.both (oneBit (one signedValidPR dataP))
      (.both (.either (.equal logicalInvTag (constant 1)) (.either (.equal logicalInvTag (constant 3)) (.equal logicalInvTag (constant 5))))
        (eqSelf (three logicalInvertPR auxP dataP leftP)))))
def logicalRedTag :PR 1:=one first (two principalPR dataP .zero)
def logicalReductionG : BoundedReceiptGuard :=
  .both (.equal tag (constant 5)) (.both (.prior leftP) (.both (.prior rightP)
    (.both (oneBit (one signedValidPR dataP))
      (.both (.less .zero (one cutRankPR dataP))
        (.both (.either (.equal logicalRedTag (constant 2)) (.either (.equal logicalRedTag (constant 4)) (.equal logicalRedTag (constant 5))))
          (.both (oneBit (one validCode (two appendPR (one ordP leftP) (one ordP rightP))))
            (eqSelf (three logicalReducePR dataP leftP rightP))))))))
def logicalEliminationG : BoundedReceiptGuard :=
  .both (.equal tag (constant 6)) (.both (.prior leftP) (eqSelf (one eliminatePR leftP)))
def checkedLeafG (leaf :PR 1):BoundedReceiptGuard :=
  .both (.equal tag (constant 7)) (oneBit leaf)

/-- Core grammar for proper finite preproof terms using the actual
metadata fields. All recursive proof references are earlier literal
numerical codes. Source-leaf admission is supplied only at tag 7;
the rest of the grammar is closed and independent of that checker. -/
def properCoreGuard (leaf:PR 1):BoundedReceiptGuard :=
  .both (oneBit (one validCode ordP)) (.both largeOrdinalG
    (.both (.either (.equal accP .zero) (.equal accP (constant 1)))
      (.either resourceAxG (.either accG (.either logicalCutG
        (.either logicalInversionG (.either logicalReductionG (.either logicalEliminationG (checkedLeafG leaf)))))))))
def properCorePR (leaf:PR 1):PR 1:=(properCoreGuard leaf).accepts
def properCore (leaf:PR 1)(p:M):Prop:=at1 (properCorePR leaf) p=O
theorem properCoreLocal (leaf:PR 1)(p:M):
    properCore leaf p↔holdsM (properCore leaf) (.proj 0) p (properCoreGuard leaf) :=
  acceptsLocalModel _ _
theorem properCoreFields (leaf:PR 1)(p:M)(h:properCore leaf p):
    validM (ordM p)=O∧lessM (consN Z Z) (ordM p)=O∧(accM p=Z∨accM p=O) := by
  have H:=(properCoreLocal leaf p).mp h
  simp only [properCoreGuard,largeOrdinalG,holdsM,oneBit,oneE,twoE,Equations.proj,Equations.zero,constE,incE,pairE] at H
  unfold at1 at H
  simp only [oneE,twoE,Equations.proj,Equations.zero,constE,incE,pairE] at H
  exact ⟨H.1,H.2.1,H.2.2.1⟩

/-- Exact inversion of the core constructor roster: admission is
a local Boolean guard on finite code, not semantic well-foundedness
or a supplied premise that says the code already denotes a proof. -/
theorem properCoreRoster (leaf:PR 1)(p:M):properCore leaf p↔
    validM (ordM p)=O∧lessM (consN Z Z) (ordM p)=O∧(accM p=Z∨accM p=O)∧
    (holdsM (properCore leaf) (.proj 0) p resourceAxG∨
     holdsM (properCore leaf) (.proj 0) p accG∨
     holdsM (properCore leaf) (.proj 0) p logicalCutG∨
     holdsM (properCore leaf) (.proj 0) p logicalInversionG∨
     holdsM (properCore leaf) (.proj 0) p logicalReductionG∨
     holdsM (properCore leaf) (.proj 0) p logicalEliminationG∨
     holdsM (properCore leaf) (.proj 0) p (checkedLeafG leaf)) := by
  rw [properCoreLocal]
  simp only [properCoreGuard,largeOrdinalG,holdsM,oneBit,oneE,twoE,Equations.proj,Equations.zero,constE,incE,pairE]
  unfold at1
  simp only [oneE,twoE,Equations.proj,Equations.zero,constE,incE,pairE]
  rfl

/-- Both actual preproof reference fields are strictly below their
metadata's code when the constructor tag is positive. -/
theorem coreLeftLt (t e o c a d u l r:M)(ht:Z<ₚt):l<ₚnodeM t e o c a d u l r := by
  unfold nodeM
  exact leTrans (leSucc (leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _)
    (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _))))))))
    (Aperture.PRA.LiteralDiagonal.StepDown.payloadLt _ _ ht)
theorem coreRightLt (t e o c a d u l r:M)(ht:Z<ₚt):r<ₚnodeM t e o c a d u l r := by
  unfold nodeM
  exact leTrans (leSucc (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _)
    (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _))))))))
    (Aperture.PRA.LiteralDiagonal.StepDown.payloadLt _ _ ht)
#print axioms properCoreLocal
#print axioms properCoreFields
#print axioms properCoreRoster
#print axioms coreLeftLt
#print axioms coreRightLt
end PALogic.Spec.PA.Signed.Preproof

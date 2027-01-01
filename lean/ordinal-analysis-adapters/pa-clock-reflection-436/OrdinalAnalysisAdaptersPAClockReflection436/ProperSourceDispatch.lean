import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceMPHandoff
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedGen
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPCutBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

/-- These are the live original source branches presently supplied by
the two ground-proof decompositions. Additional source constructors
extend this family separately. -/
def sourceTag {k:Nat}(s:PR k):PR k:=one first (one second (one MP.proofP s))
def mpState {k:Nat}(s:PR k):PR k:=pair .zero s

def partialRulePR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let t:=one familyP p
  let s:=one stateP p
  chooseZero t (chooseZero (sourceTag s)
      (two NormalizedMP.rulePR (mpState s) i) (two NormalizedGen.rulePR s i))
    (two NormalizedMP.rulePR s i)
def partialPredPR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let t:=one familyP p
  let s:=one stateP p
  let d:=one auxP p
  chooseZero t
    (chooseZero (sourceTag s)
      (wrapMP (two GroundedMP.nextPR (mpState s) i) d)
      (leafNode .zero (two NormalizedGen.nextPR s i) d))
    (wrapMP (two GroundedMP.nextPR s i) d)
def partialStepPR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let t:=one familyP p
  let s:=one stateP p
  chooseZero t
    (chooseZero (sourceTag s)
      (two NormalizedMP.receiptPR (mpState s) i) (two NormalizedGen.receiptPR s i))
    (two NormalizedMP.receiptPR s i)
def partialRule (p i:M):M:=at2 partialRulePR p i
def partialPred (p i:M):M:=at2 partialPredPR p i
def partialStep (p i:M):M:=at2 partialStepPR p i

theorem partialRuleRead (p i:M):partialRule p i=
    cond (familyM p) (cond (F (G (MP.proofM (stateM p))))
      (NormalizedMP.ruleM (pairN Z (stateM p)) i) (NormalizedGen.ruleM (stateM p) i))
      (NormalizedMP.ruleM (stateM p) i) := by
  unfold partialRule partialRulePR at2
  simp only [chooseE,twoE,oneE,sourceTag,mpState,pairE,Equations.zero,Equations.proj,fE,gE]
  rfl
theorem partialPredRead (p i:M):partialPred p i=
    cond (familyM p) (cond (F (G (MP.proofM (stateM p))))
      (wrapMPM (GroundedMP.nextM (pairN Z (stateM p)) i) (budgetM p))
      (leafM Z (NormalizedGen.nextM (stateM p) i) (budgetM p)))
      (wrapMPM (GroundedMP.nextM (stateM p) i) (budgetM p)) := by
  unfold partialPred partialPredPR at2
  simp only [chooseE,twoE,oneE,sourceTag,mpState,pairE,Equations.zero,Equations.proj,fE,gE,wrapMPRead,nodeRead]
  rfl
theorem partialStepRead (p i:M):partialStep p i=
    cond (familyM p) (cond (F (G (MP.proofM (stateM p))))
      (NormalizedMP.receiptM (pairN Z (stateM p)) i) (NormalizedGen.receiptM (stateM p) i))
      (NormalizedMP.receiptM (stateM p) i) := by
  unfold partialStep partialStepPR at2
  simp only [chooseE,twoE,oneE,sourceTag,mpState,pairE,Equations.zero,Equations.proj,fE,gE]
  rfl

/-- Actual MP root and internal stages are paid by the identical
source budget preserved through their numerical checker. -/
theorem mpPaid (p i d c:M)(h:NormalizedMP.Guard p d)(live:MP.modeM p<ₚlit 3)
    (paid:crossBudget d≤ₚc):
    at1 leafCheckPR (wrapMPM (GroundedMP.nextM p i) d)=O ∧
    ReceiptInfo (NormalizedMP.receiptM p i) (NormalizedMP.rankM p)
      (appendM (ordM (wrapMPM (GroundedMP.nextM p i) d)) oneOrd) c := by
  have w:=wrapMPPreserves (GroundedMP.nextM p i) d (NormalizedMP.guardStep p i d h)
  refine ⟨w.1,?_⟩
  rw [w.2.2]
  apply NormalizedMP.stepReceipt p i d c h.1 (NormalizedMP.smallMode _ live)
  · apply h.2.resolve_left
    intro e
    rw [e] at live
    exact notLT _ (leTrans live (leStep _))
  · exact paid

theorem frameMPPaid (s i d c:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag0:F (G (MP.proofM s))=Z)(bound:G (MP.proofM s)≤ₚd)
    (paid:crossBudget d≤ₚc):
    let p:=leafM Z s d
    at1 leafCheckPR (partialPred p i)=O ∧
      ReceiptInfo (partialStep p i) (ordM p) (appendM (ordM (partialPred p i)) oneOrd) c := by
  dsimp only
  obtain ⟨_,_,ho,_,_,ht,hs,hd⟩:=leafFields (Z:M) s d
  rw [partialPredRead,partialStepRead,ht,hs,hd,tag0,condZ,condZ,ho]
  unfold ordOf
  rw [ite_eq_left rfl,frameRankExact]
  have g:NormalizedMP.Guard (pairN Z s) d:=⟨MP.Valid.stage0 s h tag0,.inr (by rw [show MP.payloadM (pairN Z s)=s from sndPair _ _];exact bound)⟩
  have l:MP.modeM (pairN Z s)<ₚlit 3:=by rw [show MP.modeM (pairN Z s)=Z from fstPair _ _];exact leSucc (leZ _)
  have z:=mpPaid (pairN Z s) i d c g l paid
  rw [NormalizedMP.rankExact,NormalizedMP.coeff0,NormalizedMP.countSource _ _ (fun e=>Equations.nz _ e.symm) (fun e=>Equations.nz _ e.symm)] at z
  rw [condZ,condZ]
  exact z

theorem frameGenPaid (s i d c:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag1:F (G (MP.proofM s))=lit 1)(bound:G (MP.proofM s)≤ₚd):
    let p:=leafM Z s d
    at1 leafCheckPR (partialPred p i)=O ∧
      ReceiptInfo (partialStep p i) (ordM p) (appendM (ordM (partialPred p i)) oneOrd) c := by
  dsimp only
  obtain ⟨_,_,ho,_,_,ht,hs,hd⟩:=leafFields (Z:M) s d
  rw [partialPredRead,partialStepRead,ht,hs,hd,tag1,condZ,condNZ (show (lit 1:M)≠Z from Equations.nz _),ho]
  have z:=NormalizedGen.sourceStep s i d c h tag1 bound
  refine ⟨leafAdmitted _ _ _ (.inl ⟨rfl,z.1,z.2.1⟩),?_⟩
  rw [(leafFields (Z:M) (NormalizedGen.nextM s i) d).2.2.1]
  unfold ordOf
  rw [ite_eq_left rfl,ite_eq_left rfl,frameRankExact,frameRankExact]
  have rz:=z.2.2
  rw [NormalizedGen.rankExact,NormalizedGen.rankExact,NormalizedGen.coeffExact,NormalizedGen.coeffExact] at rz
  rw [condZ,condNZ (show (lit 1:M)≠Z from Equations.nz _)]
  exact rz

theorem internalMPPaid (s i d c:M)(h:NormalizedMP.Guard s d)(live:MP.modeM s<ₚlit 3)
    (paid:crossBudget d≤ₚc):
    let p:=leafM O s d
    at1 leafCheckPR (partialPred p i)=O ∧
      ReceiptInfo (partialStep p i) (ordM p) (appendM (ordM (partialPred p i)) oneOrd) c := by
  dsimp only
  obtain ⟨_,_,ho,_,_,ht,hs,hd⟩:=leafFields (O:M) s d
  rw [partialPredRead,partialStepRead,ht,hs,hd,condNZ (show (O:M)≠Z from Equations.nz _),ho]
  unfold ordOf
  rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
  rw [condNZ (show (O:M)≠Z from Equations.nz _)]
  exact mpPaid s i d c h live paid

#print axioms frameMPPaid
#print axioms frameGenPaid
#print axioms internalMPPaid
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf

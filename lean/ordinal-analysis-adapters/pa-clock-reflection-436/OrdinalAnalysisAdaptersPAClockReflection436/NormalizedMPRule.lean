import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def rulePR :PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one MP.payloadP p
  let t:=one MP.modeP p
  let P:=one GroundedMP.pRawPR s
  let Q:=one GroundedMP.qRawPR s
  let A:=one GroundedMP.implicationPR s
  chooseZero t
    (NormalizedIdentity.view (constant 6) (negativePR A) .zero (chooseZero i (positivePR A) (negativePR A)))
    (eqIf t (constant 1)
      (NormalizedIdentity.view (constant 6) (negativePR P) .zero (chooseZero i (positivePR P) (negativePR P)))
      (NormalizedIdentity.view (constant 1) (negativePR A) .zero (chooseZero i (positivePR P) (negativePR Q))))
def ruleM (p i:M):M:=at2 rulePR p i

theorem ruleExact (p i:M):ruleM p i=
    if MP.modeM p=Z then
      NormalizedIdentity.viewM (lit 6) (rawNeg (GroundedMP.implication (MP.payloadM p))) Z
        (if i=Z then rawPos (GroundedMP.implication (MP.payloadM p)) else rawNeg (GroundedMP.implication (MP.payloadM p)))
    else if MP.modeM p=lit 1 then
      NormalizedIdentity.viewM (lit 6) (rawNeg (GroundedMP.pRaw (MP.payloadM p))) Z
        (if i=Z then rawPos (GroundedMP.pRaw (MP.payloadM p)) else rawNeg (GroundedMP.pRaw (MP.payloadM p)))
    else
      NormalizedIdentity.viewM O (rawNeg (GroundedMP.implication (MP.payloadM p))) Z
        (if i=Z then rawPos (GroundedMP.pRaw (MP.payloadM p)) else rawNeg (GroundedMP.qRaw (MP.payloadM p))) := by
  unfold ruleM rulePR at2
  simp only [chooseE,eqIfE',NormalizedIdentity.view,pairE,oneE,Equations.proj,positivePR,negativePR,Equations.zero,constE]
  change cond (MP.modeM p)
    (NormalizedIdentity.viewM (lit 6) (rawNeg (GroundedMP.implication (MP.payloadM p))) Z
      (cond i (rawPos (GroundedMP.implication (MP.payloadM p))) (rawNeg (GroundedMP.implication (MP.payloadM p)))))
    (if MP.modeM p=lit 1 then NormalizedIdentity.viewM (lit 6) (rawNeg (GroundedMP.pRaw (MP.payloadM p))) Z
      (cond i (rawPos (GroundedMP.pRaw (MP.payloadM p))) (rawNeg (GroundedMP.pRaw (MP.payloadM p))))
    else NormalizedIdentity.viewM O (rawNeg (GroundedMP.implication (MP.payloadM p))) Z
      (cond i (rawPos (GroundedMP.pRaw (MP.payloadM p))) (rawNeg (GroundedMP.qRaw (MP.payloadM p)))))=_
  have condIf (a b c:M):cond a b c=if a=Z then b else c:=by
    by_cases h:a=Z
    · rw [h,condZ,ite_eq_left rfl]
    · rw [condNZ h,ite_eq_right h]
  simp only [condIf]

theorem cutView0 (s i:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=Z):
    let A:=rawNeg (GroundedMP.implication s)
    let B:=if i=Z then flipM A else A
    ruleM (pairN Z s) i=NormalizedIdentity.viewM (lit 6) A Z B ∧
      GroundedMP.endM (GroundedMP.nextM (pairN Z s) i)=consN B (GroundedMP.frameEnd s) := by
  dsimp only
  have flip:flipM (rawNeg (GroundedMP.implication s))=rawPos (GroundedMP.implication s):=flipOne _
  rw [flip,GroundedMP.firstCutPremise _ _ h tag]
  constructor
  · rw [ruleExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl]
  · rfl

theorem cutView1 (s i:M):
    let A:=rawNeg (GroundedMP.pRaw s)
    let B:=if i=Z then flipM A else A
    ruleM (pairN O s) i=NormalizedIdentity.viewM (lit 6) A Z B ∧
      GroundedMP.endM (GroundedMP.nextM (pairN O s) i)=consN B (GroundedMP.stage1End s) := by
  dsimp only
  have flip:flipM (rawNeg (GroundedMP.pRaw s))=rawPos (GroundedMP.pRaw s):=flipOne _
  rw [flip,GroundedMP.secondCutPremise]
  constructor
  · rw [ruleExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
  · rfl

theorem conjunctionView (s i:M):
    let A:=rawNeg (GroundedMP.implication s)
    let B:=if i=Z then rawPos (GroundedMP.pRaw s) else rawNeg (GroundedMP.qRaw s)
    ruleM (pairN (lit 2) s) i=NormalizedIdentity.viewM O A Z B ∧
      member A (GroundedMP.stage2End s) ∧
      principalM A i=pv 1 (rawPos (GroundedMP.pRaw s)) (rawNeg (GroundedMP.qRaw s)) ∧
      GroundedMP.endM (GroundedMP.nextM (pairN (lit 2) s) i)=consN B (GroundedMP.stage2End s) := by
  dsimp only
  refine ⟨?_,GroundedMP.conjunctionPremise s i⟩
  rw [ruleExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (show (lit 2:M)≠lit 1 from fun e=>by have h:=litInjective 2 1 e;contradiction)]

#print axioms cutView0
#print axioms cutView1
#print axioms conjunctionView
end PALogic.Spec.PA.Signed.NormalizedMP

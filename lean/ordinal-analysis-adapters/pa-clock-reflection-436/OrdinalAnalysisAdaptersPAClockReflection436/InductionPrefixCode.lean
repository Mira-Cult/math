import OrdinalAnalysisAdaptersPAClockReflection436.InductionResourceRank
import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceLeafFields
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ProperPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

/-- A source prefix carries the actual original accepted frame and a
stage in 0..4. Four unary disjunction steps precede the universal
branch. Stage 0 is the source frame itself and is not an extra step. -/
def mk {k:Nat}(t s:PR k):PR k:=pair t s
def mkM (t s:M):M:=pairN t s
def stageP :PR 1:=first
def frameP :PR 1:=second
def stage (p:M):M:=at1 stageP p
def frame (p:M):M:=at1 frameP p
def xPR {k:Nat}(s:PR k):PR k:=one (sourceFieldPR 0) (one MP.proofP s)
def aPR {k:Nat}(s:PR k):PR k:=groundExceptPR
  (one second (one (sourceFieldPR 1) (one MP.proofP s))) (one MP.envP s) (xPR s)
def x (s:M):M:=sourceField 0 (MP.proofM s)
def a (s:M):M:=groundExcept (G (sourceField 1 (MP.proofM s))) (MP.envM s) (x s)
def allRaw {k:Nat}(x a:PR k):PR k:=pair (constant 5) (pair x a)
def innerPR {k:Nat}(s:PR k):PR k:=impRaw (stepAllPR (xPR s) (aPR s)) (allRaw (xPR s) (aPR s))
def outerPR {k:Nat}(s:PR k):PR k:=impRaw (instPR (xPR s) (aPR s) .zero) (innerPR s)
theorem xExact {k:Nat}(s:PR k)(v:Fin k→M):eval (xPR s) v=x (eval s v):=by
  unfold xPR x;rw [oneE,oneE];rfl
theorem aExact {k:Nat}(s:PR k)(v:Fin k→M):eval (aPR s) v=a (eval s v):=by
  unfold aPR a;rw [groundExceptPrinter,xExact,oneE,oneE,gE,oneE,oneE];rfl
theorem innerExact {k:Nat}(s:PR k)(v:Fin k→M):eval (innerPR s) v=impN (stepAllM (x (eval s v)) (a (eval s v))) (allN (x (eval s v)) (a (eval s v))) := by
  unfold innerPR impRaw allRaw
  simp only [pairE,constE,stepAllExact,xExact,aExact,stepAllMExact]
theorem outerExact {k:Nat}(s:PR k)(v:Fin k→M):eval (outerPR s) v=axiomRaw (x (eval s v)) (a (eval s v)) := by
  unfold outerPR impRaw axiomRaw
  simp only [pairE,constE,instExact,xExact,aExact,Equations.zero,innerExact]

def end0 {k:Nat}(s:PR k):PR k:=one GroundedMP.frameEndPR s
def end1 {k:Nat}(s:PR k):PR k:=Identity.prepend (negativePR (instPR (xPR s) (aPR s) .zero)) (end0 s)
def end2 {k:Nat}(s:PR k):PR k:=Identity.prepend (positivePR (innerPR s)) (end1 s)
def end3 {k:Nat}(s:PR k):PR k:=Identity.prepend (negativePR (stepAllPR (xPR s) (aPR s))) (end2 s)
def end4 {k:Nat}(s:PR k):PR k:=Identity.prepend (positivePR (allRaw (xPR s) (aPR s))) (end3 s)
def endPR:PR 1:=
  chooseZero stageP (end0 frameP)
    (eqIf stageP (constant 1) (end1 frameP)
      (eqIf stageP (constant 2) (end2 frameP)
        (eqIf stageP (constant 3) (end3 frameP) (end4 frameP))))
def endM (p:M):M:=at1 endPR p

def end1M (s:M):M:=consN (baseLit (x s) (a s)) (GroundedMP.frameEnd s)
def end2M (s:M):M:=consN (rawPos (impN (stepAllM (x s) (a s)) (allN (x s) (a s)))) (end1M s)
def end3M (s:M):M:=consN (stepLit (x s) (a s)) (end2M s)
def end4M (s:M):M:=consN (rawPos (allN (x s) (a s))) (end3M s)
theorem endExact (p:M):endM p=
    if stage p=Z then GroundedMP.frameEnd (frame p) else
    if stage p=lit 1 then end1M (frame p) else
    if stage p=lit 2 then end2M (frame p) else
    if stage p=lit 3 then end3M (frame p) else end4M (frame p) := by
  unfold endM endPR at1 end0 end1 end2 end3 end4
  simp only [end0,end1,end2,end3,end4,chooseE,eqIfE',oneE,Identity.prepend,incE,pairE,constE,Equations.zero,positivePR,negativePR,instExact,innerExact,stepAllExact,stepAllMExact,xExact,aExact,allRaw]
  change cond (stage p) (GroundedMP.frameEnd (frame p)) _=_
  have condIf (u v w:M):cond u v w=if u=Z then v else w:=by
    by_cases h:u=Z
    · rw [h,condZ,ite_eq_left rfl]
    · rw [condNZ h,ite_eq_right h]
  rw [condIf]
  unfold end4M end3M end2M end1M baseLit stepLit
  simp only [stepAllMExact]
  rfl

/-- Stages 0 and 1 introduce the two outer disjuncts,
2 and 3 the two inner disjuncts, 4 the literal universal instance. -/
def rulePR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let t:=one stageP p
  let s:=one frameP p
  let v:=NormalizedIdentity.view
  chooseZero t
    (v (constant 2) (positivePR (outerPR s)) .zero (negativePR (instPR (xPR s) (aPR s) .zero)))
    (eqIf t (constant 1) (v (constant 2) (positivePR (outerPR s)) (constant 1) (positivePR (innerPR s)))
      (eqIf t (constant 2) (v (constant 2) (positivePR (innerPR s)) .zero (negativePR (stepAllPR (xPR s) (aPR s))))
        (eqIf t (constant 3) (v (constant 2) (positivePR (innerPR s)) (constant 1) (positivePR (allRaw (xPR s) (aPR s))))
          (v (constant 3) (positivePR (allRaw (xPR s) (aPR s))) i (positivePR (instPR (xPR s) (aPR s) i))))))
def ruleM (p i:M):M:=at2 rulePR p i
def nextPrefixPR:PR 1:=mk (inc stageP) frameP
def nextPrefix (p:M):M:=at1 nextPrefixPR p
theorem nextPrefixExact (p:M):nextPrefix p=mkM (S (stage p)) (frame p) := by
  unfold nextPrefix nextPrefixPR mk mkM at1
  rw [pairE,incE];rfl

def nextLoopPR:PR 2:=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let s:=one frameP p
  node .zero (xPR s) (aPR s) i (Identity.prepend (absentPR i) (end4 s))
def nextLoop (p i:M):M:=at2 nextLoopPR p i
theorem nextLoopExact (p i:M):nextLoop p i=
    nodeM Z (x (frame p)) (a (frame p)) i (consN (pairN (lit 3) i) (end4M (frame p))) := by
  unfold nextLoop nextLoopPR at2 end4 end3 end2 end1 end0
  simp only [end0,end1,end2,end3,end4,nodeExact,Equations.zero,oneE,Equations.proj,xExact,aExact,Identity.prepend,incE,pairE,constE,absentPR,positivePR,negativePR,instExact,innerExact,stepAllExact,stepAllMExact,allRaw]
  unfold end4M end3M end2M end1M baseLit stepLit
  simp only [stepAllMExact]
  rfl

theorem loopValid (p i:M)(h:VProof (MP.proofM (frame p)) (MP.formM (frame p)))
    (tag:F (G (MP.proofM (frame p)))=lit 18):Valid (nextLoop p i) := by
  rw [nextLoopExact]
  have ha:at1 formHeightPR (a (frame p))≠Z:=(acceptedInductionGrounded _ _ _ h tag).1
  apply Valid.loop _ _ _ _ ha
  · unfold end4M end3M end2M end1M
    exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))))
  · unfold end4M end3M
    exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))

#print axioms nextLoopExact
#print axioms loopValid
end PALogic.Spec.PA.Signed.Induction.ProperPrefix

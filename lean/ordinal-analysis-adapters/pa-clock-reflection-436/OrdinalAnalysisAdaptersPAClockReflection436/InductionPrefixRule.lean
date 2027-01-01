import OrdinalAnalysisAdaptersPAClockReflection436.InductionPrefixCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ProperPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem nzL (a:Nat)(h:a≠0):(lit a:M)≠Z:=fun e=>h (litInjective a 0 e)
private theorem znL (a:Nat)(h:a≠0):(Z:M)≠lit a:=fun e=>nzL a h e.symm
theorem stageRead (t s:M):stage (mkM t s)=t:=fstPair _ _
theorem frameRead (t s:M):frame (mkM t s)=s:=sndPair _ _
theorem endAt0 (s:M):endM (mkM Z s)=GroundedMP.frameEnd s:=by rw [endExact,stageRead,frameRead,ite_eq_left rfl]
theorem endAt1 (s:M):endM (mkM (lit 1) s)=end1M s:=by rw [endExact,stageRead,frameRead,ite_eq_right (nzL 1 (by decide)),ite_eq_left rfl]
theorem endAt2 (s:M):endM (mkM (lit 2) s)=end2M s:=by rw [endExact,stageRead,frameRead,ite_eq_right (nzL 2 (by decide)),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
theorem endAt3 (s:M):endM (mkM (lit 3) s)=end3M s:=by rw [endExact,stageRead,frameRead,ite_eq_right (nzL 3 (by decide)),ite_eq_right (nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl]
theorem endAt4 (s:M):endM (mkM (lit 4) s)=end4M s:=by rw [endExact,stageRead,frameRead,ite_eq_right (nzL 4 (by decide)),ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide))]

def outer (s:M):M:=rawPos (axiomRaw (x s) (a s))
def inner (s:M):M:=rawPos (impN (stepAllM (x s) (a s)) (allN (x s) (a s)))
def universal (s:M):M:=rawPos (allN (x s) (a s))

theorem ruleExact (p i:M):ruleM p i=
    if stage p=Z then NormalizedIdentity.viewM (lit 2) (outer (frame p)) Z (baseLit (x (frame p)) (a (frame p))) else
    if stage p=lit 1 then NormalizedIdentity.viewM (lit 2) (outer (frame p)) O (inner (frame p)) else
    if stage p=lit 2 then NormalizedIdentity.viewM (lit 2) (inner (frame p)) Z (stepLit (x (frame p)) (a (frame p))) else
    if stage p=lit 3 then NormalizedIdentity.viewM (lit 2) (inner (frame p)) O (universal (frame p)) else
      NormalizedIdentity.viewM (lit 3) (universal (frame p)) i (rawPos (instRaw (x (frame p)) (a (frame p)) i)) := by
  unfold ruleM rulePR at2
  simp only [chooseE,eqIfE',NormalizedIdentity.view,pairE,constE,Equations.zero,oneE,Equations.proj,positivePR,negativePR,outerExact,innerExact,instExact,stepAllExact,xExact,aExact,allRaw]
  have condIf (u v w:M):cond u v w=if u=Z then v else w:=by
    by_cases h:u=Z
    · rw [h,condZ,ite_eq_left rfl]
    · rw [condNZ h,ite_eq_right h]
  rw [condIf]
  unfold outer inner universal baseLit stepLit
  simp only [stepAllMExact]
  rfl

/-- The four unary steps introduce one actual disjunct of a retained
original principal at a time. The order of the source formula and
the selected premise is exact, not a logical equivalence proxy. -/
theorem local0 (s i:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=lit 18):
    let p:=mkM Z s
    ruleM p i=NormalizedIdentity.viewM (lit 2) (outer s) Z (baseLit (x s) (a s)) ∧
    member (outer s) (endM p) ∧
    principalM (outer s) i=pv 2 (baseLit (x s) (a s)) (inner s)∧
    endM (nextPrefix p)=consN (baseLit (x s) (a s)) (endM p) := by
  dsimp only
  rw [ruleExact,stageRead,frameRead,ite_eq_left rfl,nextPrefixExact,stageRead,frameRead,endAt0]
  have hg:ground (G (MP.formM s)) (MP.envM s)=axiomRaw (x s) (a s):=(acceptedInductionGrounded _ _ _ h tag).2
  refine ⟨rfl,?_,?_,?_⟩
  · rw [GroundedMP.frameEndExact,hg];exact memberHead _ _
  · unfold outer axiomRaw inner baseLit;rw [principalImpPos]
  · change endM (mkM (lit 1) s)=_
    rw [endAt1];rfl

theorem local1 (s i:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=lit 18):
    let p:=mkM (lit 1) s
    ruleM p i=NormalizedIdentity.viewM (lit 2) (outer s) O (inner s) ∧
    member (outer s) (endM p) ∧
    principalM (outer s) i=pv 2 (baseLit (x s) (a s)) (inner s)∧
    endM (nextPrefix p)=consN (inner s) (endM p) := by
  dsimp only
  rw [ruleExact,stageRead,frameRead,ite_eq_right (nzL 1 (by decide)),ite_eq_left rfl,nextPrefixExact,stageRead,frameRead,endAt1]
  refine ⟨rfl,?_,?_,?_⟩
  · have hh:=(local0 s i h tag).2.1;rw [endAt0] at hh;exact memberTail _ _ _ hh
  · exact (local0 s i h tag).2.2.1
  · change endM (mkM (lit 2) s)=_
    rw [endAt2];rfl

theorem local2 (s i:M):
    let p:=mkM (lit 2) s
    ruleM p i=NormalizedIdentity.viewM (lit 2) (inner s) Z (stepLit (x s) (a s)) ∧
    member (inner s) (endM p) ∧
    principalM (inner s) i=pv 2 (stepLit (x s) (a s)) (universal s)∧
    endM (nextPrefix p)=consN (stepLit (x s) (a s)) (endM p) := by
  dsimp only
  rw [ruleExact,stageRead,frameRead,ite_eq_right (nzL 2 (by decide)),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl,nextPrefixExact,stageRead,frameRead,endAt2]
  refine ⟨rfl,memberHead _ _,?_,?_⟩
  · unfold inner stepLit universal;rw [principalImpPos]
  · change endM (mkM (lit 3) s)=_
    rw [endAt3];rfl

theorem local3 (s i:M):
    let p:=mkM (lit 3) s
    ruleM p i=NormalizedIdentity.viewM (lit 2) (inner s) O (universal s) ∧
    member (inner s) (endM p) ∧
    principalM (inner s) i=pv 2 (stepLit (x s) (a s)) (universal s)∧
    endM (nextPrefix p)=consN (universal s) (endM p) := by
  dsimp only
  rw [ruleExact,stageRead,frameRead,ite_eq_right (nzL 3 (by decide)),ite_eq_right (nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_left rfl,nextPrefixExact,stageRead,frameRead,endAt3]
  refine ⟨rfl,memberTail _ _ _ (memberHead _ _),?_,?_⟩
  · exact (local2 s i).2.2.1
  · change endM (mkM (lit 4) s)=_
    rw [endAt4];rfl

theorem local4 (s i:M):
    let p:=mkM (lit 4) s
    let B:=rawPos (instRaw (x s) (a s) i)
    ruleM p i=NormalizedIdentity.viewM (lit 3) (universal s) i B ∧
    member (universal s) (endM p) ∧ principalM (universal s) i=pv 3 B Z ∧
    Induction.endM (nextLoop p i)=consN B (consN (pairN (lit 3) i) (endM p)) := by
  dsimp only
  rw [ruleExact,stageRead,frameRead,ite_eq_right (nzL 4 (by decide)),ite_eq_right (nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_right (nL 4 3 (by decide)),endAt4,nextLoopExact,frameRead]
  refine ⟨rfl,memberHead _ _,?_,?_⟩
  · unfold universal;rw [principalAllPos]
  · rw [Induction.endExact]
    obtain ⟨t,x,a,n,w⟩:=Induction.nodeFields (Z:M) (x s) (a s) i (consN (pairN (lit 3) i) (end4M s))
    rw [t,x,a,n,w,ite_eq_left rfl]

#print axioms local0
#print axioms local1
#print axioms local2
#print axioms local3
#print axioms local4
end PALogic.Spec.PA.Signed.Induction.ProperPrefix

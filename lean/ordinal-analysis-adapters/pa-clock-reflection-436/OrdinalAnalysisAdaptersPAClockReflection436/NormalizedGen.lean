import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPRank
import OrdinalAnalysisAdaptersPAClockReflection436.SourceGeneralizationGrounding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedGen
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd"=>consN (Z:M) Z
theorem threeExact {k:Nat}(p:PR 3)(a b c:PR k)(v:Fin k→M):
    eval (three p a b c) v=at3 p (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp];congr 1;funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>j.elim0) i) i) i <;> rfl

/-- The ordinary generalization step is strengthened to retain its old
sequent and the actual queried resource literal. No invented earlier
resources are inserted. The receiving frame remains an original
accepted source proof, with a genuinely updated ground valuation. -/
def nextPR :PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let d:=one MP.proofP p
  let e:=one MP.envP p
  let x:=one (sourceFieldPR 0) d
  let q:=one (sourceFieldPR 1) d
  let c:=one (sourceChildPR 2) d
  let e' := three dynamicSetPR x i e
  MP.frame c q e' (Identity.prepend (absentPR i) (one GroundedMP.frameEndPR p))
def nextM (p i:M):M:=at2 nextPR p i

theorem nextExact (p i:M): nextM p i=MP.frameM
    (sourceChild 2 (MP.proofM p)) (sourceField 1 (MP.proofM p))
    (setDyn (sourceField 0 (MP.proofM p)) i (MP.envM p))
    (consN (pairN (lit 3) i) (GroundedMP.frameEnd p)) := by
  unfold nextM nextPR at2
  simp only [MP.frameExact,oneE,Equations.proj,threeExact,Identity.prepend,incE,pairE,absentPR,constE]
  rfl

def coeffPR:PR 1:=inc MP.twiceHeightPR
def coeff (p:M):M:=at1 coeffPR p
theorem coeffExact (p:M):coeff p=S (MP.twice (F (MP.proofM p))) := by
  unfold coeff coeffPR MP.twiceHeightPR MP.twice at1
  simp only [incE,addE,oneE,fE];rfl

def rankPR:PR 1:=two scaledRankPR coeffPR .zero
def rankM (p:M):M:=at1 rankPR p
theorem rankExact (p:M):rankM p=scaledRank (coeff p) Z := by
  unfold rankM rankPR at1;rw [twoE,Equations.zero];rfl

def rulePR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let A:=positivePR (groundPR (one second (one MP.formP p)) (one MP.envP p))
  let r:=two principalPR A i
  NormalizedIdentity.view (constant 3) A i (one first (one second r))
def ruleM (p i:M):M:=at2 rulePR p i

theorem ruleExact (p i:M):ruleM p i=
    NormalizedIdentity.viewM (lit 3) (rawPos (ground (G (MP.formM p)) (MP.envM p))) i
      (F (G (principalM (rawPos (ground (G (MP.formM p)) (MP.envM p))) i))) := by
  unfold ruleM rulePR at2
  simp only [NormalizedIdentity.view,pairE,constE,positivePR,groundPrinter,oneE,twoE,Equations.proj,gE,fE,Equations.zero]
  rfl

def receiptPR:PR 2:=
  let p:PR 2:=.proj 0
  NormalizedIdentity.at4Expr regularReceiptPR (one coeffPR p) .zero (one coeffPR nextPR) .zero
def receiptM (p i:M):M:=at2 receiptPR p i

theorem receiptExact (p i:M):receiptM p i=at4 regularReceiptPR (coeff p) Z (coeff (nextM p i)) Z := by
  unfold receiptM receiptPR at2
  rw [NormalizedIdentity.at4ExprExact]
  simp only [oneE,Equations.proj,Equations.zero];rfl

theorem sourceStep (p i d k:M)
    (h:VProof (MP.proofM p) (MP.formM p))(tag:F (G (MP.proofM p))=lit 1)
    (bound:G (MP.proofM p)≤ₚd):
    let q:=nextM p i
    VProof (MP.proofM q) (MP.formM q) ∧ G (MP.proofM q)≤ₚd ∧
    ReceiptInfo (receiptM p i) (rankM p) (appendM (rankM q) oneOrd) k := by
  dsimp only
  obtain ⟨_,cv,hr,lt,_,_⟩:=acceptedGenGrounded (MP.proofM p) (MP.formM p) (MP.envM p) i h tag
  have proof:MP.proofM (nextM p i)=sourceChild 2 (MP.proofM p):=by rw [nextExact,(MP.frameFields _ _ _ _).1]
  have form:MP.formM (nextM p i)=sourceField 1 (MP.proofM p):=by rw [nextExact,(MP.frameFields _ _ _ _).2.1]
  refine ⟨by rw [proof,form];exact cv,by rw [proof];exact leTrans (leTrans (leStep _) lt) bound,?_⟩
  rw [receiptExact,rankExact,rankExact]
  apply regularInfo
  · left
    rw [coeffExact,coeffExact,proof]
    exact leTrans (MP.twiceHeight _ _ (show F (sourceChild 2 (MP.proofM p))<ₚF (MP.proofM p) by rw [hr];exact leR _)) (leStep _)
  · exact fun _=>by unfold triple;rw [addZ,addZ];exact leZ _

theorem localRule (p i:M)
    (h:VProof (MP.proofM p) (MP.formM p))(tag:F (G (MP.proofM p))=lit 1):
    let x:=sourceField 0 (MP.proofM p)
    let A:=rawPos (rawAll x (groundExcept (G (sourceField 1 (MP.proofM p))) (MP.envM p) x))
    let B:=rawPos (instRaw x (groundExcept (G (sourceField 1 (MP.proofM p))) (MP.envM p) x) i)
    ruleM p i=NormalizedIdentity.viewM (lit 3) A i B ∧ member A (GroundedMP.frameEnd p) ∧
    GroundedMP.frameEnd (nextM p i)=consN B (consN (pairN (lit 3) i) (GroundedMP.frameEnd p)) := by
  dsimp only
  obtain ⟨_,_,_,_,hg,hs⟩:=acceptedGenGrounded (MP.proofM p) (MP.formM p) (MP.envM p) i h tag
  refine ⟨?_,?_,?_⟩
  · rw [ruleExact,hg,principalAllPos,pv,sndPair,fstPair]
  · rw [GroundedMP.frameEndExact,hg];exact memberHead _ _
  · rw [nextExact,GroundedMP.frameEndExact]
    obtain ⟨_,f,e,w⟩:=MP.frameFields (sourceChild 2 (MP.proofM p)) (sourceField 1 (MP.proofM p)) (setDyn (sourceField 0 (MP.proofM p)) i (MP.envM p)) (consN (pairN (lit 3) i) (GroundedMP.frameEnd p))
    rw [f,e,w,←hs]
#print axioms sourceStep
#print axioms localRule
end PALogic.Spec.PA.Signed.NormalizedGen

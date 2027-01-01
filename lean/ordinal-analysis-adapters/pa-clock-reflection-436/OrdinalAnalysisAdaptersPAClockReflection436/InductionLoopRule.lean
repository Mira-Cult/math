import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopExact
import OrdinalAnalysisAdaptersPAClockReflection436.ProperResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Real resource branch of the negative universal step, rather than
an unchecked choice of its arithmetic witness. -/
def resourceSeedP {k:Nat}:PR k:=inc (pair .zero (inc (pair .zero .zero)))
def resourceSeedM :M:=consN Z (consN Z Z)
def isResourcePR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  eqIf (one modeP p) (constant 1) (chooseZero i (constant 1) .zero) .zero
def resourcePredPR:PR 2:=two resourceReachPR (one nP (.proj 0)) resourceSeedP
def resourcePred (p i:M):M:=at2 resourcePredPR p i
theorem resourcePredExact (p i:M):resourcePred p i=resourceReach (nM p) resourceSeedM := by
  unfold resourcePred resourcePredPR at2 resourceSeedP resourceSeedM
  rw [twoE,oneE,Equations.proj]
  simp only [incE,pairE,Equations.zero]
  rfl

def rulePR:PR 2 :=
  let p:PR 2:=.proj 0
  let i:PR 2:=.proj 1
  let t:=one modeP p
  let x:=one xP p
  let a:=one aP p
  let n:=one nP p
  let u:=one pred n
  let predA:=negativePR (instPR x a u)
  let P:=NormalizedIdentity.view
  chooseZero t
    (chooseZero n (P (constant 7) .zero .zero .zero)
      (P (constant 6) predA .zero (chooseZero i (positivePR (instPR x a u)) predA)))
    (eqIf t (constant 1)
      (P (constant 4) (negativePR (stepAllPR x a)) n
        (chooseZero i (memberPR n) (conjLitPR x a n)))
      (P (constant 1) (conjLitPR x a n) .zero
        (chooseZero i (positivePR (instPR x a n)) (negativePR (instPR x a (inc n))))))
def ruleM (p i:M):M:=at2 rulePR p i

theorem ruleExact (p i:M):ruleM p i=
    if modeM p=Z then if nM p=Z then NormalizedIdentity.viewM (lit 7) Z Z Z
      else NormalizedIdentity.viewM (lit 6) (predLit (xM p) (aM p) (P (nM p))) Z
        (if i=Z then rawPos (instRaw (xM p) (aM p) (P (nM p))) else predLit (xM p) (aM p) (P (nM p)))
    else if modeM p=lit 1 then NormalizedIdentity.viewM (lit 4) (stepLit (xM p) (aM p)) (nM p)
      (if i=Z then pairN (lit 2) (nM p) else conjLit (xM p) (aM p) (nM p))
    else NormalizedIdentity.viewM O (conjLit (xM p) (aM p) (nM p)) Z
      (if i=Z then rawPos (instRaw (xM p) (aM p) (nM p)) else rawNeg (instRaw (xM p) (aM p) (S (nM p)))) :=by
  unfold ruleM rulePR at2
  simp only [chooseE,eqIfE',NormalizedIdentity.view,pairE,oneE,Equations.proj,Equations.zero,constE,predE,incE,positivePR,negativePR,memberPR,conjLitPR,impRaw,instExact,stepAllExact]
  have condIf (u v w:M):cond u v w=if u=Z then v else w:=by
    by_cases h:u=Z
    · rw [h,condZ,ite_eq_left rfl]
    · rw [condNZ h,ite_eq_right h]
  simp only [condIf]
  unfold stepLit predLit conjLit
  simp only [stepAllMExact]
  rfl

def receiptPR:PR 2:=
  let p:PR 2:=.proj 0
  eqIf isResourcePR (constant 1)
    (NormalizedIdentity.at4Expr SmallRank.receiptPR .zero (triplePR (one ResourceRank.countPR p)) .zero (inc (inc (one nP p))))
    ResourceRank.receiptPR
def receiptM (p i:M):M:=at2 receiptPR p i

theorem resourceFlagExact (p i:M):at2 isResourcePR p i=
    if modeM p=O then if i=Z then O else Z else Z :=by
  unfold isResourcePR at2
  rw [eqIfE',constE,oneE,Equations.proj]
  change (if modeM p=O then _ else _)=(if modeM p=O then if i=Z then O else Z else Z)
  by_cases h:modeM p=O
  · rw [ite_eq_left h,ite_eq_left h,chooseE,Equations.proj,constE,Equations.zero]
    change cond i O Z=_
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  · rw [ite_eq_right h,ite_eq_right h,Equations.zero]

theorem resourceReceiptExact (p:M)(h:modeM p=O):receiptM p Z=
    SmallRank.at4 SmallRank.receiptPR Z (triple (ResourceRank.count p)) Z (S (S (nM p))) :=by
  unfold receiptM receiptPR at2
  rw [eqIfE',constE]
  change (if at2 isResourcePR p Z=O then _ else _)=_
  rw [resourceFlagExact,h,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
  rw [NormalizedIdentity.at4ExprExact,Equations.zero,tripleExact,oneE,Equations.proj,incE,incE,oneE,Equations.proj]
  rfl

theorem ordinaryReceiptExact (p i:M)(h:modeM p≠O∨i≠Z):receiptM p i=ResourceRank.receiptM p i:=by
  unfold receiptM receiptPR at2
  rw [eqIfE',constE]
  change (if at2 isResourcePR p i=O then _ else _)=_
  have flag:at2 isResourcePR p i=Z:=by
    rw [resourceFlagExact]
    rcases h with h|h
    · rw [ite_eq_right h]
    · rw [ite_eq_right h];split <;> rfl
  rw [flag,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
  rfl

/-- The exact resource child rank is paid from the finite reserve,
even when the witness was not among the original individual absences. -/
theorem resourcePaid (leaf:PR 1)(x a n w k:M)(ha:member (pairN (lit 3) Z) w):
    let p:=nodeM O x a n w
    let q:=resourcePred p Z
    properCore leaf q ∧ cutM q=Z ∧
    ReceiptInfo (receiptM p Z) (ResourceRank.rankM p) (appendM (ordM q) oneOrd) k ∧
    subSeq (Preproof.endM q) (consN (pairN (lit 2) n) w) := by
  dsimp only
  have ht:= (nodeFields (O:M) x a n w).1
  have hn:= (nodeFields (O:M) x a n w).2.2.2.1
  rw [resourcePredExact,hn]
  have seed:(resourceSeedM:M)=rank Z (lit 2):=by
    rw [rankZero,show (lit 2:M)=S (S Z) from rfl,copiesSucc,copiesSucc,copiesZero];rfl
  have v:validM (resourceSeedM:M)=O:=by rw [seed];exact rankValid _ _
  have large:lessM oneOrd (resourceSeedM:M)=O:=by
    have h:=Identity.finiteOrdinalStrict (O:M) (lit 2) (leR (lit 2))
    rw [Identity.finiteOrdinalExact,Identity.finiteOrdinalExact] at h
    rw [show (O:M)=S Z from rfl,copiesSucc,copiesZero] at h
    rw [seed,rankZero];exact h
  have h:=resourceReachProper leaf n resourceSeedM v large
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [resourceReceiptExact _ ht,hn,ResourceRank.rankExact,scaledRankExact,resourceSeedM,resourceReachFinite,←rankZero,rankFiniteSucc]
    exact receiptInfo _ _ _ _ _ (.inr ⟨rfl,ResourceRank.resourceRoom x a n w⟩) (fun h=>False.elim (notLT _ h))
  · rw [resourceReachEnd]
    intro v hv
    by_cases z:n=Z
    · rw [ite_eq_left z,memberCons,memberCons] at hv
      rcases hv with e|e|e
      · rw [←e,z];exact memberHead _ _
      · rw [←e];exact memberTail _ _ _ ha
      · exact False.elim (memberZero _ e)
    · rw [ite_eq_right z,memberCons,memberCons] at hv
      rcases hv with e|e|e
      · rw [←e];exact memberTail _ _ _ ha
      · rw [←e];exact memberHead _ _
      · exact False.elim (memberZero _ e)

#print axioms resourcePaid
end PALogic.Spec.PA.Signed.Induction.ProperLoop

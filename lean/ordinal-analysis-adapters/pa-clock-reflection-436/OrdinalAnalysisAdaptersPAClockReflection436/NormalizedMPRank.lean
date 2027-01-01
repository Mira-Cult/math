import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedMP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z
private theorem tripleZ:triple (Z:M)=Z:=by unfold triple;rw [addZ,addZ]
private theorem nzLit (n:Nat)(hn:n≠0):(lit n:M)≠Z:=fun e=>hn (litInjective n 0 e)
private theorem zL (n:Nat)(hn:n≠0):(Z:M)≠lit n:=fun e=>nzLit n hn e.symm
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem coeff0 (s:M):coeff (pairN Z s)=S (MP.twice (F (MP.proofM s))) := by
  rw [coeffExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _]
  rw [ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),ite_eq_right (zL 2 (by decide)),ite_eq_right (zL 4 (by decide))]
theorem coeff1 (s:M):coeff (pairN (lit 1) s)=MP.twice (F (MP.proofM s)) := by
  rw [coeffExact,show MP.modeM (pairN (lit 1) s)=lit 1 from fstPair _ _,show MP.payloadM (pairN (lit 1) s)=s from sndPair _ _,ite_eq_left (show (lit 1:M)=O from rfl)]
theorem coeff2 (s:M):coeff (pairN (lit 2) s)=Z := by
  rw [coeffExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,ite_eq_right (show (lit 2:M)≠O from nL 2 1 (by decide)),ite_eq_left rfl]
theorem coeff3 (s:M):coeff (pairN (lit 3) s)=S (MP.twice (F (MP.proofM s))) := by
  rw [coeffExact,show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _,show MP.payloadM (pairN (lit 3) s)=s from sndPair _ _,ite_eq_right (show (lit 3:M)≠O from nL 3 1 (by decide)),ite_eq_right (nL 3 2 (by decide)),ite_eq_right (nL 3 4 (by decide))]
theorem coeff4 (s:M):coeff (pairN (lit 4) s)=Z := by
  rw [coeffExact,show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _,ite_eq_right (show (lit 4:M)≠O from nL 4 1 (by decide)),ite_eq_right (nL 4 2 (by decide)),ite_eq_left rfl]

theorem countSource (t s:M)(h2:t≠lit 2)(h4:t≠lit 4):count (pairN t s)=Z := by
  rw [countExact,show MP.modeM (pairN t s)=t from fstPair _ _,ite_eq_right h2,ite_eq_right h4]
theorem count2 (s:M):count (pairN (lit 2) s)=MP.conjCount s := by
  rw [countExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_left rfl]
theorem count4 (s:M):count (pairN (lit 4) s)=Identity.countM s := by
  rw [countExact,show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _,show MP.payloadM (pairN (lit 4) s)=s from sndPair _ _,ite_eq_right (nL 4 2 (by decide)),ite_eq_left rfl]

def receiptPR : PR 2 :=
  let p : PR 2 := .proj 0
  let q := GroundedMP.nextPR
  NormalizedIdentity.at4Expr regularReceiptPR (one coeffPR p) (one countPR p) (one coeffPR q) (one countPR q)
def receiptM (p i:M):M:=at2 receiptPR p i
theorem receiptExact (p i:M):receiptM p i=at4 regularReceiptPR (coeff p) (count p) (coeff (GroundedMP.nextM p i)) (count (GroundedMP.nextM p i)) := by
  unfold receiptM receiptPR at2
  rw [NormalizedIdentity.at4ExprExact]
  simp only [oneE,Equations.proj]
  rfl

theorem rankValid (p:M):validM (rankM p)=O := by
  rw [rankExact,scaledRankExact];exact SmallRank.rankValid _ _

/-- Every live MP branch receives a literal StepDown certificate.
The only cross-coefficient edge with nonzero finite destination is
the conjunction handoff. Its payment uses the original source-code
budget, independent of grounding and branch choice. -/
theorem stepReceipt (p i d c:M)(h:MP.Valid p)
    (live:MP.modeM p=Z∨MP.modeM p=O∨MP.modeM p=lit 2)
    (sourceBound:G (MP.proofM (MP.payloadM p))≤ₚd)
    (paid:Preproof.crossBudget d≤ₚc):
    ReceiptInfo (receiptM p i) (rankM p) (appendM (rankM (GroundedMP.nextM p i)) oneOrd) c := by
  have local0 (s:M):GroundedMP.nextM (pairN Z s) i=if i=Z then pairN (lit 3) (GroundedMP.firstChild s) else pairN (lit 1) s := by
    rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl]
  have local1 (s:M):GroundedMP.nextM (pairN O s) i=if i=Z then pairN (lit 3) (GroundedMP.secondChild s) else pairN (lit 2) s := by
    rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
  have local2 (s:M):GroundedMP.nextM (pairN (lit 2) s) i=
      if i=Z then pairN (lit 4) (Identity.nodeM Z (GroundedMP.pRaw s) (consN (rawPos (GroundedMP.pRaw s)) (GroundedMP.stage2End s)) Z)
      else pairN (lit 4) (Identity.nodeM Z (GroundedMP.qRaw s) (consN (rawNeg (GroundedMP.qRaw s)) (GroundedMP.stage2End s)) Z) := by
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (nzLit 2 (by decide)),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]
  rw [receiptExact,rankExact,rankExact]
  cases h with
  | stage0 s h tag =>
    rw [local0]
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff0,coeff3]
      apply regularInfo
      · exact .inl (leTrans (MP.twiceHeight _ _ (GroundedMP.childHeightStrictGround s h tag).1) (leStep _))
      · rw [countSource _ _ (nL 3 2 (by decide)) (nL 3 4 (by decide)),tripleZ]; exact fun _=>leZ _
    · rw [ite_eq_right z,coeff0,coeff1]
      apply regularInfo
      · exact .inl (leR _)
      · rw [countSource _ _ (nL 1 2 (by decide)) (nL 1 4 (by decide)),tripleZ];exact fun _=>leZ _
  | stage1 s h tag =>
    rw [local1,show coeff (pairN O s)=MP.twice (F (MP.proofM s)) from coeff1 s]
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff3]
      apply regularInfo
      · exact .inl (MP.twiceHeight _ _ (GroundedMP.childHeightStrictGround s h tag).2)
      · rw [countSource _ _ (nL 3 2 (by decide)) (nL 3 4 (by decide)),tripleZ];exact fun _=>leZ _
    · rw [ite_eq_right z,coeff2]
      apply regularInfo
      · left
        have nz:= (proofRead h).1
        rcases casesZS (F (MP.proofM s)) with zz|⟨w,ww⟩
        · exact False.elim (nz zz)
        · rw [ww];exact leTrans (leSucc (leZ _)) (leParts _ _)
      · rw [count2]
        rw [show MP.payloadM (pairN O s)=s from sndPair _ _] at sourceBound
        exact fun _=>Preproof.mpScaledConjBudget s d c h tag sourceBound paid
  | stage2 s h tag =>
    rw [local2,coeff2]
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff4,count4,count2]
      apply regularInfo
      · exact .inr ⟨rfl,GroundedMP.countBoundLeft _ _ h tag⟩
      · exact fun h=>False.elim (notLT _ h)
    · rw [ite_eq_right z,coeff4,count4,count2]
      apply regularInfo
      · exact .inr ⟨rfl,GroundedMP.countBoundRight _ _ h tag⟩
      · exact fun h=>False.elim (notLT _ h)
  | source s h =>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (nzLit 3 (by decide) a)
    · exact False.elim (nL 3 1 (by decide) a)
    · exact False.elim (nL 3 2 (by decide) a)
  | identity s h =>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (nzLit 4 (by decide) a)
    · exact False.elim (nL 4 1 (by decide) a)
    · exact False.elim (nL 4 2 (by decide) a)

#print axioms stepReceipt
end PALogic.Spec.PA.Signed.NormalizedMP

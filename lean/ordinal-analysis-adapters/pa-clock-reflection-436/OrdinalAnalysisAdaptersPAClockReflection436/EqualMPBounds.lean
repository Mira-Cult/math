import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceMPHandoff
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPCutBound
import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankPadding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMP.Equal
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedMP
open PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem tripleZ:triple (Z:M)=Z:=by unfold triple;rw [addZ,addZ]

def targetCoeffPR:PR 1:=one pred coeffPR
def targetTailPR:PR 2:=
  let p:PR 2:=.proj 0
  let d:PR 2:=.proj 1
  eqIf (one MP.modeP p) (constant 2) (one pred (triplePR (one countPR p))) (crossBudgetPR d)
def targetCoeff (p:M):M:=at1 targetCoeffPR p
def targetTail (p d:M):M:=at2 targetTailPR p d
theorem targetCoeffExact (p:M):targetCoeff p=P (coeff p):=by unfold targetCoeff targetCoeffPR at1;rw [oneE,predE];rfl
theorem targetTailExact (p d:M):targetTail p d=if MP.modeM p=lit 2 then P (triple (count p)) else crossBudget d:=by
  unfold targetTail targetTailPR at2
  simp only [eqIfE',oneE,Equations.proj,constE,predE,tripleExact,crossBudgetExact]
  rfl

theorem childCoord (p i d:M)(h:Guard p d)(live:MP.modeM p<ₚlit 3):
    let q:=GroundedMP.nextM p i
    (coeff q<ₚtargetCoeff p∨coeff q=targetCoeff p∧triple (count q)≤ₚtargetTail p d) ∧
    (MP.modeM p=lit 2∨triple (count q)≤ₚcrossBudget d) ∧
    (targetCoeff p<ₚcoeff p∨targetCoeff p=coeff p∧targetTail p d<ₚtriple (count p)) := by
  dsimp only
  obtain ⟨hv,b⟩:=h
  cases hv with
  | stage0 s h tag =>
    rw [show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _] at b
    rw [GroundedMP.nextExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left rfl,targetCoeffExact,coeff0,predS,targetTailExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,ite_eq_right (show (Z:M)≠lit 2 from fun e=>Equations.nz _ e.symm)]
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff3,countSource _ _ (nL 3 2 (by decide)) (nL 3 4 (by decide)),tripleZ]
      exact ⟨.inl (MP.twiceHeight _ _ (GroundedMP.childHeightStrictGround s h tag).1),.inr (leZ _),.inl (leR _)⟩
    · rw [ite_eq_right z,coeff1,countSource _ _ (nL 1 2 (by decide)) (nL 1 4 (by decide)),tripleZ]
      exact ⟨.inr ⟨rfl,leZ _⟩,.inr (leZ _),.inl (leR _)⟩
  | stage1 s h tag =>
    have bd:=b.resolve_left (fun e=>nL 1 4 (by decide) ((show (O:M)=lit 1 from rfl).symm.trans ((show MP.modeM (pairN O s)=O from fstPair _ _).symm.trans e)))
    rw [show MP.payloadM (pairN O s)=s from sndPair _ _] at bd
    have nz:MP.twice (F (MP.proofM s))≠Z:=by
      intro z
      have eq: F (MP.proofM s)≤ₚZ:=z ▸ leParts (F (MP.proofM s)) (F (MP.proofM s))
      unfold LEq at eq;rw [subZ] at eq
      exact (proofRead h).1 eq
    obtain ⟨v,e⟩:∃ v,MP.twice (F (MP.proofM s))=S v:=(casesZS _).resolve_left nz
    rw [GroundedMP.nextExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl),targetCoeffExact,show coeff (pairN O s)=MP.twice (F (MP.proofM s)) from coeff1 s,e,predS,targetTailExact,show MP.modeM (pairN O s)=O from fstPair _ _,ite_eq_right (show (O:M)≠lit 2 from nL 1 2 (by decide))]
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff3,countSource _ _ (nL 3 2 (by decide)) (nL 3 4 (by decide)),tripleZ]
      have le:S (MP.twice (F (MP.proofM (GroundedMP.secondChild s))))≤ₚv:=by
        have lt:=MP.twiceHeight _ _ (GroundedMP.childHeightStrictGround s h tag).2
        rw [e] at lt
        exact lePred lt
      refine ⟨?_,.inr (leZ _),.inl (leR _)⟩
      rcases ltOrEq le with l|q
      · exact .inl l
      · exact .inr ⟨q,leZ _⟩
    · rw [ite_eq_right z,coeff2,count2]
      have le:triple (MP.conjCount s)≤ₚcrossBudget d:=mpScaledConjBudget _ _ _ h tag bd (leR _)
      refine ⟨?_,.inr le,.inl (leR _)⟩
      rcases ltOrEq (leZ v) with l|q
      · exact .inl l
      · exact .inr ⟨q,le⟩
  | stage2 s h tag =>
    rw [GroundedMP.nextExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (show (lit 2:M)≠Z from Equations.nz _),ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl,targetCoeffExact,coeff2,predZ,targetTailExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,ite_eq_left rfl,count2]
    have finish (q:M)(lt:q<ₚMP.conjCount s):
        triple q≤ₚP (triple (MP.conjCount s)) ∧ P (triple (MP.conjCount s))<ₚtriple (MP.conjCount s):=by
      have room:=tripleRoom lt
      have nz:triple (MP.conjCount s)≠Z:=fun e=>noSuccZ _ (e ▸ room)
      rcases casesZS (triple (MP.conjCount s)) with z|⟨u,e⟩
      · exact False.elim (nz z)
      · rw [e] at room
        rw [e,predS]
        exact ⟨leTrans (leStep _) (lePred room),leR _⟩
    by_cases z:i=Z
    · rw [ite_eq_left z,coeff4,count4]
      have f:=finish _ (GroundedMP.countBoundLeft s (consN (rawPos (GroundedMP.pRaw s)) (GroundedMP.stage2End s)) h tag)
      exact ⟨.inr ⟨rfl,f.1⟩,.inl rfl,.inr ⟨rfl,f.2⟩⟩
    · rw [ite_eq_right z,coeff4,count4]
      have f:=finish _ (GroundedMP.countBoundRight s (consN (rawNeg (GroundedMP.qRaw s)) (GroundedMP.stage2End s)) h tag)
      exact ⟨.inr ⟨rfl,f.1⟩,.inl rfl,.inr ⟨rfl,f.2⟩⟩
  | source s h =>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s h =>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

#print axioms childCoord
end PALogic.Spec.PA.Signed.NormalizedMP.Equal

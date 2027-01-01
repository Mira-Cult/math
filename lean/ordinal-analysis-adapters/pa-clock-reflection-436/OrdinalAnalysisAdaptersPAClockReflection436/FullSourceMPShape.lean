import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceCapRead
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceMP
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem mpLeafFields (s d:M):
    let p:=UnifiedSource.leafM O s d
    endM p=GroundedMP.endM s ∧ ordM p=NormalizedMP.rankM s∧cutM p=syntaxBudget d∧accM p=Z:=by
  dsimp only
  obtain ⟨_,he,ho,hc,ha,_,_,_⟩:=UnifiedSource.fields O s d
  unfold UnifiedSource.endOf at he
  rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl] at he
  unfold UnifiedSource.ordOf at ho
  rw [ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl] at ho
  unfold UnifiedSource.cutOf at hc
  rw [ite_eq_right (show (O:M)≠lit 2 from nL 1 2 (by decide))] at hc
  exact ⟨he,ho,hc,ha⟩

theorem mpEnd0 (s:M):GroundedMP.endM (pairN Z s)=GroundedMP.frameEnd s:=by
  rw [GroundedMP.endExact,show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _]
  simp [nL 0 1 (by decide),show (Z:M)≠lit 2 from nL 0 2 (by decide),show (Z:M)≠lit 4 from nL 0 4 (by decide),show (Z:M)≠lit 1 from fun h=>Equations.nz _ h.symm]
theorem mpEnd1 (s:M):GroundedMP.endM (pairN O s)=GroundedMP.stage1End s:=by
  rw [GroundedMP.endExact,show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _,ite_eq_left (show (O:M)=lit 1 from rfl)]
theorem mpEnd2 (s:M):GroundedMP.endM (pairN (lit 2) s)=GroundedMP.stage2End s:=by
  rw [GroundedMP.endExact,show MP.modeM (pairN (lit 2) s)=lit 2 from fstPair _ _,show MP.payloadM (pairN (lit 2) s)=s from sndPair _ _,ite_eq_right (nL 2 1 (by decide)),ite_eq_left rfl]

theorem mpPrincipalValid (s:M)(h:VProof (MP.proofM s) (MP.formM s))(tag:F (G (MP.proofM s))=Z):
    signedValid (rawNeg (GroundedMP.implication s))∧signedValid (rawNeg (GroundedMP.pRaw s)):=by
  have read:=acceptedMPMachine _ _ h tag
  have hp:at1 formHeightPR (GroundedMP.pRaw s)≠Z:=by rw [GroundedMP.pRawExact];exact groundRangeValid _ _ ((vFormIff _).mp read.1).2 _
  have hq:at1 formHeightPR (GroundedMP.qRaw s)≠Z:=by rw [GroundedMP.qRawExact];exact groundRangeValid _ _ ((vFormIff _).mp read.2.1).2 _
  refine ⟨(validNeg _).mpr ?_,(validNeg _).mpr hp⟩
  rw [GroundedMP.implicationExact,formImp]
  exact (bPos _ _).mpr ⟨hp,hq⟩

/-- Actual three MP stages have two cut rules at the checked finite cut
degree, then the dual conjunction. This fixes the literal principal and
selected branch for each source step, not just a semantic equivalence. -/
theorem mpShape (p i d:M)(h:UnifiedSource.Guard1 p d):
    ruleShape (UnifiedSource.leafM O p d) i (NormalizedMP.ruleM p i):=by
  have live:=h.2.1
  have b:=h.1.2
  have v:=h.1.1
  cases v with
  | stage0 s hp tg=>
    have bound:G (MP.proofM s)≤ₚd:=by
      rw [show MP.modeM (pairN Z s)=Z from fstPair _ _,show MP.payloadM (pairN Z s)=s from sndPair _ _] at b
      exact b.resolve_left (fun h=>Equations.nz _ h.symm)
    have loc:=NormalizedMP.cutView0 s i hp tg
    rw [loc.1]
    apply (tagCutShape _ _ _ (ruleViewFields (lit 6) _ _ _).1).mpr
    rw [(ruleViewFields (lit 6) _ _ _).2.1,(ruleViewFields (lit 6) _ _ _).2.2.2,(mpLeafFields _ _).2.2.1]
    refine ⟨(mpPrincipalValid s hp tg).1,(mpGroundCutBound s d hp tg bound).1,?_⟩
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  | stage1 s hp tg=>
    have bound:G (MP.proofM s)≤ₚd:=by
      rw [show MP.modeM (pairN O s)=O from fstPair _ _,show MP.payloadM (pairN O s)=s from sndPair _ _] at b
      exact b.resolve_left (nL 1 4 (by decide))
    have loc:=NormalizedMP.cutView1 s i
    rw [loc.1]
    apply (tagCutShape _ _ _ (ruleViewFields (lit 6) _ _ _).1).mpr
    rw [(ruleViewFields (lit 6) _ _ _).2.1,(ruleViewFields (lit 6) _ _ _).2.2.2,(mpLeafFields _ _).2.2.1]
    refine ⟨(mpPrincipalValid s hp tg).2,(mpGroundCutBound s d hp tg bound).2,?_⟩
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  | stage2 s hp tg=>
    have loc:=NormalizedMP.conjunctionView s i
    rw [loc.1]
    let A:=rawNeg (GroundedMP.implication s)
    let B:=if i=Z then rawPos (GroundedMP.pRaw s) else rawNeg (GroundedMP.qRaw s)
    change ruleShape _ i (ruleViewM O A Z B)
    have f:=ruleViewFields (O:M) A Z B
    unfold ruleShape
    dsimp only
    rw [f.1,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠lit 7 from nL 1 7 (by decide)),ite_eq_right (show (O:M)≠lit 6 from nL 1 6 (by decide)),ite_eq_left rfl,f.2.1,f.2.2.2]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rw [f.2.1];exact (mpPrincipalValid s hp tg).1
    · rw [f.2.1,(mpLeafFields _ _).1,mpEnd2];exact loc.2.1
    · rw [f.2.1,f.1]
      unfold viewTag A
      rw [GroundedMP.implicationExact,principalImpNeg,pv,fstPair];rfl
    · unfold B
      rw [branchOfExact]
      unfold A viewTag viewLeft viewRight
      rw [loc.2.2.1]
      simp only [pv,fstPair,sndPair,show (lit 1:M)=O from rfl,ite_eq_left rfl];rfl

  | source s hp=>
    rw [show MP.modeM (pairN (lit 3) s)=lit 3 from fstPair _ _] at live
    exact False.elim (notLT _ live)
  | identity s hp=>
    rw [show MP.modeM (pairN (lit 4) s)=lit 4 from fstPair _ _] at live
    exact False.elim (notLT _ (leTrans live (leStep _)))

#print axioms mpShape
end PALogic.Spec.PA.Signed.Preproof.FullSource

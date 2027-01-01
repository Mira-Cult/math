import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.Preproof (unaryIntro pairIntro subSeq)
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def capPR : PR 1:=normMaxPR (one resourceBoundPR endPR) (normMaxPR (one saved originalP) replyP)
def cap (s:M):M:=at1 capPR s
theorem capExact (s:M):cap s=normMax (resourceBound (endM s)) (normMax (Identity.replyM (G (original s))) (reply s)):=by
  unfold cap capPR at1
  simp only [normMaxExact,oneE]
  have e (q:M) : at1 saved q=Identity.replyM (G q):=by unfold saved actualP at1;rw [oneE];rfl
  rw [e]
  rfl
theorem capBounds (s C:M):cap s≤ₚC↔resourceBound (endM s)≤ₚC∧Identity.replyM (G (original s))≤ₚC∧reply s≤ₚC:=by
  rw [capExact,normMaxLe,normMaxLe]

theorem rawBranchSigns (q i:M)(h:pairedValid q)(nz:F (pairRule (G q) i)≠Z):
    F (F (G (pairRule (G q) i)))≠lit 3 ∧ F (G (G (pairRule (G q) i)))≠lit 3:=by
  let p:=G q
  rcases phaseCases q h with ph|ph
  · have r:=pairRulePos p i ph
    have n:F (principalM (rawPos (PairedIdentity.plusM p)) i)≠Z:=r ▸ nz
    rcases principalPosShape _ _ n with t|t|t
    · have e:pairN (lit 3) (pairN (F (G (PairedIdentity.plusM p))) (G (G (PairedIdentity.plusM p))))=PairedIdentity.plusM p:=by rw [decodePair,←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalImpPos,pv,sndPair,fstPair,sndPair,rawNeg,rawPos,fstPair,fstPair]
      exact ⟨litNe 1 3 (by decide),litNe 0 3 (by decide)⟩
    · have e:pairN (lit 4) (G (PairedIdentity.plusM p))=PairedIdentity.plusM p:=by rw [←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalNegPos,pv,sndPair,fstPair,sndPair,rawNeg,fstPair,fstZ]
      exact ⟨litNe 1 3 (by decide),litNe 0 3 (by decide)⟩
    · have e:pairN (lit 5) (pairN (F (G (PairedIdentity.plusM p))) (G (G (PairedIdentity.plusM p))))=PairedIdentity.plusM p:=by rw [decodePair,←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalAllPos,pv,sndPair,fstPair,sndPair,rawPos,fstPair,fstZ]
      exact ⟨litNe 0 3 (by decide),litNe 0 3 (by decide)⟩
  · have r:=pairRuleNeg p i ph
    rcases negShape q h ph with t|t|t
    · have e:pairN (lit 3) (pairN (F (G (minusM p))) (G (G (minusM p))))=minusM p:=by rw [decodePair,←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalImpNeg,pv,sndPair,fstPair,sndPair,rawPos,rawNeg,fstPair,fstPair]
      exact ⟨litNe 0 3 (by decide),litNe 1 3 (by decide)⟩
    · have e:pairN (lit 4) (G (minusM p))=minusM p:=by rw [←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalNegNeg,pv,sndPair,fstPair,sndPair,rawPos,fstPair,fstZ]
      exact ⟨litNe 0 3 (by decide),litNe 0 3 (by decide)⟩
    · have e:pairN (lit 5) (pairN (F (G (minusM p))) (G (G (minusM p))))=minusM p:=by rw [decodePair,←t,decodePair]
      rw [r];nth_rewrite 1 2 [←e]
      rw [principalAllNeg,pv,sndPair,fstPair,sndPair,rawNeg,fstPair,fstZ]
      exact ⟨litNe 1 3 (by decide),litNe 0 3 (by decide)⟩

theorem branchNonAbsence (s i:M)(h:Valid s)(live:Live s i):
    F (G (G (G (ruleM s i))))≠lit 3:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz: F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    rw [ruleNormal,ite_eq_right nz,viewM,sndPair,sndPair,sndPair]
    by_cases k:nextKind (normalM q) i=O
    · rw [ite_eq_left k,fstPair];exact litNe 2 3 (by decide)
    · rw [ite_eq_right k,rawBranch]
      have z:=rawBranchSigns q i hq.1 nz
      by_cases t:F (pairRule (G q) i)=O
      · rw [ite_eq_left t];by_cases u:i=Z
        · rw [ite_eq_left u];exact z.1
        · rw [ite_eq_right u];exact z.2
      · rw [ite_eq_right t];exact z.1
  · rw [rulePending,viewM,sndPair,sndPair,sndPair]
    exact (rawBranchSigns q j hq.1 (by rw [t];exact Equations.nz _)).2

/-- Every actual witness (including fixed inversion indices inherited
from a source leaf) is bounded by the selected index or the stored cap. -/
theorem witnessCap (s i C:M)(h:Valid s)(hc:cap s≤ₚC)(hi:i≤ₚC):
    F (G (G (ruleM s i)))≤ₚC:=by
  have b:=(capBounds s C).mp hc
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · rw [(normalFields q).2.1] at b
    rw [ruleNormal]
    by_cases z:F (pairRule (G q) i)=Z
    · rw [ite_eq_left z,viewM,sndPair,sndPair,fstPair];exact leZ _
    · rw [ite_eq_right z,viewM,sndPair,sndPair,fstPair,pairWitnessRead]
      split
      · exact hi
      · exact b.2.1
  · rw [(pendingFields q j).2.1,(pendingFields q j).2.2] at b
    rw [rulePending,viewM,sndPair,sndPair,fstPair,pairWitnessRead]
    split
    · exact b.2.2
    · exact b.2.1

theorem nextEndCap (s i C:M)(h:Valid s)(live:Live s i)(hc:cap s≤ₚC)(hi:i≤ₚC):
    resourceBound (nextEnd s i)≤ₚC:=by
  let v:=ruleM s i
  have loc:=stepLocal s i h live
  change _ ∧ (if F v=lit 3 then _ else _) at loc
  have b:=(capBounds s C).mp hc
  have hn:=branchNonAbsence s i h live
  by_cases tag:F v=lit 3
  · rw [ite_eq_left tag] at loc
    have reordered:subSeq (nextEnd s i) (consN (absent (F (G (G v)))) (consN (G (G (G v))) (endM s))):=by
      intro x hx;have e:=loc.2 x hx
      rw [memberCons,memberCons] at e ⊢
      rcases e with e|e|e
      · exact .inr (.inl e)
      · exact .inl e
      · exact .inr (.inr e)
    exact leTrans (Preproof.resourceUniversalBranch _ _ _ _ hn reordered)
      ((normMaxLe _ _ _).mpr ⟨witnessCap s i C h hc hi,b.1⟩)
  · rw [ite_eq_right tag] at loc
    exact leTrans (Preproof.resourceOrdinaryBranch _ _ _ hn loc.2) b.1

theorem advanceSavedBound (q j C:M)(h:pairedValid q)(nz:F (pairRule (G q) j)≠Z)(hj:j≤ₚC):
    Identity.replyM (G (pairedAdvance q j))≤ₚC:=by
  rcases phaseCases q h with ph|ph
  · rw [(advancePosFields q j ph nz).2.2];exact hj
  · rw [(advanceNegFields q j ph nz).2];exact leZ _

/-- The actual selected non-resource successor retains its full
numerical cap, including the extra pending disjunction and saved
universal reply. -/
theorem nextCap (s i C:M)(h:Valid s)(live:Live s i)(hc:cap s≤ₚC)(hi:i≤ₚC)(kind:nextKind s i=Z):
    cap (nextPayload s i)≤ₚC:=by
  have b:=(capBounds s C).mp hc
  have endB:=nextEndCap s i C h live hc hi
  rw [nextEndExact,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)] at endB
  apply (capBounds _ _).mpr
  refine ⟨endB,?_⟩
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz: F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    rw [(normalFields q).2.1] at b
    rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
    by_cases t:F (pairRule (G q) i)=lit 2
    · rw [ite_eq_left t,(pendingFields q i).2.1,(pendingFields q i).2.2];exact ⟨b.2.1,hi⟩
    · rw [ite_eq_right t]
      by_cases u:F (pairRule (G q) i)=lit 3
      · rw [ite_eq_left u,(normalFields _).2.1,(normalFields _).2.2,(markerFields _ _).2.2.2.2.2]
        exact ⟨advanceSavedBound q i C hq.1 nz hi,leZ _⟩
      · rw [ite_eq_right u,(normalFields _).2.1,(normalFields _).2.2]
        exact ⟨advanceSavedBound q i C hq.1 nz hi,leZ _⟩
  · rw [(pendingFields q j).2.2] at b
    rw [nextPayloadPending,(normalFields _).2.1,(normalFields _).2.2]
    exact ⟨advanceSavedBound q j C hq.1 (by rw [t];exact Equations.nz _) b.2.2,leZ _⟩

#print axioms witnessCap
#print axioms nextCap
end PALogic.Spec.PA.Signed.PairedProper

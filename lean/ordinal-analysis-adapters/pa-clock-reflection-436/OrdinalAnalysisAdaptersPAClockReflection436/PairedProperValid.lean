import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperRule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

omit [Model M] in
theorem phaseCases (q:M)(h:pairedValid q):Identity.phM (G q)=Z∨Identity.phM (G q)=O:=h.2.2.2.2.2.1

theorem rawPosTags (q i:M)(ph:Identity.phM (G q)=Z)(nz:F (pairRule (G q) i)≠Z):
    F (pairRule (G q) i)=lit 2∨F (pairRule (G q) i)=lit 3∨F (pairRule (G q) i)=lit 5:=by
  rw [pairRulePos _ _ ph] at nz ⊢
  exact principalPosTags _ _ nz

theorem negShape (q:M)(h:pairedValid q)(ph:Identity.phM (G q)=O):
    F (minusM (G q))=lit 3∨F (minusM (G q))=lit 4∨F (minusM (G q))=lit 5:=by
  let d:=mateDecode (F q)
  have hv:d.Realizes (G q):=(mateRealizesExact _ _).mp h
  have same:F (PairedIdentity.plusM (G q))=F (minusM (G q)):=by rw [hv.2.1,hv.2.2.1];exact mateTags d hv.1
  have nz:F (principalM (rawPos (PairedIdentity.plusM (G q))) (Identity.replyM (G q)))≠Z:=(hv.2.2.2.2.2.2 ph).1
  exact same ▸ principalPosShape _ _ nz

theorem rawNegTags (q i:M)(h:pairedValid q)(ph:Identity.phM (G q)=O):
    F (pairRule (G q) i)=O∨F (pairRule (G q) i)=lit 4∨F (pairRule (G q) i)=lit 5:=by
  rw [pairRuleNeg _ _ ph]
  rcases negShape q h ph with a|a|a
  · have e:pairN (lit 3) (pairN (F (G (minusM (G q)))) (G (G (minusM (G q)))))=minusM (G q):=by rw [decodePair,←a,decodePair]
    rw [←e]
    rw [principalImpNeg,pv,fstPair];exact .inl rfl
  · have e:pairN (lit 4) (G (minusM (G q)))=minusM (G q):=by rw [←a,decodePair]
    rw [←e]
    rw [principalNegNeg,pv,fstPair];exact .inr (.inr rfl)
  · have e:pairN (lit 5) (pairN (F (G (minusM (G q)))) (G (G (minusM (G q)))))=minusM (G q):=by rw [decodePair,←a,decodePair]
    rw [←e]
    rw [principalAllNeg,pv,fstPair];exact .inr (.inl rfl)

theorem universalPhase (q i:M)(h:pairedValid q)(t:F (pairRule (G q) i)=lit 3):
    Identity.phM (G q)=Z:=by
  rcases phaseCases q h with z|o
  · exact z
  · rcases rawNegTags q i h o with e|e|e <;> rw [t] at e
    · exact False.elim (litNe 3 1 (by decide) e)
    · exact False.elim (litNe 3 4 (by decide) e)
    · exact False.elim (litNe 3 5 (by decide) e)

theorem existentialPhase (q i:M)(h:pairedValid q)(t:F (pairRule (G q) i)=lit 4):
    Identity.phM (G q)=O∧F (PairedIdentity.plusM (G q))=lit 5:=by
  rcases phaseCases q h with z|o
  · have nz:F (pairRule (G q) i)≠Z:=by rw [t];exact Equations.nz _
    rcases rawPosTags q i z nz with e|e|e <;> rw [t] at e
    · exact False.elim (litNe 4 2 (by decide) e)
    · exact False.elim (litNe 4 3 (by decide) e)
    · exact False.elim (litNe 4 5 (by decide) e)
  · refine ⟨o,?_⟩
    let d:=mateDecode (F q)
    have hv:d.Realizes (G q):=(mateRealizesExact _ _).mp h
    have same:F (PairedIdentity.plusM (G q))=F (minusM (G q)):=by rw [hv.2.1,hv.2.2.1];exact mateTags d hv.1
    have neg:F (principalM (rawNeg (minusM (G q))) (Identity.replyM (G q)))=lit 4:=by rwa [pairRuleNeg _ _ o] at t
    have r:=negShape q h o
    rcases r with a|a|a
    · have e:pairN (lit 3) (pairN (F (G (minusM (G q)))) (G (G (minusM (G q)))))=minusM (G q):=by rw [decodePair,←a,decodePair]
      nth_rewrite 1 [←e] at neg
      rw [principalImpNeg,pv,fstPair] at neg
      exact False.elim (litNe 1 4 (by decide) neg)
    · have e:pairN (lit 4) (G (minusM (G q)))=minusM (G q):=by rw [←a,decodePair]
      nth_rewrite 1 [←e] at neg
      rw [principalNegNeg,pv,fstPair] at neg
      exact False.elim (litNe 5 4 (by decide) neg)
    · exact same.trans a

theorem advancePosFields (q i:M)(ph:Identity.phM (G q)=Z)(nz:F (pairRule (G q) i)≠Z):
    Identity.phM (G (pairedAdvance q i))=O ∧
    PairedIdentity.plusM (G (pairedAdvance q i))=PairedIdentity.plusM (G q) ∧
    Identity.replyM (G (pairedAdvance q i))=i:=by
  rw [pairedAdvanceRead,sndPair,pairNextPos _ _ ph nz]
  have fs:=pairNodeFields (O:M) (PairedIdentity.plusM (G q)) (minusM (G q))
    (consN (F (G (pairRule (G q) i))) (if F (pairRule (G q) i)=lit 2 then consN (G (G (pairRule (G q) i))) (Identity.seqM (G q)) else Identity.seqM (G q))) i
  exact ⟨fs.1,fs.2.1,fs.2.2.2.2⟩

theorem advanceNegFields (q i:M)(ph:Identity.phM (G q)=O)(nz:F (pairRule (G q) i)≠Z):
    Identity.phM (G (pairedAdvance q i))=Z ∧ Identity.replyM (G (pairedAdvance q i))=Z:=by
  rw [pairedAdvanceRead,sndPair,pairNextNeg _ _ ph nz]
  exact ⟨(pairNodeFields ..).1,(pairNodeFields ..).2.2.2.2⟩

theorem positiveAllTag (q i:M)(ph:Identity.phM (G q)=Z)(all:F (PairedIdentity.plusM (G q))=lit 5):
    F (pairRule (G q) i)=lit 3:=by
  have eq:pairN (lit 5) (pairN (F (G (PairedIdentity.plusM (G q)))) (G (G (PairedIdentity.plusM (G q)))))=PairedIdentity.plusM (G q):=by rw [decodePair,←all,decodePair]
  rw [pairRulePos _ _ ph]
  nth_rewrite 1 [←eq]
  rw [principalAllPos,pv,fstPair]

theorem advanceAdmitted (q i:M)(hq:admitted q)(nz:F (pairRule (G q) i)≠Z):
    admitted (if F (pairRule (G q) i)=lit 3 then addMarker (pairedAdvance q i) i else pairedAdvance q i):=by
  have hv:pairedValid (pairedAdvance q i):=(pairedStep q i hq.1).1
  by_cases t:F (pairRule (G q) i)=lit 3
  · rw [ite_eq_left t]
    refine ⟨addMarkerValid _ _ hv,?_⟩
    obtain ⟨_,ph,_,_,w,j⟩:=markerFields (pairedAdvance q i) i
    have pos:=advancePosFields q i (universalPhase q i hq.1 t) nz
    unfold MarkerOK
    rw [w,j,pos.2.2]
    exact fun _ _=>memberHead _ _
  · rw [ite_eq_right t]
    refine ⟨hv,?_⟩
    unfold MarkerOK
    rcases phaseCases q hq.1 with ph|ph
    · have f:=advancePosFields q i ph nz
      intro _ all
      rw [f.2.1] at all
      exact False.elim (t (positiveAllTag q i ph all))
    · have f:=advanceNegFields q i ph nz
      rw [f.1]
      exact fun z=>False.elim (Equations.nz _ z.symm)

def Live (s i:M):Prop:=F (ruleM s i)≠Z

theorem liveNormal (q i:M):Live (normalM q) i↔F (pairRule (G q) i)≠Z:=by
  unfold Live
  rw [ruleNormal]
  by_cases z:F (pairRule (G q) i)=Z <;> simp [z,viewM,fstPair]

theorem nextValid (s i:M)(h:Valid s)(live:Live s i)(kind:nextKind s i=Z):Valid (nextPayload s i):=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz: F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
    by_cases t:F (pairRule (G q) i)=lit 2
    · rw [ite_eq_left t];exact pendingValid q i hq t
    · rw [ite_eq_right t]
      have a:=advanceAdmitted q i hq nz
      by_cases b:F (pairRule (G q) i)=lit 3
      · rw [ite_eq_left b] at a ⊢;exact normalValid _ a
      · rw [ite_eq_right b] at a ⊢;exact normalValid _ a
  · rw [nextPayloadPending]
    have nz:F (pairRule (G q) j)≠Z:=by rw [t];exact Equations.nz _
    have a:=advanceAdmitted q j hq nz
    rw [ite_eq_right (by rw [t];exact litNe 2 3 (by decide))] at a
    exact normalValid _ a

#print axioms advanceAdmitted
#print axioms nextValid
end PALogic.Spec.PA.Signed.PairedProper

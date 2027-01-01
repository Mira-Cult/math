import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityWitness
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceBranch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
private theorem zNe3 : (Z:M)≠lit 3:=litNe 0 3 (by decide)
private theorem oNe3 : (O:M)≠lit 3:=litNe 1 3 (by decide)

def capPR :PR 1:=normMaxPR (one resourceBoundPR NormalizedIdentity.endPR)
  (normMaxPR (one Identity.replyP originalP) replyP)
def cap (s:M):M:=at1 capPR s
theorem capExact (s:M):cap s=normMax (resourceBound (NormalizedIdentity.endM s))
  (normMax (Identity.replyM (original s)) (reply s)):=by
  unfold cap capPR at1
  simp only [normMaxExact,oneE];rfl

theorem capBounds (s n:M):cap s≤ₚn↔
    resourceBound (NormalizedIdentity.endM s)≤ₚn∧Identity.replyM (original s)≤ₚn∧reply s≤ₚn:=by
  rw [capExact,normMaxLe,normMaxLe]

private theorem originalSigns (p i:M)(h:Identity.identityAdmitted p)(nz:F (Identity.ruleM p i)≠Z):
    F (F (G (Identity.ruleM p i)))≠lit 3∧F (G (G (Identity.ruleM p i)))≠lit 3:=by
  have old:=(Identity.identityAdmittedExact _).mp h
  let a:=Identity.formM p
  have eq:pairN (F a) (pairN (F (G a)) (G (G a)))=a:=by rw [decodePair,decodePair]
  rcases old.2.2.2.1 with z|o
  · have rr:=Identity.ruleAtZero p i z
    have pos:F (principalM (rawPos a) i)≠Z:=rr ▸ nz
    rcases principalPosShape a i pos with tag|tag|tag
    · have e:pairN (lit 3) (pairN (F (G a)) (G (G a)))=a:=by rw [←tag,eq]
      have r:Identity.ruleM p i=pv 2 (rawNeg (F (G a))) (rawPos (G (G a))):=by rw [rr];change principalM (rawPos a) i=_;nth_rewrite 1 [←e];exact principalImpPos _ _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawPos,rawNeg,fstPair,fstPair]
      exact ⟨oNe3,zNe3⟩
    · have e:pairN (lit 4) (G a)=a:=by rw [←tag,decodePair]
      have r:Identity.ruleM p i=pv 5 (rawNeg (G a)) Z:=by rw [rr];change principalM (rawPos a) i=_;nth_rewrite 1 [←e];exact principalNegPos _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawNeg,fstPair,fstZ]
      exact ⟨oNe3,zNe3⟩
    · have e:pairN (lit 5) (pairN (F (G a)) (G (G a)))=a:=by rw [←tag,eq]
      have r:Identity.ruleM p i=pv 3 (rawPos (instRaw (F (G a)) (G (G a)) i)) Z:=by rw [rr];change principalM (rawPos a) i=_;nth_rewrite 1 [←e];exact principalAllPos _ _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawPos,fstPair,fstZ]
      exact ⟨zNe3,zNe3⟩
  · have rr:=Identity.ruleAtOne p i o
    have pos:= (old.2.2.2.2 o).1
    rcases principalPosShape a (Identity.replyM p) pos with tag|tag|tag
    · have e:pairN (lit 3) (pairN (F (G a)) (G (G a)))=a:=by rw [←tag,eq]
      have r:Identity.ruleM p i=pv 1 (rawPos (F (G a))) (rawNeg (G (G a))):=by rw [rr];change principalM (rawNeg a) (Identity.replyM p)=_;nth_rewrite 1 [←e];exact principalImpNeg _ _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawPos,rawNeg,fstPair,fstPair]
      exact ⟨zNe3,oNe3⟩
    · have e:pairN (lit 4) (G a)=a:=by rw [←tag,decodePair]
      have r:Identity.ruleM p i=pv 5 (rawPos (G a)) Z:=by rw [rr];change principalM (rawNeg a) (Identity.replyM p)=_;nth_rewrite 1 [←e];exact principalNegNeg _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawPos,fstPair,fstZ]
      exact ⟨zNe3,zNe3⟩
    · have e:pairN (lit 5) (pairN (F (G a)) (G (G a)))=a:=by rw [←tag,eq]
      have r:Identity.ruleM p i=pv 4 (rawNeg (instRaw (F (G a)) (G (G a)) (Identity.replyM p))) Z:=by rw [rr];change principalM (rawNeg a) (Identity.replyM p)=_;nth_rewrite 1 [←e];exact principalAllNeg _ _ _
      rw [r,pv,sndPair,fstPair,sndPair,rawNeg,fstPair,fstZ]
      exact ⟨oNe3,zNe3⟩

theorem branchNonAbsence (s i:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    F (G (G (G (ResourceIdentity.ruleM s i))))≠lit 3:=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [ruleExact]
    by_cases k:nextKind (normalM p) i=O
    · rw [ite_eq_left k,viewM,sndPair,sndPair,sndPair,included,fstPair];exact litNe 2 3 (by decide)
    · rw [ite_eq_right k,NormalizedIdentity.ruleNormal,viewM,sndPair,sndPair,sndPair,Identity.selectBranchExact]
      have z:=originalSigns p i hp ((liveNormal p i).mp live)
      by_cases t:F (Identity.ruleM p i)=O
      · rw [ite_eq_left t];by_cases u:i=Z
        · rw [ite_eq_left u];exact z.1
        · rw [ite_eq_right u];exact z.2
      · rw [ite_eq_right t];exact z.1
  · rw [ruleExact,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),NormalizedIdentity.rulePending,viewM,sndPair,sndPair,sndPair]
    exact (originalSigns p j hp (by rw [t];exact Equations.nz _)).2

/-- Every returned witness, even an unused reply stored by the original
identity protocol, is covered by the numerical cap. -/
theorem witnessCap (s i n:M)(h:Valid s)(hc:cap s≤ₚn)(hi:i≤ₚn):
    F (G (G (ResourceIdentity.ruleM s i)))≤ₚn:=by
  have b:=(capBounds s n).mp hc
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [(normalFields p).2.1] at b
    rw [ruleExact]
    by_cases k:nextKind (normalM p) i=O
    · rw [ite_eq_left k,(normalFields p).2.1,viewM,sndPair,sndPair,fstPair]
      rw [Identity.branchWitnessExact];split
      · exact hi
      · exact b.2.1
    · rw [ite_eq_right k,NormalizedIdentity.ruleNormal,viewM,sndPair,sndPair,fstPair,Identity.branchWitnessExact];split
      · exact hi
      · exact b.2.1
  · rw [(pendingFields p j).2.1,(pendingFields p j).2.2] at b
    rw [ruleExact,nextKindPending,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),NormalizedIdentity.rulePending,viewM,sndPair,sndPair,fstPair,Identity.branchWitnessExact]
    split
    · exact b.2.2
    · exact b.2.1

/-- The exact selected child end never introduces a resource index
above the carried cap or the newly supplied reply. -/
theorem nextEndCap (s i n:M)(h:Valid s)(live:NormalizedIdentity.Live s i)(hc:cap s≤ₚn)(hi:i≤ₚn):
    resourceBound (nextEnd s i)≤ₚn:=by
  let v:=ResourceIdentity.ruleM s i
  have loc:=stepLocal s i h live
  change _ ∧ (if F v=lit 3 then _ else _) at loc
  have b:=(capBounds s n).mp hc
  have hn:=branchNonAbsence s i h live
  by_cases tag:F v=lit 3
  · rw [ite_eq_left tag] at loc
    have reordered:subSeq (nextEnd s i) (consN (absent (F (G (G v)))) (consN (G (G (G v))) (NormalizedIdentity.endM s))):=by
      intro x hx;have e:=loc.2 x hx
      rw [memberCons,memberCons] at e ⊢
      rcases e with e|e|e
      · exact .inr (.inl e)
      · exact .inl e
      · exact .inr (.inr e)
    exact leTrans (resourceUniversalBranch _ _ _ _ hn reordered)
      ((normMaxLe _ _ _).mpr ⟨witnessCap s i n h hc hi,b.1⟩)
  · rw [ite_eq_right tag] at loc
    exact leTrans (resourceOrdinaryBranch _ _ _ hn loc.2) b.1

#print axioms capBounds
#print axioms witnessCap
#print axioms nextEndCap
end PALogic.Spec.PA.Signed.ResourceIdentity

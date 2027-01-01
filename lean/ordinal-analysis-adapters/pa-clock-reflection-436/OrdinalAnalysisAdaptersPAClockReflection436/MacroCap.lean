import OrdinalAnalysisAdaptersPAClockReflection436.MacroSavedBound
import OrdinalAnalysisAdaptersPAClockReflection436.MacroBranchSafe
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityCapStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Exact cap of the raw stored query index, pending reply, and actual
retained numerical absence roster. Pure formula code sizes are not
confused with physical queried numerals. -/
def capPR (f:RawFamily):PR 1:=normMaxPR (one resourceBoundPR (endPR f))
  (normMaxPR (one saveP originalP) replyP)
def cap (f:RawFamily)(s:M):M:=at1 (capPR f) s
theorem capExact (f:RawFamily)(s:M):cap f s=normMax (resourceBound (endM f s)) (normMax (saved (original s)) (reply s)):=by
  unfold cap capPR at1;simp only [normMaxExact,oneE];rfl
theorem capBounds (f:RawFamily)(s N:M):cap f s≤ₚN↔resourceBound (endM f s)≤ₚN∧saved (original s)≤ₚN∧reply s≤ₚN:=by rw [capExact,normMaxLe,normMaxLe]

theorem rawWitnessBound (m:SourceMacro)(p i N:M)(h:m.rawFamily.valid p)(old:saved p≤ₚN)(hi:i≤ₚN):m.rawFamily.witnessM p i≤ₚN:=by
  cases m
  · change at2 PR.zero p i≤ₚN;unfold at2;rw [Equations.zero];exact leZ _
  · change at2 PR.zero p i≤ₚN;unfold at2;rw [Equations.zero];exact leZ _
  · change at2 PR.zero p i≤ₚN;unfold at2;rw [Equations.zero];exact leZ _
  · obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
    change AllDist.witness p i≤ₚN
    have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl
    · have e:AllDist.witness p i=Z:=AllDist.witnessRead p i 0 (by decide) hs;rw [e];exact leZ _
    · have e:AllDist.witness p i=Z:=AllDist.witnessRead p i 1 (by decide) hs;rw [e];exact leZ _
    · have e:AllDist.witness p i=i:=AllDist.witnessRead p i 2 (by decide) hs;rw [e];exact hi
    · have e:AllDist.witness p i=saved p:=AllDist.witnessRead p i 3 (by decide) hs;rw [e];exact old
    · have e:AllDist.witness p i=saved p:=AllDist.witnessRead p i 4 (by decide) hs;rw [e];exact old
    · have e:AllDist.witness p i=Z:=AllDist.witnessRead p i 5 (by decide) hs;rw [e];exact leZ _
  · change at2 (.proj 1) p i≤ₚN;unfold at2;rw [Equations.proj];exact hi

/-- Includes the literal zero/one disjunction side flag and the
unchanged saved witness of a proper existential. -/
theorem witnessCap (m:SourceMacro)(s i N:M)(h:Valid m.rawFamily s)(hc:cap m.rawFamily s≤ₚN)(hi:i≤ₚN):
    F (G (G (ruleM m.rawFamily s i)))≤ₚN:=by
  let f:=m.rawFamily
  have b:resourceBound (endM f s)≤ₚN∧saved (original s)≤ₚN∧reply s≤ₚN:=(capBounds _ _ _).mp hc
  have one:O≤ₚN:=leTrans (resourcePositive _) b.1
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · rw [(normalFields p r).2.1] at b
    change F (G (G (ruleM f (normalM p r) i)))≤ₚN
    rw [ruleNormal]
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d,NormalizedIdentity.viewM,sndPair,sndPair,fstPair];exact leZ _
    · rw [ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e,NormalizedIdentity.viewM,sndPair,sndPair,fstPair]
        exact rawWitnessBound m p i N hp b.2.1 hi
      · rw [ite_eq_right e,rawWitness f m.law p i hp]
        exact rawWitnessBound m p i N hp b.2.1 hi
  · change F (G (G (ruleM f (pendingM p r j) i)))≤ₚN
    rw [rulePending,NormalizedIdentity.viewM,sndPair,sndPair,fstPair];exact one

/-- The universal rule's numerical witness is literally the supplied
physical reply, rather than just an equally bounded number. -/
theorem universalWitness (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s)(tag:tagM f s i=lit 3):
    F (G (G (ruleM f s i)))=i:=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · have d:f.tagM p i≠lit 8:=by intro e;rw [normalTag,ite_eq_left e] at tag;exact litNe 2 3 (by decide) tag
    have t:f.tagM p i=lit 3:=by rwa [normalTag,ite_eq_right d] at tag
    have ne:¬ (f.tagM p i=lit 4∧i=Z):=fun e=>litNe 3 4 (by decide) (t.symm.trans e.1)
    rw [ruleNormal,ite_eq_right d,ite_eq_right ne,rawWitness f L p i hp]
    exact L.allWitness p i hp t
  · rw [pendingTag] at tag;exact False.elim (litNe 2 3 (by decide) tag)

/-- A negative universal uses an actual absence for its stored witness
already present in the normalized parent word. -/
theorem existentialMarker (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s)(tag:tagM f s i=lit 4):
    member (RawFamily.absent (F (G (G (ruleM f s i))))) (endM f s):=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · have d:f.tagM p i≠lit 8:=by intro e;rw [normalTag,ite_eq_left e] at tag;exact litNe 2 4 (by decide) tag
    have t:f.tagM p i=lit 4:=by rwa [normalTag,ite_eq_right d] at tag
    have mk:=L.exMarker p i r hp hm t
    rw [ruleNormal,ite_eq_right d,endNormal]
    by_cases e:f.tagM p i=lit 4∧i=Z
    · rw [ite_eq_left e,NormalizedIdentity.viewM,sndPair,sndPair,fstPair]
      exact (memberAppend _ _ _).mpr (.inl mk)
    · rw [ite_eq_right e,rawWitness f L p i hp]
      exact (memberAppend _ _ _).mpr (.inl mk)
  · rw [pendingTag] at tag;exact False.elim (litNe 2 4 (by decide) tag)

theorem nextEndCap (m:SourceMacro)(s i N:M)(h:Valid m.rawFamily s)(hc:cap m.rawFamily s≤ₚN)(hi:i≤ₚN):
    resourceBound (nextEnd m.rawFamily s i)≤ₚN:=by
  let f:=m.rawFamily
  have b:resourceBound (endM f s)≤ₚN:=((capBounds _ _ _).mp hc).1
  have ll:=stepLocal f m.law s i h
  dsimp only at ll
  have safe:=ruleBranchSafe f m.law s i h
  by_cases t:F (ruleM f s i)=lit 3
  · rw [ite_eq_left t] at ll
    have sub:=resourceSubset _ _ ll.2
    rw [resourceCons,ite_eq_right safe,RawFamily.absent,resourceCons,fstPair,ite_eq_left rfl,sndPair] at sub
    exact leTrans sub ((normMaxLe _ _ _).mpr ⟨witnessCap m s i N h hc hi,b⟩)
  · rw [ite_eq_right t] at ll
    exact leTrans (resourceOrdinaryBranch _ _ _ safe ll.2) b

/-- Actual cap of the emitted state, including the proper resource
node's literal index and both identity reply slots. -/
def outputCapPR (f:RawFamily):PR 1:=
  chooseZero first (one (capPR f) second)
    (eqIf first (constant 1) (one ResourceIdentity.capPR second)
      (normMaxPR (one resourceBoundPR (one Preproof.endP second)) (one Preproof.dataP second)))
def outputCap (f:RawFamily)(a:M):M:=at1 (outputCapPR f) a
def nextCapPR (f:RawFamily):PR 2:=one (outputCapPR f) (stepPR f)
theorem nextCapExact (f:RawFamily)(s i:M):at2 (nextCapPR f) s i=outputCap f (advance f s i):=by unfold nextCapPR at2;rw [oneE];rfl
theorem outputCapMacro (f:RawFamily)(p:M):outputCap f (pairN Z p)=cap f p:=by
  unfold outputCap outputCapPR at1;rw [chooseE];change cond (F (pairN Z p)) _ _=_
  rw [fstPair,condZ,oneE];change cap f (G (pairN Z p))=_;rw [sndPair]
theorem outputCapIdentity (f:RawFamily)(p:M):outputCap f (pairN O p)=ResourceIdentity.cap p:=by
  unfold outputCap outputCapPR at1;rw [chooseE];change cond (F (pairN O p)) _ _=_
  rw [fstPair,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',constE]
  change (if F (pairN O p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_left (show (O:M)=lit 1 from rfl),oneE];change ResourceIdentity.cap (G (pairN O p))=_;rw [sndPair]
theorem outputCapResource (f:RawFamily)(p:M):outputCap f (pairN (lit 2) p)=normMax (resourceBound (Preproof.endM p)) (at1 Preproof.dataP p):=by
  unfold outputCap outputCapPR at1;rw [chooseE];change cond (F (pairN (lit 2) p)) _ _=_
  rw [fstPair,condNZ (nonzeroLit 2 (by decide)),eqIfE',constE]
  change (if F (pairN (lit 2) p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_right (litNe 2 1 (by decide))]
  simp only [normMaxExact,oneE]
  change normMax (resourceBound (Preproof.endM (G (pairN (lit 2) p)))) (at1 Preproof.dataP (G (pairN (lit 2) p)))=_
  rw [sndPair];rfl

private theorem finishCap (m:SourceMacro)(p i r N:M)(h:m.rawFamily.valid p)(old:saved p≤ₚN)(hi:i≤ₚN)
    (he:resourceBound (outputEnd m.rawFamily (finishM (m.rawFamily.stepM p i) r))≤ₚN):
    outputCap m.rawFamily (finishM (m.rawFamily.stepM p i) r)≤ₚN:=by
  let f:=m.rawFamily
  change outputCap f (finishM (f.stepM p i) r)≤ₚN
  rcases (m.law.localRule p i h).2.2.2 with ⟨t,_,_,_⟩|⟨t,_,_,_⟩
  · rw [finishM,ite_eq_left t,outputCapMacro]
    rw [finishM,ite_eq_left t,outputEndMacro] at he
    apply (capBounds _ _ _).mpr
    rw [(normalFields _ _).2.1,(normalFields _ _).2.2.2]
    exact ⟨he,m.savedStep p i N h old hi t,leZ _⟩
  · rw [finishM,ite_eq_right (fun e=>Equations.nz _ (t.symm.trans e)),outputCapIdentity]
    rw [finishM,ite_eq_right (fun e=>Equations.nz _ (t.symm.trans e)),outputEndIdentity] at he
    apply (ResourceIdentity.capBounds _ _).mpr
    rw [(NormalizedIdentity.normalFields _).2.1,(NormalizedIdentity.normalFields _).2.2,(attachFields _ _).2.2.2,(m.law.exitZero p i h t).2]
    exact ⟨he,leZ _,leZ _⟩

theorem capStep (m:SourceMacro)(s i N:M)(h:Valid m.rawFamily s)(hc:cap m.rawFamily s≤ₚN)(hi:i≤ₚN):
    outputCap m.rawFamily (advance m.rawFamily s i)≤ₚN:=by
  let f:=m.rawFamily
  have hcap:resourceBound (endM f s)≤ₚN∧saved (original s)≤ₚN∧reply s≤ₚN:=(capBounds _ _ _).mp hc
  have he:=nextEndCap m s i N h hc hi
  rw [nextEndExact] at he
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · change outputCap f (advance f (normalM p r) i)≤ₚN
    rw [advanceNormal] at he ⊢
    rw [(normalFields p r).2.1] at hcap
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d,outputCapMacro]
      rw [ite_eq_left d,outputEndMacro] at he
      apply (capBounds _ _ _).mpr
      rw [(pendingFields p r i).2.1,(pendingFields p r i).2.2.2]
      exact ⟨he,hcap.2.1,hi⟩
    · rw [ite_eq_right d] at he ⊢
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e,outputCapResource,(ResourceIdentity.resourceLeafFields _).2.2.2.2.2.1]
        rw [ite_eq_left e,outputEndResource] at he
        exact (normMaxLe _ _ _).mpr ⟨he,rawWitnessBound m p i N hp hcap.2.1 hi⟩
      · rw [ite_eq_right e] at he ⊢
        exact finishCap m p i _ N hp hcap.2.1 hi he
  · change outputCap f (advance f (pendingM p r j) i)≤ₚN
    rw [advancePending] at he ⊢
    rw [(pendingFields p r j).2.1,(pendingFields p r j).2.2.2] at hcap
    exact finishCap m p j r N hp hcap.2.1 hcap.2.2 he

theorem entryCap (m:SourceMacro)(d f e w:M)(h:VProof d f)(tag:F (G d)=lit m.sourceTag)(hm:member (rawPos (ground (G f) e)) w):
    cap m.rawFamily (m.entryM f e w)=resourceBound w:=by
  rw [capExact,(m.entryValid d f e w h tag hm).2,m.entryExact,(normalFields _ _).2.1,(normalFields _ _).2.2.2,m.rawEntrySaved]
  rw [maxRight _ _ (leR _)]
  exact maxLeft _ _ (leZ _)
theorem nextCapBound (m:SourceMacro)(s i N:M)(h:Valid m.rawFamily s)(hc:cap m.rawFamily s≤ₚN)(hi:i≤ₚN):
    at2 (nextCapPR m.rawFamily) s i≤ₚN:=by rw [nextCapExact];exact capStep m s i N h hc hi
#print axioms capStep
#print axioms entryCap
end PALogic.Spec.PA.Signed.NormalizedMacro

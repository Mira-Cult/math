import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroStepCode
import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroPropositional
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable

def nextKindPR (f:RawFamily):PR 2:=one first (stepPR f)
def nextPayloadPR (f:RawFamily):PR 2:=one second (stepPR f)
def nextKind (f:RawFamily)(s i:M):M:=F (advance f s i)
def nextPayload (f:RawFamily)(s i:M):M:=G (advance f s i)

def outputEndPR (f:RawFamily):PR 1:=
  chooseZero first (one (endPR f) second)
    (eqIf first (constant 1) (one NormalizedIdentity.endPR second) (one Preproof.endP second))
def outputEnd (f:RawFamily)(a:M):M:=at1 (outputEndPR f) a
def nextEndPR (f:RawFamily):PR 2:=one (outputEndPR f) (stepPR f)
def nextEnd (f:RawFamily)(s i:M):M:=at2 (nextEndPR f) s i
theorem nextEndExact (f:RawFamily)(s i:M):nextEnd f s i=outputEnd f (advance f s i):=by unfold nextEnd nextEndPR at2;rw [oneE];rfl

theorem outputEndMacro (f:RawFamily)(p:M):outputEnd f (pairN Z p)=endM f p:=by
  unfold outputEnd outputEndPR at1
  rw [chooseE];change cond (F (pairN Z p)) _ _=_
  rw [fstPair,condZ,oneE];change endM f (G (pairN Z p))=_;rw [sndPair]
theorem outputEndIdentity (f:RawFamily)(p:M):outputEnd f (pairN O p)=NormalizedIdentity.endM p:=by
  unfold outputEnd outputEndPR at1
  rw [chooseE];change cond (F (pairN O p)) _ _=_
  rw [fstPair,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',constE]
  change (if F (pairN O p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_left (show (O:M)=lit 1 from rfl),oneE];change NormalizedIdentity.endM (G (pairN O p))=_;rw [sndPair]
theorem outputEndResource (f:RawFamily)(p:M):outputEnd f (pairN (lit 2) p)=Preproof.endM p:=by
  unfold outputEnd outputEndPR at1
  rw [chooseE];change cond (F (pairN (lit 2) p)) _ _=_
  rw [fstPair,condNZ (show (lit 2:M)≠Z from nonzeroLit 2 (by decide)),eqIfE',constE]
  change (if F (pairN (lit 2) p)=lit 1 then _ else _)=_
  rw [fstPair,ite_eq_right (litNe 2 1 (by decide)),oneE];change Preproof.endM (G (pairN (lit 2) p))=_;rw [sndPair]

/-- The third constructor is already a genuine proper resource proof,
independently of any leaf checker. The first two select the exact
normalized macro or resource-aware identity family. -/
def OutputValid (f:RawFamily)(a:M):Prop:=
  (F a=Z∧Valid f (G a))∨(F a=O∧ResourceIdentity.Valid (G a))∨
    (F a=lit 2∧∀ leaf:PR 1,Preproof.properCore leaf (G a))

theorem finishValid (f:RawFamily)(L:Law f M)(p i r:M)(hp:f.valid p)
    (hm:f.marked p r):OutputValid f (finishM (f.stepM p i) (f.updateRoster p i r)):=by
  have loc:=L.localRule p i hp
  rcases loc.2.2.2 with ⟨tag,hv,_,_⟩|⟨tag,hv,_,_⟩
  · unfold finishM OutputValid;rw [ite_eq_left tag,fstPair,sndPair]
    exact .inl ⟨rfl,normalValid _ _ _ hv (L.nextMarker p i r hp hm tag)⟩
  · unfold finishM OutputValid;rw [ite_eq_right (fun e=>Equations.nz _ (tag.symm.trans e)),fstPair,sndPair]
    refine .inr (.inl ⟨rfl,ResourceIdentity.initialValid _ (attachAdmitted _ _ hv) ?_⟩)
    rw [(attachFields _ _).1,(L.exitZero p i hp tag).1]

theorem finishEnd (f:RawFamily)(L:Law f M)(p i r:M)(hp:f.valid p):
    outputEnd f (finishM (f.stepM p i) r)=appendM r (macroExpandM (f.principalM p) (f.witnessM p i) i (f.endM p)):=by
  have loc:=L.localRule p i hp
  rcases loc.2.2.2 with ⟨tag,_,endEq,_⟩|⟨tag,_,endEq,_⟩
  · unfold finishM;rw [ite_eq_left tag,outputEndMacro,endNormal,endEq]
  · unfold finishM;rw [ite_eq_right (fun e=>Equations.nz _ (tag.symm.trans e)),outputEndIdentity,NormalizedIdentity.endNormal,(attachFields _ _).2.2.1,endEq]

theorem advanceValid (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):OutputValid f (advance f s i):=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · rw [advanceNormal]
    by_cases d:f.tagM p i=lit 8
    · rw [ite_eq_left d];unfold OutputValid;rw [fstPair,sndPair]
      exact .inl ⟨rfl,pendingValid _ _ _ _ hp hm d⟩
    · rw [ite_eq_right d]
      by_cases e:f.tagM p i=lit 4∧i=Z
      · rw [ite_eq_left e];unfold OutputValid;rw [fstPair,sndPair]
        refine .inr (.inr ⟨rfl,fun leaf=>?_⟩)
        change Preproof.properCore leaf (Preproof.resourceNode (f.witnessM p i) ResourceIdentity.resourceRank Z)
        exact Preproof.properResourceIntro _ _ _ _ ResourceIdentity.resourceRankValid ResourceIdentity.resourceRankLarge (.inl rfl)
      · rw [ite_eq_right e];exact finishValid f L p i r hp hm
  · rw [advancePending]
    have eq:f.updateRoster p j r=r:=by unfold updateRoster;rw [t,ite_eq_right (litNe 8 3 (by decide))]
    rw [←eq];exact finishValid f L p j r hp hm
#print axioms advanceValid
#print axioms finishEnd
end PALogic.Spec.PA.Signed.NormalizedMacro

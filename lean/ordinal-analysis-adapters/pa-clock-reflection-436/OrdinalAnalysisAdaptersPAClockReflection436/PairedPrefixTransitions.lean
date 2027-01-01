import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixStepRead
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM viewM)
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix (rawL rawR leftImp rightImp)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem mkFields (t f:M):stage (mkM t f)=t∧frame (mkM t f)=f:=by
  simp only [stage,frame,mkM,fstPair,sndPair,and_self]

omit [Model M] in
theorem validFrame (s d:M)(h:Valid s d):sourceValid (frame s)∧G (MP.proofM (frame s))≤ₚd∧member (pairN (lit 3) Z) (base (frame s)):=
  ⟨h.1,h.2.1,h.2.2.2⟩

theorem validMk (s d t:M)(h:Valid s d)(st:
    (tag (frame s)=lit 7∧t<ₚlit 3)∨(tag (frame s)=lit 9∧(t<ₚlit 4∨t=lit 4∧F (eq9M (frame s))=Z))):
    Valid (mkM t (frame s)) d:=by
  unfold Valid
  rw [(mkFields t _).1,(mkFields t _).2]
  exact ⟨h.1,h.2.1,st,h.2.2.2⟩

def nextEndPR :PR 2:=UnifiedSource.switch nextKindPR [(0,one endPR nextPayloadPR),(1,one PairedProper.endPR nextPayloadPR),(2,one Preproof.endP nextPayloadPR)] .zero
def nextEnd (s i:M):M:=at2 nextEndPR s i

theorem nextEndExact (s i:M):nextEnd s i=if nextKind s i=Z then endM (nextPayload s i)
    else if nextKind s i=O then PairedProper.endM (nextPayload s i)
    else if nextKind s i=lit 2 then Preproof.endM (nextPayload s i) else Z:=by
  unfold nextEnd nextEndPR at2
  simp only [UnifiedSource.switch,eqIfE',constE,Equations.zero,oneE]
  rfl

def endStageValue (f:M)(n:Nat):M:=match n with |0=>base f|1=>w1 f|2=>w2 f|3=>w3 f|_=>w4 f

theorem endAtStage (f:M)(n:Nat)(h:n<5):endM (mkM (lit n) f)=endStageValue f n:=by
  rw [endExact,(mkFields _ _).1,(mkFields _ _).2]
  have cases:n=0∨n=1∨n=2∨n=3∨n=4:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · rw [endAt,show (lit 0:M)=Z from rfl,ite_eq_left rfl];rfl
  · rw [endAt,show (lit 1:M)=O from rfl,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl];rfl
  · rw [endAt,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl];rfl
  · rw [endAt,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl];rfl
  · rw [endAt,ite_eq_right (show (lit 4:M)≠Z from ln 4 0 (by decide)),ite_eq_right (show (lit 4:M)≠O from ln 4 1 (by decide)),ite_eq_right (ln 4 2 (by decide)),ite_eq_right (ln 4 3 (by decide)),ite_eq_left rfl];rfl

theorem stateDecompose (s:M):mkM (stage s) (frame s)=s:=by unfold mkM stage frame;exact decodePair _

theorem endByStage (s:M)(n:Nat)(h:n<5)(t:stage s=lit n):endM s=endStageValue (frame s) n:=by
  have e:=endAtStage (frame s) n h
  rw [←t,stateDecompose] at e
  exact e

theorem prefixPayload (s i:M)(k:nextKind s i=Z):nextPayload s i=mkM (S (stage s)) (frame s):=by
  rw [nextPayloadExact,payloadAt,ite_eq_left k]

theorem pairedPayload (s i:M)(k:nextKind s i=O):nextPayload s i=normalM (if tag (frame s)=lit 7 then pair7M (frame s) else G (eq9M (frame s))):=by
  rw [nextPayloadExact,payloadAt,ite_eq_right (by rw [k];exact Equations.nz _),ite_eq_left k]

theorem resourcePayload (s i:M)(k:nextKind s i=lit 2):nextPayload s i=resourceReach (witness (frame s)) (Identity.finiteOrdinal (lit 2)):=by
  rw [nextPayloadExact,payloadAt,ite_eq_right (by rw [k];exact ln 2 0 (by decide)),ite_eq_right (by rw [k];exact ln 2 1 (by decide)),ite_eq_left k]

#print axioms endByStage
#print axioms nextEndExact
end PALogic.Spec.PA.Signed.PairedPrefix

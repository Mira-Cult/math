import OrdinalAnalysisAdaptersPAClockReflection436.PairedSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentitySteps
import OrdinalAnalysisAdaptersPAClockReflection436.ClosedTermValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
/-- Numerical mate witness fields; actual runtime can carry this code
instead of appealing to an existential witness at each step. -/
def mateNode (a x t u:PR k):PR k:=Aperture.Code.pair a (Aperture.Code.pair x (Aperture.Code.pair t u))
def mateBodyP :PR 1:=first
def mateNameP :PR 1:=one first second
def matePosP :PR 1:=one first (one second second)
def mateNegP :PR 1:=one second (one second second)
def MateData.encode (d:MateData M):M:=pairN d.body (pairN d.name (pairN d.termPos d.termNeg))
def mateDecode (r:M):MateData M:=⟨at1 mateBodyP r,at1 mateNameP r,at1 matePosP r,at1 mateNegP r⟩

private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl

theorem mateDecodeEncode (d:MateData M):mateDecode d.encode=d:=by
  unfold mateDecode MateData.encode mateBodyP mateNameP matePosP mateNegP
  simp only [atOne,fE,gE,fstPair,sndPair]

theorem mateEncodeDecode (r:M):(mateDecode r).encode=r:=by
  unfold mateDecode MateData.encode mateBodyP mateNameP matePosP mateNegP
  simp only [atOne,fE,gE];rw [decodePair,decodePair,decodePair]

theorem mateNodeRead (a x t u:PR k)(v:Fin k→M):eval (mateNode a x t u) v=(MateData.mk (eval a v) (eval x v) (eval t v) (eval u v)).encode:=by unfold mateNode MateData.encode;rw [pairE,pairE,pairE]

/-- The proof-side mate predicate is exactly a quantifier-free
numerical condition involving original validity, the actual bounded
closed guards, and equality of evaluated terms at the zero environment. -/
def MateData.ValidQF (d:MateData M):Prop:=at1 formHeightPR d.body≠Z∧at1 termHeightPR d.termPos≠Z∧at1 termHeightPR d.termNeg≠Z∧
  at1 termClosedPR d.termPos=O∧at1 termClosedPR d.termNeg=O∧at2 termEvalPR d.termPos Z=at2 termEvalPR d.termNeg Z

theorem mateValidExact (d:MateData M):d.ValidQF↔d.Valid:=by
  constructor
  · intro h
    have cp:∀i,at2 varPR d.termPos i=Z:=(termClosedExact _ h.2.1).mp h.2.2.2.1
    have cn:∀i,at2 varPR d.termNeg i=Z:=(termClosedExact _ h.2.2.1).mp h.2.2.2.2.1
    refine ⟨h.1,h.2.1,h.2.2.1,cp,cn,fun e=>?_⟩
    rw [termEvalClosed _ e Z h.2.1 cp,termEvalClosed _ e Z h.2.2.1 cn,h.2.2.2.2.2]
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,(termClosedExact _ h.2.1).mpr h.2.2.2.1,(termClosedExact _ h.2.2.1).mpr h.2.2.2.2.1,h.2.2.2.2.2 Z⟩

def MateData.RealizesQF (d:MateData M)(p:M):Prop:=d.ValidQF∧plusM p=d.pos∧minusM p=d.neg∧sequentValid p


/-- Actual deterministic witness update matches the selected signed
source branch. No external witness search or choice enters this code. -/
def mateUpdatePR :PR 3:=
  let r:=PR.proj (0:Fin 3);let p:=PR.proj 1;let i:=PR.proj 2
  let body:=one mateBodyP r
  let tag:=one first body
  let payload:=one second body
  let a:=one first payload;let b:=one second payload
  let x:=one mateNameP r;let t:=one matePosP r;let u:=one mateNegP r
  let n:=one replyP p
  let num:=one numeralRaw n
  chooseZero (one phaseP p) r
    (eqIf tag (constant 3) (chooseZero i (mateNode a x u t) (mateNode b x t u))
      (eqIf tag (constant 4) (mateNode payload x u t)
        (eqIf tag (constant 5)
          (eqIf x a (mateNode b a num num) (mateNode (two formSubPR b (Aperture.Code.pair a num)) x t u)) r)))

def mateUpdate (d:MateData M)(p i:M):MateData M:=mateDecode (at3 mateUpdatePR d.encode p i)

theorem mateUpdateRead (d:MateData M)(p i:M):
    mateUpdate d p i=if phM p=Z then d else
      if F d.body=lit 3 then if i=Z then (d.withBody (F (G d.body))).swap else d.withBody (G (G d.body))
      else if F d.body=lit 4 then (d.withBody (G d.body)).swap
      else if F d.body=lit 5 then d.quantChild (F (G d.body)) (G (G d.body)) (replyM p) else d:=by
  unfold mateUpdate mateUpdatePR at3
  let v:=push d.encode (push p (push i Fin.elim0))
  change mateDecode (eval _ v)=_
  have vr:eval (PR.proj 0) v=d.encode:=by rw [Equations.proj];rfl
  have vp:eval (PR.proj 1) v=p:=by rw [Equations.proj];rfl
  have vi:eval (PR.proj 2) v=i:=by rw [Equations.proj];rfl
  have hb:eval (one mateBodyP (.proj 0)) v=d.body:=by rw [oneE,vr];exact congrArg MateData.body (mateDecodeEncode d)
  have hx:eval (one mateNameP (.proj 0)) v=d.name:=by rw [oneE,vr];exact congrArg MateData.name (mateDecodeEncode d)
  have ht:eval (one matePosP (.proj 0)) v=d.termPos:=by rw [oneE,vr];exact congrArg MateData.termPos (mateDecodeEncode d)
  have hu:eval (one mateNegP (.proj 0)) v=d.termNeg:=by rw [oneE,vr];exact congrArg MateData.termNeg (mateDecodeEncode d)
  have ph:eval (one phaseP (.proj 1)) v=phM p:=by rw [oneE,vp];rfl
  rw [chooseE,ph]
  by_cases h:phM p=Z
  · rw [h,condZ,vr,ite_eq_left rfl,mateDecodeEncode]
  · rw [condNZ h,ite_eq_right h]
    simp only [eqIfE',oneE,fE,gE,constE,vr,vp,vi,hb,hx,ht,hu,mateNodeRead,chooseE,twoE,pairE]
    by_cases H:F d.body=lit 3
    · rw [ite_eq_left H,ite_eq_left H]
      by_cases hi:i=Z
      · rw [hi,condZ,ite_eq_left rfl,mateDecodeEncode];rfl
      · rw [condNZ hi,ite_eq_right hi,mateDecodeEncode];rfl
    · rw [ite_eq_right H,ite_eq_right H]
      by_cases H4:F d.body=lit 4
      · rw [ite_eq_left H4,ite_eq_left H4,mateDecodeEncode];rfl
      · rw [ite_eq_right H4,ite_eq_right H4]
        by_cases H5:F d.body=lit 5
        · rw [ite_eq_left H5,ite_eq_left H5];unfold MateData.quantChild
          by_cases he:d.name=F (G d.body)
          · rw [ite_eq_left he,ite_eq_left he,mateDecodeEncode];rfl
          · rw [ite_eq_right he,ite_eq_right he,mateDecodeEncode];rfl
        · rw [ite_eq_right H5,ite_eq_right H5,mateDecodeEncode]
#print axioms mateValidExact
#print axioms mateUpdateRead
end PALogic.Spec.PA.Signed.PairedIdentity

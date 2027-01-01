import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalsePlan
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open PALogic.PRRepresentation.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem valVar (x:Nat)(e:M):val (.var x) e=at2 wordGetDPR (lit x) e:=by rw [termValue];rfl
theorem valZero (e:M):val .zero e=Z:=by rw [termValue];rfl
theorem valSucc (t:Term)(e:M):val (.succ t) e=S (val t e):=by rw [termValue,termValue];rfl
theorem valAdd (a b:Term)(e:M):val (.add a b) e=val a e⊕ₚval b e:=by rw [termValue,termValue,termValue];rfl
theorem valMul (a b:Term)(e:M):val (.mul a b) e=timesM (val a e) (val b e):=by rw [termValue,termValue,termValue];rfl
theorem valNum (n:Nat)(e:M):val (.num n) e=lit n:=by induction n with
  |zero=>exact valZero _
  |succ n ih=>change val (.succ (.num n)) e=S (lit n);rw [valSucc,ih]
theorem valPutSame (x:Nat)(i e:M):val (.var x) (put x i e)=i:=by
  rw [valVar,put,setDynExactPRA,ite_eq_left rfl]
theorem valPutFresh (x:Nat)(t:Term)(i e:M)(h:x∉t.vars):val t (put x i e)=val t e:=by
  induction t with
  |var y=>
    rw [valVar,valVar,put,setDynExactPRA]
    have ne:(lit y:M)≠lit x:=by intro eq;apply h;simp [Term.vars,litInjective _ _ eq]
    rw [ite_eq_right ne]
  |zero=>rw [valZero,valZero]
  |succ a ih=>rw [valSucc,valSucc,ih (by simpa [Term.vars] using h)]
  |add a b ih jh=>
    simp only [Term.vars,List.mem_append,not_or] at h
    rw [valAdd,valAdd,ih h.1,jh h.2]
  |mul a b ih jh=>
    simp only [Term.vars,List.mem_append,not_or] at h
    rw [valMul,valMul,ih h.1,jh h.2]

def modulusTerm (c i:Term):Term:=.add (.num 1) (.mul (.add i (.num 1)) c)
theorem modulusFresh (x:Nat)(c i:Term)(hc:x∉c.vars)(hi:x∉i.vars):x∉(modulusTerm c i).vars:=by
  simp [modulusTerm,Term.vars,Term.num,hc,hi]
theorem modulusValue (c i:Term)(e:M):val (modulusTerm c i) e=betaModM (val c e) (val i e):=by
  unfold modulusTerm betaModM
  rw [valAdd,valMul,valAdd,valNum]
  change S Z⊕ₚtimesM (val i e⊕ₚS Z) (val c e)=_
  rw [addS,addZ,addComm (S Z),addS,addZ]
def betaReadPR {k:Nat}(b c i:PR k):PR k:=two remainder b (inc (two L2Logic.CodedOmega.Literal.timesPR (inc i) c))
theorem betaReadExact {k:Nat}(b c i:PR k)(v:Fin k→M):
    eval (betaReadPR b c i) v=betaReadM (eval b v) (eval c v) (eval i v):=by
  unfold betaReadPR betaReadM betaModM timesM remM
  rw [twoE,incE,twoE,incE]
def betaWrongPR (b c idx out:Term):PR 1:=eqIf (betaReadPR (termPR b) (termPR c) (termPR idx)) (termPR out) .zero (constant 1)
theorem betaWrongExact (b c idx out:Term)(e:M):at1 (betaWrongPR b c idx out) e=O↔betaReadM (val b e) (val c e) (val idx e)≠val out e:=by
  unfold betaWrongPR at1
  rw [eqIfE',betaReadExact,Equations.zero,constE]
  change (if betaReadM (val b e) (val c e) (val idx e)=val out e then Z else (O:M))=O↔_
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
def betaExistGuard (b c idx out:Term):PR 1:=bitAnd (betaWrongPR b c idx out) (lowerPR out (modulusTerm c idx))
def betaPlan (b c idx out:Term):Plan true (betaForm b c idx out):=
  andPlan (.ltPos out (modulusTerm c idx))
    (bExPlan (x:=11) (.succ b) (betaExistGuard b c idx out)
      (.eqPos b (.add (.mul (.var 11) (modulusTerm c idx)) out)))
theorem betaPlanCorrect (b c idx out:Term)
    (hb:11∉b.vars)(hc:11∉c.vars)(hi:11∉idx.vars)(ho:11∉out.vars):(betaPlan b c idx out).Correct:=by
  unfold betaPlan
  apply andCorrect
  · exact trivial
  · apply bExCorrect
    · exact trivial
    · intro M _ _ e q h
      unfold betaExistGuard at h
      have h:=(andExact _ _ _).mp h
      have ne:=(betaWrongExact _ _ _ _ _).mp h.1
      have bound:=(lowerExact _ _ _).mp h.2
      apply Or.inr
      apply (eqPosBad _ _ _).mpr
      rw [valAdd,valMul,valPutFresh 11 b q e hb,valPutSame,valPutFresh 11 (modulusTerm c idx) q e (modulusFresh _ _ _ hc hi),valPutFresh 11 out q e ho,modulusValue]
      intro eq
      rw [modulusValue] at bound
      apply ne
      exact remainderUnique _ _ _ _ (Equations.nz _) bound eq.symm
theorem betaPlanBad (b c idx out:Term)(e:M)
    (h:betaReadM (val b e) (val c e) (val idx e)≠val out e):Bad (betaPlan b c idx out) e:=by
  apply (andBad _ _ _).mpr
  by_cases low:val out e<ₚval (modulusTerm c idx) e
  · apply Or.inr
    change at1 (betaExistGuard b c idx out) e=O
    exact (andExact _ _ _).mpr ⟨(betaWrongExact _ _ _ _ _).mpr h,(lowerExact _ _ _).mpr low⟩
  · exact Or.inl ((ltPosBad _ _ _).mpr low)
#print axioms betaPlanCorrect
#print axioms betaPlanBad
end PALogic.Spec.PA.Signed.FalsePlan

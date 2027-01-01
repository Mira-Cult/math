import OrdinalAnalysisAdaptersPAClockReflection436.SourceInductionInversion
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Induction
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR logicalSizePR formSubPR

/-- The actual induction formula's negative step universal. The
standard source row's successor instance uses the same PA raw
substitution as the original checker. -/
def instPR {k:Nat}(x a n:PR k):PR k:=two formSubPR a (pair x (one numeralRaw n))
def impRaw {k:Nat}(a b:PR k):PR k:=pair (constant 3) (pair a b)
def stepAllPR {k:Nat}(x a:PR k):PR k:=
  pair (constant 5) (pair x (impRaw a (two formSubPR a (pair x (pair (constant 2) (pair .zero x))))))
theorem instExact {k:Nat}(x a n:PR k)(v:Fin k→M):eval (instPR x a n) v=instRaw (eval x v) (eval a v) (eval n v) := by
  unfold instPR instRaw;rw [twoE,pairE,oneE]
theorem stepAllExact {k:Nat}(x a:PR k)(v:Fin k→M):eval (stepAllPR x a) v=
    allN (eval x v) (impN (eval a v) (substN (eval a v) (eval x v) (succN (varN (eval x v))))) := by
  unfold stepAllPR impRaw
  simp only [pairE,constE,twoE,Equations.zero]
  rfl
def stepAllM (x a:M):M:=at2 (stepAllPR (.proj 0) (.proj 1)) x a
theorem stepAllMExact (x a:M):stepAllM x a=allN x (impN a (substN a x (succN (varN x)))) := by
  unfold stepAllM at2;rw [stepAllExact,Equations.proj,Equations.proj];rfl
/-- Codes: 0=induction chain; 1=existential witness step;
2=the negative implication conjunction; 3=actual identity proof.
The entire current side-sequent word is retained. -/
def modeP :PR 1:=first
def payloadP :PR 1:=second
def xP :PR 1:=one first payloadP
def aP :PR 1:=one first (one second payloadP)
def nP :PR 1:=one first (one second (one second payloadP))
def wP :PR 1:=one second (one second (one second payloadP))
def node {k:Nat}(t x a n w:PR k):PR k:=pair t (pair x (pair a (pair n w)))
def nodeM (t x a n w:M):M:=pairN t (pairN x (pairN a (pairN n w)))
def modeM (p:M):M:=at1 modeP p
def xM (p:M):M:=at1 xP p
def aM (p:M):M:=at1 aP p
def nM (p:M):M:=at1 nP p
def wM (p:M):M:=at1 wP p
def innerM (p:M):M:=at1 payloadP p
private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl
private theorem atFirst (a b:M):at1 first (pairN a b)=a:=fstPair _ _
private theorem atSecond (a b:M):at1 second (pairN a b)=b:=sndPair _ _
theorem nodeFields (t x a n w:M):
    let p:=nodeM t x a n w
    modeM p=t∧xM p=x∧aM p=a∧nM p=n∧wM p=w := by
  simp only [modeM,xM,aM,nM,wM,modeP,xP,aP,nP,wP,payloadP,nodeM,atOne,atFirst,atSecond,true_and,and_true]
theorem nodeExact {k:Nat}(t x a n w:PR k)(v:Fin k→M):eval (node t x a n w) v=nodeM (eval t v) (eval x v) (eval a v) (eval n v) (eval w v) := by
  simp [node,nodeM,pairE]

def endPR :PR 1:=
  chooseZero modeP (Identity.prepend (positivePR (instPR xP aP nP)) wP)
    (eqIf modeP (constant 3) (one Identity.seqP payloadP) wP)
def endM (p:M):M:=at1 endPR p
theorem endExact (p:M):endM p=if modeM p=Z then consN (rawPos (instRaw (xM p) (aM p) (nM p))) (wM p)
    else if modeM p=lit 3 then Identity.seqM (innerM p) else wM p := by
  unfold endM endPR at1
  rw [chooseE]
  change cond (modeM p) _ _=_
  by_cases h:modeM p=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
    simp only [Identity.prepend,positivePR,incE,pairE,Equations.zero,instExact]
    rfl
  · rw [condNZ h,ite_eq_right h,eqIfE',constE]
    change (if modeM p=lit 3 then _ else _)=_
    by_cases e:modeM p=lit 3
    · rw [ite_eq_left e,ite_eq_left e,oneE];rfl
    · rw [ite_eq_right e,ite_eq_right e];rfl
def nextPR :PR 2:=
  let p:=PR.proj (0:Fin 2)
  let i:=PR.proj (1:Fin 2)
  let t:=one modeP p
  let x:=one xP p
  let a:=one aP p
  let n:=one nP p
  let w:=one endPR p
  let b:=instPR x a n
  let c:=instPR x a (one pred n)
  let wrap:=fun (r:PR 2)=>pair (constant 3) r
  chooseZero t
    (chooseZero n
      (wrap (Identity.node .zero b w .zero))
      (chooseZero i (node .zero x a (one pred n) w)
        (node (constant 1) x a (one pred n) (Identity.prepend (negativePR c) w))))
    (eqIf t (constant 1)
      (node (constant 2) x a n (Identity.prepend (negativePR (impRaw b (instPR x a (inc n)))) w))
      (eqIf t (constant 2)
        (chooseZero i
          (wrap (Identity.node .zero b (Identity.prepend (positivePR b) w) .zero))
          (wrap (Identity.node .zero (instPR x a (inc n)) (Identity.prepend (negativePR (instPR x a (inc n))) w) .zero)))
        (wrap (two Identity.nextPR (one payloadP p) i))))
def nextM (p i:M):M:=at2 nextPR p i

theorem nextExact (p i:M):
    nextM p i=
      if modeM p=Z then
        if nM p=Z then pairN (lit 3) (Identity.nodeM Z (instRaw (xM p) (aM p) (nM p)) (endM p) Z)
        else if i=Z then nodeM Z (xM p) (aM p) (P (nM p)) (endM p)
        else nodeM (lit 1) (xM p) (aM p) (P (nM p)) (consN (rawNeg (instRaw (xM p) (aM p) (P (nM p)))) (endM p))
      else if modeM p=lit 1 then
        nodeM (lit 2) (xM p) (aM p) (nM p)
          (consN (rawNeg (impN (instRaw (xM p) (aM p) (nM p)) (instRaw (xM p) (aM p) (S (nM p))))) (endM p))
      else if modeM p=lit 2 then
        if i=Z then pairN (lit 3) (Identity.nodeM Z (instRaw (xM p) (aM p) (nM p))
          (consN (rawPos (instRaw (xM p) (aM p) (nM p))) (endM p)) Z)
        else pairN (lit 3) (Identity.nodeM Z (instRaw (xM p) (aM p) (S (nM p)))
          (consN (rawNeg (instRaw (xM p) (aM p) (S (nM p)))) (endM p)) Z)
      else pairN (lit 3) (Identity.nextM (innerM p) i) := by
  unfold nextM nextPR at2
  simp only [chooseE,eqIfE',nodeExact,Identity.nodeExact,Identity.prepend,incE,pairE,oneE,twoE,
    Equations.proj,Equations.zero,constE,predE,instExact,positivePR,negativePR,impRaw]
  change cond (modeM p) _ _=_
  have condIf (a b c:M):cond a b c=if a=Z then b else c:=by
    by_cases h:a=Z
    · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl)]
    · rw [condNZ h,ite_eq_right h]
  simp only [condIf]
  rfl
#print axioms nextExact
end PALogic.Spec.PA.Signed.Induction

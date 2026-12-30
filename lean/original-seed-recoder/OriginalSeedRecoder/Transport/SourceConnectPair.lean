import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceConnectNeg

/-! The two-arm projections in conjunction-left and injections in
    disjunction-right differ only in whether the two domains are
    negative. Both allocate exactly two consecutive ports. -/

namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t c xs ys n : M}


open Checker (infer L R bin)
open Pairing (viewImp viewConj)

def pairScope (g x y : M) := PA.plus (PA.plus g x) (wk y)
def twin (v d e D g n a b x y : M) :=
  requestN v d (wkScope (wkScope e)) (consN O (consN O D)) (pairScope g x y) n a b
def twinAt (x y w : M) := lamAt x (lamAt (wk y) w)
declare_model_quote qpairScope for pairScope [a, b, c] at z
declare_model_quote qtwinAt for twinAt [a, b, c] at z

@[omega_quote] theorem qTwin (v d e D g n a b x y : PR 1) (z : M) :
    at1 (twin v d e D g n a b x y) z =
      twin (at1 v z) (at1 d z) (at1 e z) (at1 D z) (at1 g z)
        (at1 n z) (at1 a z) (at1 b z) (at1 x z) (at1 y z) := by
  simp only [twin,omega_quote]

theorem roomX (e : M) (m : depth x ⊕ₚ lit 16 ≤ₚ d) :
    S (S (height (interp e x))) ≤ₚ d := by
  have r := portRoom m
  simp only [lit,addS,addZ] at r;rw [hInterp];exact r
theorem roomNeg (e : M) (m : depth x ⊕ₚ lit 16 ≤ₚ d) :
    S (S (height (neg (interp e x)))) ≤ₚ d := by
  rw [hNeg (vInterp ..),hInterp]
  have r := leTrans (leAddLeft _ (Exec.ltLit (show 2 < 16 by decide))) m
  simp only [lit,addS,addZ] at r;exact r

theorem twinT (ih : Job c p (twin v d e D g n a b x y) w)
    (ctx : Checker.ContextOK c) (k : F c = S (S v)) (bound : costN p ⊕ₚ lit 16 ≤ₚ d)
    (ok : Clean g) (tok : Var g Z token) (num : Nums c e D g n)
    (ant : Ports Z (wkScope (wkScope e)) (pairScope g x y) (L (infer c p)) a)
    (suc : Ports O (wkScope (wkScope e)) (pairScope g x y) (R (infer c p)) b)
    (u : Good x) (m : Good y)
    (hx : S (S (height x)) ≤ₚ d) (hy : S (S (height y)) ≤ₚ d) :
    Proves nativeB v d D g (twinAt x y w)
      (bindN (bindN (emitN v n a b (S (S (width g))) p))) (arr x (neg y)) := by
  rw [twin,jobEq] at ih
  have act := ih ⟨ctx,k,bound,(ok.next u.weaker).next m.weaker.weaker,normalScope ..,
    (tok.nextToken _).nextToken _, (num.step _).step _, ant,suc⟩
  rw [Done,pairScope,widthPlus,widthPlus] at act
  have h : height (arr x (neg y)) ≤ₚ d := by
    rw [hArr u.validity m.neg.validity,hNeg m.validity]
    exact supLt.mpr ⟨leTrans (leStep _) hx,hy⟩
  refine Proves.lam (a:=x) (b:=neg y) ?_ ok.1 u.validity m.neg.validity h
  rw [wkNeg]
  refine abstractNeg act (plusNeat ..) m.weaker.validity ?_
  rw [hNeg m.weaker.validity,hWk m.validity];exact leTrans (leStep _) hy

#print axioms twinT
end Aperture.PRA.Finite.Expr.Plain

import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceSlices
import OriginalSeedRecoder.Transport.SourcePASucc
import OriginalSeedRecoder.Transport.SourceGood

/-! Exact inherited requests for binding an assumption or a continuation.
    Each child occupies the current absolute port; all older ports are retained. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t c xs ys n : M}


theorem Var.nextToken (v : Var g x token) (a : M) : Var (consN a (weak g)) x token := by
  have t := v.next a
  rw [PA.wkToken] at t;exact t

theorem widthPlus (g a : M) : width (plus g a) = S (width g) := by
  rw [PA.plus,widthCons,weakLength]

def addL (v d e D g n a b x : M) :=
  requestN v d (wkScope e) (consN O D) (plus g (interp e x)) n (consN (width g) a) b

def childL (e x w : M) := lamAt (interp e x) w

declare_model_quote qaddL for addL [a, b, c, d, e, f, g, h, i] at z
declare_model_quote qchildL for childL [a, b, c] at z

theorem runL (ih : Job c p (addL v d e D g n a b x) w)
    (ctx : Checker.ContextOK c) (k : F c = S (S v)) (bound : costN p ⊕ₚ lit 16 ≤ₚ d)
    (ok : Clean g) (en : View.Normal e) (tok : Var g Z token) (num : Nums c e D g n)
    (ant : Ports Z e g xs a) (suc : Ports O e g ys b)
    (lx : Checker.L (Checker.infer c p) = consN x xs)
    (ry : Checker.R (Checker.infer c p) = ys)
    (h : depth x ⊕ₚ lit 2 ≤ₚ d) :
    Proves nativeB v d D g (childL e x w)
      (bindN (emitN v n (consN (width g) a) b (S (width g)) p)) (neg (interp e x)) := by
  rw [addL,jobEq] at ih
  have a0 := (interpGood en x)
  have act := ih ⟨ctx,k,bound,ok.next a0.weaker,normalScope ..,
    tok.nextToken _,num.step _, by rw [lx];exact ant.bindL x,
    by rw [ry];exact suc.step _⟩
  rw [Done,widthPlus] at act
  apply abstractNeg act ok.1 a0.validity
  simp only [lit,addS,addZ] at h
  rw [hNeg (vInterp ..),hInterp]
  exact leTrans (leStep _) h

def addR (v d e D g n a b x : M) :=
  requestN v d (wkScope e) (consN O D) (plus g (neg (interp e x))) n a (consN (width g) b)

def childR (e x w : M) := lamAt (neg (interp e x)) w

declare_model_quote qaddR for addR [a, b, c, d, e, f, g, h, i] at z
declare_model_quote qchildR for childR [a, b, c] at z

theorem runR (ih : Job c p (addR v d e D g n a b x) w)
    (ctx : Checker.ContextOK c) (k : F c = S (S v)) (bound : costN p ⊕ₚ lit 16 ≤ₚ d)
    (ok : Clean g) (en : View.Normal e) (tok : Var g Z token) (num : Nums c e D g n)
    (ant : Ports Z e g xs a) (suc : Ports O e g ys b)
    (lx : Checker.L (Checker.infer c p) = xs)
    (ry : Checker.R (Checker.infer c p) = consN x ys)
    (h : depth x ⊕ₚ lit 2 ≤ₚ d) :
    Proves nativeB v d D g (childR e x w)
      (bindN (emitN v n a (consN (width g) b) (S (width g)) p)) (double (interp e x)) := by
  rw [addR,jobEq] at ih
  have a0 := (interpGood en x).neg
  have act := ih ⟨ctx,k,bound,ok.next a0.weaker,normalScope ..,
    tok.nextToken _,num.step _, by rw [lx];exact ant.step _,
    by rw [ry];exact suc.bindR x⟩
  rw [Done,widthPlus] at act
  apply abstractNeg act ok.1 a0.validity
  simp only [lit,addS,addZ] at h
  change height (double (interp e x)) ≤ₚ d
  rw [hDouble (vInterp ..),hInterp]
  exact h

#print axioms runL
#print axioms runR
end Aperture.PRA.Finite.Expr.Plain

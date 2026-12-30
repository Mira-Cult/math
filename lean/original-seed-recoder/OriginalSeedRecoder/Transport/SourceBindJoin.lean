import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceAcross
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)



open Quantifier
open View (enter hNeg hQuant hWk wkNeg wkQuant)
variable {s i j k t e f g a v d n z m x y b r l D : M}
open View (qH vNeg hArr wkArr)
open Checker (wfM pushM)
variable {c X Y w u p q : M}

namespace BinderBox
open Binder (inputT outputT outputPack)

def allJoin (t X u w : M) := appAt (lamAt X (takeBind t w)) u
def exJoin (t g Y x y u w : M) :=
  lamAt Y (appAt u (takeBind t (lamAt x (appAt
    (outputPack t (width g) (View.neg y) (PA.plus g Y) x) w))))

theorem allParent (ok : Clean g) (hx : Good X) (hy : Good Y)
    (shape : wk Y = quant t y) (ht : Good y)
    (k : S (height X) ≤ₚ d) (m : S (height Y) ≤ₚ d)
    (input : Proves nativeB v d D g u p X)
    (child : Proves nativeB v d (ghostB t (consN O D)) (ctxB t (PA.plus g X)) w q y) :
    Proves nativeB v d D g (allJoin t X u w) (feedN (bindN (bindN q)) p) Y := by
  have top : View.qH t (height y) ≤ₚ d := by
    rw [←hQuant,←shape,hWk hy.validity]
    exact leTrans (leStep _) m
  have r := takeT (ok.next hx.weaker) ht.validity top child
  rw [←shape] at r
  have z : height (View.arr X Y) ≤ₚ d := by
    rw [hArr hx.validity hy.validity]
    rcases Exec.leOrLt (height X) (height Y) with e|e
    · exact leTrans (leSucc (supLe.mpr ⟨e,leR _⟩)) m
    · exact leTrans (leSucc (supLe.mpr ⟨leR _,leTrans (leStep _) e⟩)) k
  exact (r.lam ok.1 hx.validity hy.validity z).app input hx.1 hy.1

theorem exParent (ok : Clean g) (hx : Good X) (hy : Good Y) (sx : wk X = quant t (View.neg x))
    (sy : wk Y = quant t (View.neg y)) (ux : Good x) (uy : Good y)
    (k : height X ≤ₚ d) (m : S (height Y) ≤ₚ d)
    (input : Proves nativeB v d (consN O D) (PA.plus g Y) u p (View.neg (wk X)))
    (child : Proves nativeB v d (consN O (ghostB t (consN O D)))
      (PA.plus (ctxB t (PA.plus g Y)) x) w q (wk y)) :
    Proves nativeB v d D g (exJoin t g Y x y u w)
      (bindN (feedN p (bindN (bindN (feedN (outUN t) q))))) (View.neg Y) := by
  have fresh : Var (PA.plus g Y) (width g) (quant t (View.neg y)) := by
    rw [←sy];have h := Var.here (weak g) (wk Y);rw [weakLength] at h;exact h
  have hy' : height (View.neg y) ≤ₚ d := by
    refine leTrans (qLe t _) ?_
    rw [←hQuant,←sy,hWk hy.validity];exact leTrans (leStep _) m
  have hx' : View.qH t (height (View.neg x)) ≤ₚ d := by rw [←hQuant,←sx,hWk hx.validity];exact k
  have out := outputT (v:=v) (D:=consN O D) uy.neg hy' fresh (widthPlus ..) x
  rw [wkNeg] at out
  have a := out.app child uy.weaker.1 botGood.1
  have o : Clean (PA.plus g Y) := ok.next hy.weaker
  have b := PA.abstractNeg a (o.enterB t).1 ux.validity (leTrans (qLe ..) hx')
  have h := takeT o ux.neg.validity hx' b
  rw [←sx] at h
  have final := input.app h hx.weaker.1 botGood.1
  exact PA.abstractNeg final ok.1 hy.validity (by rw [hNeg hy.validity];exact m)

declare_model_quote qZAllJoin for allJoin [a, b, c, d]

declare_model_quote qZExJoin for exJoin [a, b, c, d, e, f, g]

#print axioms allParent
#print axioms exParent
end BinderBox
end Relay
end Aperture.PRA.Finite.Expr.Plain

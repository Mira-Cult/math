import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceConnectPair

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

/-! The continuation for conjunction-right is saved at index two and
    receives the two values obtained from the subproofs. -/
namespace Join
open Stable (third thirdT)
def selectFn (x y : M) := arr x (neg y)
def core (x y : M) := appAt (appAt (third (wk (wk (wk (selectFn x y)))))
  (prev (wk (wk (wk x))))) (last (wk (wk (wk y))))
def term : M := feedN (feedN (varN (lit 2)) (varN O)) (varN Z)
def make (x y l r : M) := lamAt (selectFn x y)
  (appAt l (lamAt (wk x) (appAt r (lamAt (wk (wk y)) (core x y)))))
declare_model_quote qselectFn for selectFn [a, b] at z
declare_model_quote qcore for core [a, b] at z
declare_model_quote qterm for term [] at z
declare_model_quote qmake for make [a, b, c, d] at z

theorem coreT (g x y : M) :
    Proves nativeB v d D (PA.plus (PA.plus (PA.plus g (selectFn x y)) (wk x)) (wk (wk y)))
      (core x y) term bot := by
  have a : Proves nativeB v d D
      (PA.plus (PA.plus (PA.plus g (selectFn x y)) (wk x)) (wk (wk y)))
      (third (wk (wk (wk (selectFn x y))))) (varN (lit 2))
      (arr (wk (wk (wk x))) (neg (wk (wk (wk y))))) := by
    rw [←wkNeg (wk (wk y)),←wkArr,←wkNeg (wk y),←wkArr,←wkNeg,←wkArr]
    exact thirdT ..
  exact (a.app (previous ..) (machine.normalShift ..) (nNeg (machine.normalShift ..))).app
    (newest ..) (machine.normalShift ..) normalBot

theorem budget (hx : Stable.Room x d) (hy : Stable.Room y d) (u : valid x) (m : valid y) :
    height (conj x y) ≤ₚ d := by
  rw [hConj u m]
  rcases Exec.leOrLt (height x) (S (height y)) with a|a
  · rw [supRight a];exact hy
  · rw [supLeft (leTrans (leStep _) a)];exact hx.sec

theorem makeT (ok : Clean g) (u : Good x) (m : Good y) (hx : Stable.Room x d)
    (hy : Stable.Room y d)
    (left : Proves nativeB v d (consN O D) (PA.plus g (selectFn x y)) a p (double (wk x)))
    (right : Proves nativeB v d (consN O (consN O D))
      (PA.plus (PA.plus g (selectFn x y)) (wk x)) b q (double (wk (wk y)))) :
    Proves nativeB v d D g (make x y a b)
      (bindN (feedN p (bindN (feedN q (bindN term))))) (conj x y) := by
  refine abstractNeg ?_ ok.1 (u.arr m.neg).validity (budget hx hy u.validity m.validity)
  have a1 : height (neg (wk x)) ≤ₚ d := by
    rw [hNeg u.weaker.validity,hWk u.validity];exact hx.first
  have a2 : height (neg (wk (wk y))) ≤ₚ d := by
    rw [hNeg m.weaker.weaker.validity,hWk m.weaker.validity,hWk m.validity];exact hy.first
  have rr := abstractNeg (g:=PA.plus (PA.plus g (selectFn x y)) (wk x))
    (D:=consN O (consN O D)) (v:=v) (coreT _ x y) (plusNeat ..) m.weaker.weaker.validity a2
  have r := right.app rr m.weaker.weaker.neg.1 botGood.1
  exact left.app (abstractNeg r (plusNeat ..) u.weaker.validity a1) u.weaker.neg.1 botGood.1

theorem depthRoom (e : M) (m : depth x ⊕ₚ lit 16 ≤ₚ d) : Stable.Room (interp e x) d := by
  apply Stable.Room.fromAdd
  rw [hInterp]
  exact leTrans (leAddLeft _ (Exec.ltLit (show 5 < 16 by decide))) m

#print axioms makeT
end Join
end Aperture.PRA.Finite.Expr.Plain

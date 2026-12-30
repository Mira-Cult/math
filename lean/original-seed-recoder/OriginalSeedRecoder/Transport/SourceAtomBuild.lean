import OriginalSeedRecoder.Transport.SourceAtomBranch
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth vArr vNeg
  hArr hNeg hDouble hConj hDisj hWk wkArr wkNeg wkDouble nArr nNeg)
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot)
open Stable (third thirdT)
variable {z p q L R X Y : M}

/-! Conjunction consumes one delayed parent. The saved continuation
    lives exactly two slots behind the new values. -/
theorem andBuildT (ok : Clean g) (a : Good x) (u : Good y) (k : Good X) (t : Good Y)
    (cap₀ : height (conj x y) ≤ₚ d) (cap₁ : height (conj X Y) ≤ₚ d)
    (src : Proves nativeB v d (consN O D) (plus g (arr X (neg Y))) w h (wk (conj x y)))
    (fst : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (arr X (neg Y))) (wk x)) (wk (wk y))) L p (wk (wk (wk X))))
    (snd : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (arr X (neg Y))) (wk x)) (wk (wk y))) R q (wk (wk (wk Y)))) :
    Proves nativeB v d D g (andBuild x y X Y w L R)
      (bindN (feedN h (bindN (bindN (feedN (feedN (varN (lit 2)) p) q))))) (conj X Y) := by
  have read : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (arr X (neg Y))) (wk x)) (wk (wk y)))
      (third (wk (wk (wk (arr X (neg Y)))))) (varN (lit 2))
      (arr (wk (wk (wk X))) (neg (wk (wk (wk Y))))) := by
    rw [←wkNeg (wk (wk Y)),←wkArr,←wkNeg (wk Y),←wkArr,←wkNeg,←wkArr]
    exact thirdT ..
  have term := (read.app fst (machine.normalShift ..) (nNeg (machine.normalShift ..))).app
    snd (machine.normalShift ..) normalBot
  have r : height (arr (wk x) (neg (wk y))) ≤ₚ d := by
    rw [hArr a.weaker.validity u.weaker.neg.validity,hNeg u.weaker.validity,
      hWk a.validity,hWk u.validity]
    rw [hConj a.validity u.validity] at cap₀
    exact leTrans (leStep _) cap₀
  have m : height (neg (wk (wk y))) ≤ₚ d := by
    rw [hNeg u.weaker.weaker.validity,hWk u.weaker.validity]
    rw [hArr a.weaker.validity u.weaker.neg.validity,hNeg u.weaker.validity] at r
    exact leTrans (leStep _) (supLt.mp r).2
  have z := abstractNeg term (plusNeat ..) u.weaker.weaker.validity m
  rw [←wkNeg] at z
  have bar := z.lam (plusNeat ..) a.weaker.validity u.weaker.neg.validity r
  rw [View.wkConj] at src
  have out := src.app bar (a.weaker.arr u.weaker.neg).1 normalBot
  exact abstractNeg out ok.1 (k.arr t.neg).validity cap₁

/-! Disjunction consumes two delayed parent slots. Each branch captures
    its own input and calls the corresponding continuation. -/
theorem orBuildT (ok : Clean g) (a : Good x) (u : Good y) (k : Good X) (t : Good Y)
    (cap₀ : height (disj x y) ≤ₚ d) (cap₁ : height (disj X Y) ≤ₚ d)
    (src : Proves nativeB v d (consN O (consN O D)) (plus (plus g (neg X)) (wk (neg Y)))
      w h (wk (wk (disj x y))))
    (fst : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg X)) (wk (neg Y))) (wk (wk x))) L p (wk (wk (wk X))))
    (snd : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg X)) (wk (neg Y))) (wk (wk y))) R q (wk (wk (wk Y)))) :
    Proves nativeB v d D g (orBuild x y X Y w L R)
      (bindN (bindN (feedN (feedN h (bindN (feedN (varN (lit 2)) p)))
         (bindN (feedN (varN O) q))))) (disj X Y) := by
  have left : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg X)) (wk (neg Y))) (wk (wk x)))
      (third (wk (wk (wk (neg X))))) (varN (lit 2)) (neg (wk (wk (wk X)))) := by
    rw [←wkNeg (wk (wk X)),←wkNeg (wk X),←wkNeg]
    exact thirdT ..
  have right : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg X)) (wk (neg Y))) (wk (wk y)))
      (prev (wk (wk (wk (neg Y))))) (varN O) (neg (wk (wk (wk Y)))) := by
    rw [←wkNeg (wk (wk Y)),←wkNeg (wk Y),←wkNeg]
    exact previous ..
  rw [hDisj a.validity u.validity] at cap₀
  have ax : height (neg (wk (wk x))) ≤ₚ d := by
    rw [hNeg a.weaker.weaker.validity,hWk a.weaker.validity,hWk a.validity]
    exact leTrans (leStep _) (supLt.mp cap₀).1
  have ay : height (neg (wk (wk y))) ≤ₚ d := by
    rw [hNeg u.weaker.weaker.validity,hWk u.weaker.validity,hWk u.validity]
    exact leTrans (leStep _) (leTrans (leStep _) (supLt.mp cap₀).2)
  have l := abstractNeg (left.app fst (machine.normalShift ..) normalBot) (plusNeat ..)
    a.weaker.weaker.validity ax
  have r := abstractNeg (right.app snd (machine.normalShift ..) normalBot) (plusNeat ..)
    u.weaker.weaker.validity ay
  rw [View.wkDisj,View.wkDisj] at src
  have out := (src.app l a.weaker.weaker.neg.1 u.weaker.weaker.double.1).app
    r u.weaker.weaker.neg.1 normalBot
  have m : height (neg (wk (neg Y))) ≤ₚ d := by
    rw [hNeg t.neg.weaker.validity,hWk t.neg.validity,hNeg t.validity]
    rw [hDisj k.validity t.validity] at cap₁
    exact leTrans (leStep _) (supLt.mp cap₁).2
  have bar := abstractNeg out (plusNeat ..) t.neg.weaker.validity m
  rw [←wkNeg] at bar
  exact bar.lam ok.1 k.neg.validity t.double.validity cap₁

#print axioms andBuildT
#print axioms orBuildT
end Relay
end Aperture.PRA.Finite.Expr.Plain

import OriginalSeedRecoder.Transport.SourcePlace
import OriginalSeedRecoder.Transport.SourceAtomBuild

/-! The logical packet builders consume exactly the children requested
    by numerical delayed transport.  No call is made at a larger formula. -/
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

theorem andLeft (b z x y : M) :
    Var (ports (andBand b z x y)) (S (width (ports z))) (origin b (andBand b z x y) x) := by
  have r := originHere b (grow z (joined b z x y)) x
  simp only [widthGrow,originGrow] at r
  rw [andBand,portsGrow,originGrow,originGrow,originGrow]
  exact r.next _
theorem andRight (b z x y : M) :
    Var (ports (andBand b z x y)) (S (S (width (ports z)))) (origin b (andBand b z x y) y) := by
  have r := originHere b (grow (grow z (joined b z x y)) (wk (origin b z x))) y
  simp only [widthGrow,originGrow] at r
  rw [andBand,originGrow,originGrow,originGrow];exact r
theorem orHere (b z x y a : M) :
    Var (ports (orBand b z x y a)) (S (S (width (ports z)))) (origin b (orBand b z x y a) a) := by
  have r := originHere b (orZone b z x y) a
  simp only [orZone,widthGrow,originGrow] at r
  simp only [orBand,orZone,originGrow];exact r

theorem sideBounds (en : Normal (scope z)) (b x y : M) (j : Nat) (tag : j = 5 ∨ j = 6)
    (h : depth (bin j x y) ⊕ₚ lit 3 ≤ₚ d) :
    (depth x ⊕ₚ lit 3 ≤ₚ d ∧ depth y ⊕ₚ lit 3 ≤ₚ d) ∧
    (height (origin b z (bin j x y)) ≤ₚ d ∧ height (target b z (bin j x y)) ≤ₚ d) := by
  have u := (originGood en b x).validity
  have v := (originGood en b y).validity
  have ux : height (origin b z x) = depth x := sideHeight ..
  have vy : height (origin b z y) = depth y := sideHeight ..
  have cap : depth (bin j x y) ≤ₚ d := by
    exact leTrans (by simpa only [addZ] using leAddLeft (depth (bin j x y)) (leZ (lit 3))) h
  refine ⟨?_,by rw [origin,target,sideHeight,sideHeight];exact ⟨cap,cap⟩⟩
  have bound : depth x ≤ₚ depth (bin j x y) ∧ depth y ≤ₚ depth (bin j x y) := by
    rw [←ux,←vy,←sideHeight (scope z) (A b) (I b) (J b) (bin j x y)]
    unfold origin at u v ⊢
    rcases tag with rfl | rfl
    · rw [sideAnd,hConj u v]
      exact ⟨leTrans (supLe.mp (leR _)).1 (leTrans (leStep _) (leStep _)),
        leTrans (leStep _) (leTrans (supLe.mp (leR _)).2 (leTrans (leStep _) (leStep _)))⟩
    · rw [sideOr,hDisj u v]
      exact ⟨leTrans (leStep _) (leTrans (supLe.mp (leR _)).1 (leStep _)),
        leTrans (leStep _) (leTrans (leStep _) (leTrans (supLe.mp (leR _)).2 (leStep _)))⟩
  exact ⟨leTrans (leAddRight bound.1 _) h,leTrans (leAddRight bound.2 _) h⟩

theorem andT
    (left : Permit v d c n f r b (andBand b z x y) x
      (askChild b (andBand b z x y) x (S (width (ports z)))) L)
    (right : Permit v d c n f r b (andBand b z x y) y
      (askChild b (andBand b z x y) y (S (S (width (ports z))))) R) :
    Permit v d c n f r b z (bin 5 x y) w (andCert b z x y w L R) := by
  intro en src
  obtain ⟨hc,lim,k,dep,wf,canonical,o⟩ := en
  change Place c n f r b z at o
  obtain ⟨⟨hx,hy⟩,h0,h1⟩ := sideBounds o.2.1 b x y 5 (.inl rfl) dep
  rw [bin,Checker.wfBinary (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide))] at wf
  obtain ⟨cx,cy⟩ := normAnd canonical
  have a := originGood o.2.1 b x
  have u := originGood o.2.1 b y
  have s := targetGood o.2.1 b x
  have t := targetGood o.2.1 b y
  have o' : Place c n f r b (andBand b z x y) :=
    ((o.next (s.arr t.neg)).next a.weaker).next u.weaker.weaker
  have l := left ⟨hc,lim,k,hx,wf.1,cx,o'⟩ (sinkGiven o'.2.1 (andLeft ..))
  have j := right ⟨hc,lim,k,hy,wf.2,cy,o'⟩ (sinkGiven o'.2.1 (andRight ..))
  rw [Output,askProgram o'.2.1,andSize] at l j
  simp only [andBand,ghostGrow,portsGrow,targetGrow,joined] at l j
  rw [Input,sinkAnd,ghostGrow,portsGrow,originGrow,origin,sideAnd,joined] at src
  rw [origin,sideAnd] at h0
  rw [target,sideAnd] at h1
  rw [Output,congrAnd,target,sideAnd]
  exact andBuildT o.1 a u s t h0 h1 src l j

theorem orT
    (left : Permit v d c n f r b (orBand b z x y x) x
      (askChild b (orBand b z x y x) x (S (S (width (ports z))))) L)
    (right : Permit v d c n f r b (orBand b z x y y) y
      (askChild b (orBand b z x y y) y (S (S (width (ports z))))) R) :
    Permit v d c n f r b z (bin 6 x y) w (orCert b z x y w L R) := by
  intro en src
  obtain ⟨hc,lim,k,dep,wf,canonical,o⟩ := en
  change Place c n f r b z at o
  obtain ⟨⟨hx,hy⟩,h0,h1⟩ := sideBounds o.2.1 b x y 6 (.inr rfl) dep
  rw [bin,Checker.wfBinary (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide))] at wf
  obtain ⟨cx,cy⟩ := normOr canonical
  have a := originGood o.2.1 b x
  have u := originGood o.2.1 b y
  have s := targetGood o.2.1 b x
  have t := targetGood o.2.1 b y
  have o' : Place c n f r b (orZone b z x y) := (o.next s.neg).next t.neg.weaker
  have ox : Place c n f r b (orBand b z x y x) := o'.next a.weaker.weaker
  have oy : Place c n f r b (orBand b z x y y) := o'.next u.weaker.weaker
  have l := left ⟨hc,lim,k,hx,wf.1,cx,ox⟩ (sinkGiven ox.2.1 (orHere ..))
  have j := right ⟨hc,lim,k,hy,wf.2,cy,oy⟩ (sinkGiven oy.2.1 (orHere ..))
  rw [Output,askProgram ox.2.1,orSize] at l
  rw [Output,askProgram oy.2.1,orSize] at j
  simp only [orBand,orZone,ghostGrow,portsGrow,targetGrow] at l j
  simp only [Input,sinkOr,orZone,ghostGrow,portsGrow,originGrow] at src
  rw [origin,sideOr] at src h0
  rw [target,sideOr] at h1
  rw [Output,congrOr,target,sideOr]
  exact orBuildT o.1 a u s t h0 h1 src l j

#print axioms andT
#print axioms orT
end Relay
end Aperture.PRA.Finite.Expr.Plain

import PrimitiveDescent.Internal.PRDescentKit

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Code (pairEq leftEq rightEq)

structure Journey where
  atom : Nat → E → E → E
  first : Nat → E → E → E
  second : Nat → E → E → E → E
  finish : Nat → E → E → E → E → E

def item (t x a : Nat) := encode (encode t x) a
def twoF (t y n : E) := ltIf t (constant 4) n (ltIf t (constant 7) y n)
def branch (t x : Nat) := if t = 3 then x else if t < 7 then (decode x).1 else (decode x).2

def Journey.walk (J : Journey) : Machine where
  enter :=
    let t := left (left arg)
    let d := right (left arg)
    let a := right arg
    let u := eqIf t (constant 3) d (ltIf t (constant 7) (left d) (right d))
    ltIf t (constant 3)
      (out (menu t (fun r => J.atom r d a) 8))
      (ask (pair u (menu t (fun r => J.first r d a) 8)) (pair (constant 0) arg))
  back :=
    let v := right (left arg)
    let w := right arg
    let t := left (left v)
    let d := right (left v)
    let a := right v
    let close := fun z => out (menu (left (left z)) (fun r =>
      J.finish r (right (left z)) (right z) (right v) w) 8)
    chooseZero (left (left arg))
      (twoF t
        (ask (pair (right d) (menu t (fun r => J.second r d a w) 8))
          (pair (constant 1) (pair v w)))
        (out (menu t (fun r => J.finish r d a w (constant 0)) 8)))
      (close (left v))

variable {J : Journey} {t d a p q b c y z v : Nat}

def Reads (J : Journey) (t d a v : Nat) :=
  Eval J.walk (item t d a) v (fuel (encode t d))

theorem pairCongr (f : Nat → Nat → Nat) {x y l r : Nat} (h : x = y) (k : l = r) :
    f x l = f y r := by cases h;cases k;rfl

theorem readAtom (h : t < 3) (f : ∀ D A s, unary D s = d → unary A s = a →
    unary (J.atom t D A) s = v) : Reads J t d a v := by
  apply leaf
  have e : unary (left (left arg)) (item t d a) = t := by simp only [clock_code,item]
  simp only [Journey.walk,Aperture.Code.ltEq,Aperture.Code.constEq,e,ite_eq_left h,outSpec]
  apply congrArg yieldV
  rw [menuSpec _ e (by omega)]
  apply f <;> simp only [item,clock_code]

theorem readFirst (lo : 3 ≤ t) (hi : t ≤ 8) (w : branch t d = p)
    (h : ∀ D A s, unary D s = d → unary A s = a → unary (J.first t D A) s = b) :
    unary J.walk.enter (item t d a) = request (encode p b) (encode 0 (item t d a)) := by
  have e : unary (left (left arg)) (item t d a) = t := by simp only [clock_code,item]
  simp only [Journey.walk,Aperture.Code.ltEq,Aperture.Code.constEq,e,
    ite_eq_right (Nat.not_lt.mpr lo),askSpec,pairEq,argE]
  rw [menuSpec _ e hi]
  refine congrArg (fun k => request k _) (pairCongr encode ?_ ?_)
  · unfold branch at w; simp only [item,clock_code,w]
  · apply h <;> simp only [item,clock_code]

theorem readOne (bound : t = 3 ∨ t = 7 ∨ t = 8) (w : branch t d = p)
    (child : Eval J.walk (encode p b) y (fuel p))
    (h : ∀ D A s, unary D s = d → unary A s = a → unary (J.first t D A) s = b)
    (f : ∀ D A Y Z s, unary D s = d → unary A s = a → unary Y s = y → unary Z s = 0 →
      unary (J.finish t D A Y Z) s = v)
    (sz : fuel p + 2 ≤ fuel (encode t d)) : Reads J t d a v := by
  refine single (readFirst (by omega) (by omega) w h) child ?_ sz
  let S := encode (encode 0 (item t d a)) y
  change unary J.walk.back S = _
  have e : unary (left (left (right (left arg)))) S = t := by simp only [S,item,clock_code]
  have z : unary (left (left arg)) S = 0 := by simp only [S,clock_code]
  simp only [Journey.walk,Aperture.Code.zeroEq,z,ite_true]
  have n : ∀ x y : E, unary (twoF (left (left (right (left arg)))) x y) S = unary y S := by
    simp only [twoF,Aperture.Code.ltEq,e,Aperture.Code.constEq]
    repeat' split
    all_goals omega
  rw [n]
  simp only [outSpec]
  apply congrArg yieldV
  rw [menuSpec _ e (by omega)]
  apply f <;> simp only [S,item,clock_code]

theorem readTwo (bound : 4 ≤ t ∧ t < 7)
    (ca : Eval J.walk (encode p b) y (fuel p)) (cb : Eval J.walk (encode q c) z (fuel q))
    (h : ∀ D A s, unary D s = encode p q → unary A s = a → unary (J.first t D A) s = b)
    (i : ∀ D A Y s, unary D s = encode p q → unary A s = a → unary Y s = y →
      unary (J.second t D A Y) s = c)
    (f : ∀ D A Y Z s, unary D s = encode p q → unary A s = a → unary Y s = y →
      unary Z s = z → unary (J.finish t D A Y Z) s = v) : Reads J t (encode p q) a v := by
  have w : branch t (encode p q) = p := by
    rw [branch,ite_eq_right (by omega),ite_eq_left bound.2,decoded]
  refine both (l:=encode 1 (encode (item t (encode p q) a) y))
    (readFirst (by omega) (by omega) w h) ca ?_ cb ?_ (by simp only [fuel,spare];omega)
  · let S := encode (encode 0 (item t (encode p q) a)) y
    change unary J.walk.back S = _
    have e : unary (left (left (right (left arg)))) S = t := by simp only [S,item,clock_code]
    have h0 : unary (left (left arg)) S = 0 := by simp only [S,clock_code]
    simp only [Journey.walk,Aperture.Code.zeroEq,h0,ite_true,twoF,Aperture.Code.ltEq,e,
      Aperture.Code.constEq,ite_eq_right (Nat.not_lt.mpr bound.1),ite_eq_left bound.2,
      askSpec,pairEq]
    rw [menuSpec _ e (by omega)]
    refine pairCongr request (pairCongr encode ?_ ?_) ?_
    · simp only [S,item,clock_code]
    · apply i <;> simp only [S,item,clock_code]
    · simp only [S,clock_code]
  · let S := encode (encode 1 (encode (item t (encode p q) a) y)) z
    change unary J.walk.back S = _
    have e : unary (left (left (left (right (left arg))))) S = t := by
      simp only [S,item,clock_code]
    have h1 : unary (left (left arg)) S = 1 := by simp only [S,clock_code]
    simp only [Journey.walk,Aperture.Code.zeroEq,h1,Nat.succ_ne_zero,ite_false,outSpec]
    apply congrArg yieldV
    rw [menuSpec _ e (by omega)]
    apply f <;> simp only [S,item,clock_code]

#print axioms readOne
#print axioms readTwo

end Aperture.Graded.PrimitiveDescent.Walk
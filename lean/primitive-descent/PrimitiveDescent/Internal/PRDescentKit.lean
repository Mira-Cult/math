import PrimitiveDescent.Internal.PRDescentProofCode

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Code (one leftEq rightEq ifEq constEq)

def menu (t : E) (p : Nat → E) : Nat → E
  | 0 => p 0
  | n+1 => eqIf t (constant (n+1)) (p (n+1)) (menu t p n)

theorem menuSpec {t : E} {k s : Nat} (p : Nat → E) {n : Nat} (e : unary t s = k)
    (m : k ≤ n) : unary (menu t p n) s = unary (p k) s := by
  induction n with
  | zero => rw [show k = 0 by omega,menu]
  | succ n ih =>
    rw [menu,ifEq,e,constEq]
    split
    · rename_i h; rw [h]
    · exact ih (by omega)

structure Kit where
  first : Nat → E
  second : Nat → E
  finish : Nat → E

def binary (t y n : E) :=
  eqIf t (constant 9) y (eqIf t (constant 12) y
    (eqIf t (constant 16) y (eqIf t (constant 17) y n)))

abbrev Binary (n : Nat) := n = 9 ∨ n = 12 ∨ n = 16 ∨ n = 17

theorem binarySpec (x y n : E) (s : Nat) :
    unary (binary x y n) s = if Binary (unary x s) then unary y s else unary n s := by
  simp only [binary,Binary,clock_code]
  repeat' split
  all_goals omega

def joined (x y z : Nat) := encode x (encode y z)
def task (t d p q a : Nat) := encode (node t d p q) a

def Kit.walk (K : Kit) : Machine where
  enter :=
    let t := left (left arg)
    let x := left (right (right (left arg)))
    let close := out (via (menu (left (left (left arg))) K.finish 29)
      (pair arg (pair (constant 0) (constant 0))))
    ltIf t (constant 3) close (ltIf t (constant 24)
      (ask (pair x (via (menu (left (left arg)) K.first 29) arg)) (pair (constant 0) arg))
      close)
  back :=
    let k := right (left arg)
    let v := right arg
    let t := left (left k)
    let y := right (right (right (left k)))
    let close := fun x z w => out (via (menu (left (left (left arg))) K.finish 29)
      (pair x (pair z w)))
    chooseZero (left (left arg))
      (binary t
        (ask (pair y (via (menu (left (left arg)) K.second 29) k))
          (pair (constant 1) (pair k v)))
        (close k v (constant 0)))
      (close (left k) (right k) v)

variable {K : Kit} {t d p q a y z v b c : Nat}

theorem closeMenu (K : Kit) (ht : t ≤ 29) :
    unary (menu (left (left (left arg))) K.finish 29) (joined (task t d p q a) y z) =
    unary (K.finish t) (joined (task t d p q a) y z) :=
  menuSpec _ (by simp only [joined,task,node,clock_code]) ht

theorem openMenu (f : Nat → E) (ht : t ≤ 29) :
    unary (menu (left (left arg)) f 29) (task t d p q a) =
    unary (f t) (task t d p q a) :=
  menuSpec _ (by simp only [task,node,clock_code]) ht

theorem noChild (lo : t < 3 ∨ 24 ≤ t) (hi : t ≤ 29)
    (h : unary (K.finish t) (joined (task t d p q a) 0 0) = v) :
    Eval K.walk (task t d p q a) v (fuel (node t d p q)) := by
  apply leaf
  have u : unary (left (left arg)) (task t d p q a) = t := by
    simp only [task,node,clock_code]
  have f := (closeMenu K hi).trans h
  unfold joined at f
  simp only [Kit.walk,Aperture.Code.ltEq,u,constEq,outSpec,oneE,
    Aperture.Code.pairEq,argE,f]
  rcases lo with e|e
  · rw [ite_eq_left e]
  · rw [ite_eq_right (show ¬ t < 3 by omega),ite_eq_right (by omega)]

theorem firstChild (lo : 3 ≤ t) (hi : t < 24)
    (h : unary (K.first t) (task t d p q a) = b) :
    unary K.walk.enter (task t d p q a) =
    request (encode p b) (encode 0 (task t d p q a)) := by
  have f := (openMenu K.first (show t ≤ 29 by omega)).trans h
  unfold task node at *
  simp only [Kit.walk,clock_code,f,ite_eq_right (Nat.not_lt.mpr lo),ite_eq_left hi]

theorem singleChild (lo : 3 ≤ t) (hi : t < 24) (u : ¬Binary t)
    (p1 : Eval K.walk (encode p b) y (fuel p))
    (h : unary (K.first t) (task t d p q a) = b)
    (f : unary (K.finish t) (joined (task t d p q a) y 0) = v) :
    Eval K.walk (task t d p q a) v (fuel (node t d p q)) := by
  refine single (firstChild lo hi h) p1 ?_ ?_
  · have e := (closeMenu K (show t ≤ 29 by omega)).trans f
    unfold joined at e
    unfold task node at e ⊢
    simp only [Kit.walk,binarySpec,clock_code,e,ite_true,ite_eq_right u]
  · simp only [node,fuel,spare];omega

theorem twoChildren (bound : 3 ≤ t ∧ t < 24) (u : Binary t)
    (p1 : Eval K.walk (encode p b) y (fuel p)) (p2 : Eval K.walk (encode q c) z (fuel q))
    (h : unary (K.first t) (task t d p q a) = b)
    (i : unary (K.second t) (task t d p q a) = c)
    (f : unary (K.finish t) (joined (task t d p q a) y z) = v) :
    Eval K.walk (task t d p q a) v (fuel (node t d p q)) := by
  obtain ⟨lo,hi⟩ := bound
  refine both (l:=encode 1 (encode (task t d p q a) y)) (firstChild lo hi h) p1 ?_ p2 ?_ ?_
  · have e := (openMenu K.second (show t ≤ 29 by omega)).trans i
    unfold task node at e ⊢
    simp only [Kit.walk,binarySpec,clock_code,e,ite_true,ite_eq_left u]
  · have e := (closeMenu K (show t ≤ 29 by omega)).trans f
    unfold joined at e
    unfold task node at e ⊢
    simp (config := {decide:=true}) only [Kit.walk,clock_code,e]
  · simp only [node,fuel,spare];omega

#print axioms noChild
#print axioms singleChild
#print axioms twoChildren

end Aperture.Graded.PrimitiveDescent.Walk
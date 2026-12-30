import PrimitiveDescent.Internal.PRDescentProofCode

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

theorem headSpec {x : E} {s a : Nat} {l : List Nat} (h : unary x s = pack (a::l)) :
    unary (hd x) s = a := by
  simp only [clock_code,h,pack]

theorem tailSpec {x : E} {s : Nat} {l : List Nat} (h : unary x s = pack l) :
    unary (tl x) s = pack l.tail := by
  cases l <;> simp [clock_code,h,pack,decode]

theorem atSpec {x i : E} {s k : Nat} {l : List Nat}
    (h : unary x s = pack l) (m : unary i s = k) :
    unary (entry x i) s = l[k]?.getD 0 := by
  simp only [clock_code,h,m]
  have q : l[k]? = (l.drop k)[0]? := by simp
  rw [q]
  cases l.drop k <;> simp [pack,decoded,decode]

/-- Position zero: m=0 removes the head; m=a+1 inserts a. -/
def changeAt (m : Nat) : Nat → List Nat → List Nat
  | 0, xs => if m = 0 then xs.tail else (m-1) :: xs
  | _+1, [] => []
  | i+1, a::xs => a :: changeAt m i xs

def focusMachine : Machine where
  enter :=
    let m := left arg
    let i := left (right arg)
    let l := right (right arg)
    chooseZero i (out (chooseZero m (tl l) (consCode (one pred m) l)))
      (chooseZero l (out (constant 0))
        (ask (pair m (pair (one pred i) (tl l))) (hd l)))
  back := out (consCode (left arg) (right arg))

theorem focusRun (m i : Nat) (l : List Nat) :
    Eval focusMachine (encode m (encode i (pack l))) (pack (changeAt m i l)) (fuel i) := by
  induction i generalizing l with
  | zero =>
    apply leaf
    rw [changeAt]
    cases m with
    | zero =>
      cases l <;> simp [focusMachine,clock_code,pack,decode]
    | succ m =>
      simp only [focusMachine,clock_code,Nat.succ_ne_zero,ite_true,ite_false,pack]
  | succ i ih =>
    cases l with
    | nil =>
      apply leaf
      simp only [focusMachine,clock_code,changeAt,pack,Nat.succ_ne_zero,ite_true,ite_false]
    | cons a l =>
      refine single (k:=a) ?_ (ih l) ?_ (by unfold fuel;omega)
      · simp only [focusMachine,clock_code,pack,Nat.succ_ne_zero,ite_false]
      · simp only [focusMachine,clock_code,changeAt,pack]

def update (m i x : E) := run focusMachine (four i) (pair m (pair i x))

theorem updateSpec {m i x : E} {s j k : Nat} {l : List Nat}
    (h : unary m s = j) (a : unary i s = k) (b : unary x s = pack l) :
    unary (update m i x) s = pack (changeAt j k l) :=
  runSpec (focusRun j k l) (by simp only [clock_code,a]) (by simp only [clock_code,h,a,b])

theorem eraseAux (i : Nat) (l : List Nat) : changeAt 0 i l = l.eraseIdx i := by
  induction i generalizing l with
  | zero => cases l <;> simp [changeAt]
  | succ i ih => cases l <;> simp [changeAt,ih]

theorem insertAux {A : Type} (f : A → Nat) (i : Nat) {x : A} {l r : List A}
    (h : insertAt? i x l = some r) :
    changeAt (f x+1) i (l.map f) = r.map f := by
  induction i generalizing l r with
  | zero =>
    simp only [insertAt?,Option.some.injEq] at h
    subst r
    simp [changeAt]
  | succ i ih =>
    cases l with
    | nil => simp [insertAt?] at h
    | cons a l =>
      rw [insertAt?] at h
      obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp h
      simp [changeAt,ih e]

#print axioms updateSpec
#print axioms insertAux

end Aperture.Graded.PrimitiveDescent.Walk
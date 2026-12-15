import ApertureWidthOrder

/-! A finite menu of static history comparators. The running comparison
of two codes need not construct or search for an arithmetic proof. -/
namespace Aperture.Levels.Widths
open Descent Bridge Batch
open Omega (key cut keyCode)

def column (g j : Nat) := Code.two (Graded.Code.program g j)
  (Code.one Code.second (.proj (0 : Fin 2))) (Code.one Code.second (.proj 1))

def valve (g : Nat) : Nat → PR 2
  | 0 => column g 0
  | m+1 => Code.eqIf (key 1) (Code.constant (m+1)) (column g (m+1)) (valve g m)

def bank (g m : Nat) := fork (valve g m)

theorem columnCode (g j y x : Nat) :
    test (column g j) y x = test (Graded.Code.program g j) (decode y).2 (decode x).2 := by
  unfold test column
  rw [Code.runTwo,Code.runOne,Code.runOne,Code.runSecond,Code.runSecond]; rfl

theorem valveCode (g m y x : Nat) :
    test (valve g m) y x = test (column g (cut m (decode x).1)) y x := by
  induction m with
  | zero =>
    rw [valve, show cut 0 (decode x).1 = 0 by unfold cut; split <;> omega]
  | succ m ih =>
    have h : test (valve g (m+1)) y x =
        if (decode x).1 = m+1 then test (column g (m+1)) y x else test (valve g m) y x := by
      unfold test
      rw [valve,Code.runEq,keyCode,Code.runConstant]; rfl
    rw [h,ih]
    split
    · rename_i e; rw [e,cut,ite_eq_left (Nat.le_refl _)]
    · rw [show cut (m+1) (decode x).1 = cut m (decode x).1 by
        unfold cut; split <;> split <;> omega]

theorem written (g m y x : Nat) (h : (decode x).1 ≤ m) :
    test (bank g m) y x = test (bare g) y x := by
  have t : test (bank g m) y x = if (decode y).1 < (decode x).1 then 1
      else if (decode y).1 = (decode x).1 then test (valve g m) y x else 0 := by
    unfold test bank fork
    rw [Code.runLt,Code.runEq,keyCode,keyCode]; rfl
  rw [t,valveCode,columnCode,cut,ite_eq_left h]
  exact (show test (bare g) y x = _ from by
    have e := compareAt g (decode y).1 (decode y).2 (decode x).1 (decode x).2
    rw [encoded,encoded] at e
    exact e).symm

end Aperture.Levels.Widths

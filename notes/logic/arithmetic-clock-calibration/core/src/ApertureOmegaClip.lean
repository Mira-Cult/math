import ApertureOmegaOrder

/-! The m-th comparison agrees exactly through block m. Subsequent
blocks are retained but call the first comparator. The syntax is
finite even if a nonstandard first coordinate reaches it. -/
namespace Aperture.Levels.Omega
open Tree Descent Bridge Batch Graded.Wide

def cut (m r : Nat) := if r ≤ m then r else 0

def key (b : Fin 2) : PR 2 := Code.one Code.first (.proj b)

def column (j : Nat) := Code.two (program (j+1))
  (Code.one Code.second (.proj (0 : Fin 2))) (Code.one Code.second (.proj 1))

def valve : Nat → PR 2
  | 0 => column 0
  | m+1 => Code.eqIf (key 1) (Code.constant (m+1)) (column (m+1)) (valve m)

def clip (m : Nat) :=
  Code.ltIf (key 0) (key 1) (Code.inc .zero)
    (Code.eqIf (key 0) (key 1) (valve m) .zero)

theorem keyCode (i : Fin 2) (xs) : (key i).eval xs = (decode (xs i)).1 := by
  rw [key,Code.runOne,Code.runFirst]; rfl

theorem columnCode (j y x : Nat) :
    test (column j) y x = test (program (j+1)) (decode y).2 (decode x).2 := by
  unfold test column
  rw [Code.runTwo,Code.runOne,Code.runOne,Code.runSecond,Code.runSecond]; rfl

theorem valveCode (m y x : Nat) :
    test (valve m) y x = test (column (cut m (decode x).1)) y x := by
  induction m with
  | zero =>
    rw [valve, show cut 0 (decode x).1 = 0 by unfold cut; split <;> omega]
  | succ m ih =>
    have h : test (valve (m+1)) y x =
        if (decode x).1 = m+1 then test (column (m+1)) y x else test (valve m) y x := by
      unfold test
      rw [valve,Code.runEq,keyCode,Code.runConstant]; rfl
    rw [h,ih]
    split
    · rename_i e; rw [e,cut,ite_eq_left (Nat.le_refl _)]
    · rw [show cut (m+1) (decode x).1 = cut m (decode x).1 by
        unfold cut; split <;> split <;> omega]

theorem representsClip (m : Nat) : Represents (clip m) (blocks (cut m)) := by
  intro y x
  rw [← decidesBlock,verdict,← columnCode,← valveCode]
  unfold test clip
  rw [Code.runLt,Code.runEq,keyCode,keyCode]; rfl

end Aperture.Levels.Omega

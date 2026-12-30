import OriginalSeedRecoder.Transport.ZeroMatrix
import OriginalSeedRecoder.Arithmetic.PRADigits

/-! Reify arithmetic expressions by evaluating the *same expressions*
on PR symbols. Each use proves the equation in every model; no
reflection axiom or global interpreter is involved. -/

namespace Aperture.PRA.Finite
open Bridge Code
open Exec (eqv eqvHit eqvMiss)
variable {M : Type} [Ops M] [Model M]

scoped instance symOps : Ops (PR 1) := ⟨fun f t => .comp f t⟩

theorem quoteE {n} (f : PR n) (g : Fin n → PR 1) : eval f g = .comp f g := rfl

def Tracks (u x : M) (q : PR 1) := at1 q u = x

namespace Tracks
variable {u x y z : M} {a b c : PR 1}

theorem arg (u : M) : Tracks u u (.proj 0) := by
  unfold Tracks at1;rw [Equations.proj];rfl
theorem zero (u : M) : Tracks u Z Z := by
  unfold Tracks at1 Z
  rw [quoteE,Equations.comp,Equations.zero];rfl

theorem unary (f : PR 1) (i : Tracks u x a) : Tracks u (at1 f x) (at1 f a) := by
  unfold Tracks at1 at *
  rw [quoteE,Equations.comp]
  congr 1;funext n
  exact Fin.cases i (fun j => Fin.elim0 j) n

theorem binary (f : PR 2) (i : Tracks u x a) (j : Tracks u y b) :
    Tracks u (at2 f x y) (at2 f a b) := by
  unfold Tracks at1 at *
  unfold at2
  rw [quoteE,Equations.comp]
  congr 1;funext n
  exact Fin.cases i (fun k => Fin.cases j (fun l => Fin.elim0 l) k) n

theorem ternary (f : PR 3) (i : Tracks u x a) (j : Tracks u y b) (k : Tracks u z c) :
    Tracks u (at3 f x y z) (at3 f a b c) := by
  unfold Tracks at1 at *
  unfold at3
  rw [quoteE,Equations.comp]
  congr 1;funext n
  exact Fin.cases i (fun m => Fin.cases j (fun l => Fin.cases k
    (fun q => Fin.elim0 q) l) m) n

theorem litN (u : M) (n : Nat) : Tracks u (lit n) (lit n) := by
  induction n with
  | zero => exact zero u
  | succ n ih => exact unary .succ ih

theorem fst (i : Tracks u x a) : Tracks u (F x) (F a) := unary first i
theorem snd (i : Tracks u x a) : Tracks u (G x) (G a) := unary second i
theorem incr (i : Tracks u x a) : Tracks u (S x) (S a) := unary .succ i
theorem addN (i : Tracks u x a) (j : Tracks u y b) : Tracks u (x ⊕ₚ y) (a ⊕ₚ b) :=
  binary plus j i
theorem subN (i : Tracks u x a) (j : Tracks u y b) : Tracks u (x ⊖ₚ y) (a ⊖ₚ b) :=
  binary minus j i
theorem pair (i : Tracks u x a) (j : Tracks u y b) : Tracks u (pairN x y) (pairN a b) :=
  addN (by apply unary; exact addN i j) j
theorem cons (i : Tracks u x a) (j : Tracks u y b) : Tracks u (consN x y) (consN a b) :=
  incr (pair i j)
theorem fork (i : Tracks u x a) (j : Tracks u y b) (k : Tracks u z c) :
    Tracks u (tree x y z) (tree a b c) := cons i (pair j k)
theorem same (i : Tracks u x a) (j : Tracks u y b) (k : Tracks u z c)
    {w : M} {d : PR 1} (l : Tracks u w d) : Tracks u (eqv x y z w) (eqv a b c d) :=
  ternary switch ((i.subN j).addN (j.subN i)) k l

end Tracks

macro "quote_model" : tactic =>
  `(tactic| repeat' first
    | apply Tracks.arg | apply Tracks.zero | apply Tracks.litN
    | apply Tracks.fst | apply Tracks.snd | apply Tracks.incr
    | apply Tracks.fork | apply Tracks.cons | apply Tracks.pair
    | apply Tracks.same | apply Tracks.addN | apply Tracks.subN
    | apply Tracks.unary | apply Tracks.binary | apply Tracks.ternary)


namespace BoolCode

def yes (x : M) := eqv x O O Z
def no (x : M) := eqv x O Z O
def both (x y : M) := eqv x O y Z
def either (x y : M) := eqv x O O y
def test (x y : M) := eqv x y O Z
def lt (x y : M) := test (S x ⊖ₚ y) Z
def le (x y : M) := test (x ⊖ₚ y) Z

theorem test_iff {x y : M} : test x y = O ↔ x = y := by
  unfold test
  by_cases e : x = y
  · rw [eqvHit _ _ e];exact iff_of_true rfl e
  · rw [eqvMiss _ _ e];exact iff_of_false (Ne.symm (Equations.nz _)) e

theorem yes_iff {x : M} : yes x = O ↔ x = O := test_iff
theorem lt_iff {x y : M} : lt x y = O ↔ x <ₚ y := test_iff
theorem le_iff {x y : M} : le x y = O ↔ x ≤ₚ y := test_iff

theorem no_iff {x : M} : no x = O ↔ x ≠ O := by
  unfold no
  by_cases e : x = O
  · rw [eqvHit _ _ e];exact iff_of_false (Ne.symm (Equations.nz _)) (fun h => h e)
  · rw [eqvMiss _ _ e];exact iff_of_true rfl e

theorem both_iff {x y : M} : both x y = O ↔ x = O ∧ y = O := by
  unfold both
  by_cases e : x = O
  · rw [eqvHit _ _ e,and_iff_right e]
  · rw [eqvMiss _ _ e];exact iff_of_false (Ne.symm (Equations.nz _)) (fun h => e h.1)

theorem either_iff {x y : M} : either x y = O ↔ x = O ∨ y = O := by
  unfold either
  by_cases e : x = O
  · rw [eqvHit _ _ e];exact iff_of_true rfl (.inl e)
  · rw [eqvMiss _ _ e,or_iff_right e]

end BoolCode

#print axioms Tracks.binary
end Aperture.PRA.Finite

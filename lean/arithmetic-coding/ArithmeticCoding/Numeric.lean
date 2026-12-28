import Lean.Meta.Tactic.Simp.RegisterCommand
import ArithmeticCoding.Word

namespace Aperture.Code
open Bridge Batch KB

def constant {n : Nat} : Nat → PR n
  | 0 => .zero
  | k+1 => inc (constant k)

theorem runConstant {n} (k : Nat) (xs : Fin n → Nat) :
    (constant k).eval xs = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constant,runInc,ih]

def remainder : PR 2 := .recN .zero
  (eqIf (inc (.proj 0)) (.proj 2) .zero (inc (.proj 0)))

theorem runRem (a b : Nat) : test remainder a b = a % b := by
  induction a with
  | zero => exact (Nat.zero_mod _).symm
  | succ a ih =>
    change (eqIf (inc (.proj 0)) (.proj 2) .zero (inc (.proj 0)) : PR 3).eval
      (cons (test remainder a b) (cons a (cons b Fin.elim0))) = _
    rw [runEq,runInc,ih]
    change (if a%b + 1 = b then 0 else a%b + 1) = _
    cases b with
    | zero => simp
    | succ b =>
      have le : a % (b+1) < b+1 := Nat.mod_lt a (Nat.succ_pos b)
      rw [← Nat.mod_add_mod a (b+1) 1]
      split
      · rename_i e; rw [e,Nat.mod_self]
      · exact (Nat.mod_eq_of_lt (by omega)).symm

def fifth : PR 1 := .recN .zero
  (eqIf (two remainder (.proj 1) (constant 5)) (constant 4) (inc (.proj 0)) (.proj 0))

theorem runFifth (i : Nat) : unary fifth i = i / 5 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (eqIf (two remainder (.proj 1) (constant 5)) (constant 4)
      (inc (.proj 0)) (.proj 0) : PR 2).eval (cons (unary fifth i) (cons i Fin.elim0)) = _
    rw [runEq,runTwo,runRem,runConstant,runConstant,runInc,ih]
    change (if i % 5 = 4 then i/5+1 else i/5) = _
    split <;> omega

def revStep (f : PR 1) : PR 1 :=
  let w := one first (.proj 0 : PR 1)
  let acc := one second (.proj 0 : PR 1)
  pair (tl w) (inc (pair (one f (hd w)) acc))

theorem revOne (f : PR 1) (i : Nat) (l a : Word) :
    unary (revStep f) (encode (pack (i::l)) (pack a)) =
      encode (pack l) (pack (unary f i :: a)) := by
  unfold unary revStep
  simp only [runPair,runOne,runInc,runHd,runTl,runFirst,runSecond]
  simp [PR.eval,cons,pack,decoded,unary]

theorem revMany (f : PR 1) (l a : Word) :
    test (iterate (revStep f)) l.length (encode (pack l) (pack a)) =
      encode 0 (pack ((l.map (unary f)).reverse ++ a)) := by
  rw [runIterate]
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons,loopStep,revOne,ih]
    simp

def revMap (f : PR 1) : PR 2 :=
  one second (two (iterate (revStep f)) (.proj 0) (pair (.proj 1) .zero))

theorem runRevMap (f : PR 1) (l : Word) :
    test (revMap f) l.length (pack l) = pack (l.map (unary f)).reverse := by
  unfold test revMap
  rw [runOne,runSecond,runTwo,runPair]
  change (decode (test (iterate (revStep f)) l.length (encode (pack l) (pack [])))).2 = _
  rw [revMany,decoded,List.append_nil]

def mapCode (f : PR 1) : PR 2 :=
  two (revMap (.proj 0)) (.proj 0) (two (revMap f) (.proj 0) (.proj 1))

theorem runMap (f : PR 1) (l : Word) :
    test (mapCode f) l.length (pack l) = pack (l.map (unary f)) := by
  unfold test mapCode
  rw [runTwo,runTwo]
  change test (revMap (.proj 0)) l.length (test (revMap f) l.length (pack l)) = _
  rw [runRevMap]
  have h := runRevMap (.proj 0) (l.map (unary f)).reverse
  have e : unary (.proj 0) = id := rfl
  simpa [e] using h

#print axioms runMap
end Aperture.Code

register_simp_attr clock_code

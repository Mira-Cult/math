import ArithmeticCoding.PrimitiveOps

namespace Aperture.KB
open Batch
abbrev Word := List Nat

def pack : Word → Nat
  | [] => 0
  | i::w => encode i (pack w) + 1


theorem small (n : Nat) : (decode n).2 < n+1 := by
  have h := encoded n
  unfold encode at h
  omega

def unpack : Nat → Word
  | 0 => []
  | n+1 => (decode n).1 :: unpack (decode n).2
termination_by n => n
decreasing_by exact small _

theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [unpack,pack]
    | succ n => rw [unpack,pack,ih _ (small n),encoded]

theorem unpack_pack (w : Word) : unpack (pack w) = w := by
  induction w with
  | nil => rw [pack,unpack]
  | cons i w ih => simp [pack,unpack,decoded,ih]

end Aperture.KB

namespace Aperture.Code
open Bridge Batch KB

def iterate (f : PR 1) : PR 2 := .recN (.proj 0) (one f (.proj 0))

def loop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | i+1, s => f (loop f i s)

theorem runIterate (f : PR 1) (i s : Nat) :
    test (iterate f) i s = loop (unary f) i s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (one f (.proj 0) : PR 3).eval
      (cons (test (iterate f) i s) (cons i (cons s Fin.elim0))) = _
    rw [runOne,loop,← ih]
    rfl

theorem loopStep (f : Nat → Nat) (i s : Nat) :
    loop f (i+1) s = loop f i (f s) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loop,ih]; rfl

theorem frozen {f : Nat → Nat} {s} (h : f s = s) (i : Nat) :
    loop f i s = s := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loop,ih,h]

def hd {n} (x : PR n) := one first (one pred x)
def tl {n} (x : PR n) := one second (one pred x)

theorem runHd {n} (x : PR n) (xs) :
    (hd x).eval xs = (decode (x.eval xs - 1)).1 := by
  rw [hd,runOne,runOne,runPred,runFirst]

theorem runTl {n} (x : PR n) (xs) :
    (tl x).eval xs = (decode (x.eval xs - 1)).2 := by
  rw [tl,runOne,runOne,runPred,runSecond]

def tails : PR 1 := tl (.proj 0)
def nth (i w : PR 1) := two (iterate tails) i w
theorem tailsCode (l : Word) : unary tails (pack l) = pack l.tail := by
  unfold unary tails
  rw [runTl]
  change (decode (pack l - 1)).2 = _
  cases l <;> simp [pack,decoded,decode]

theorem dropCode (i : Nat) (l : Word) :
    test (iterate tails) i (pack l) = pack (l.drop i) := by
  rw [runIterate]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [loop,ih,tailsCode,← List.drop_one,List.drop_drop]

end Aperture.Code

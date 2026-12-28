import PaidScripts.Graph.Boundary

/-!
**Search terms** · primitive recursive fundamental sequence | numeric query reply |
two scans | snoc on literal codes | rootless graph histories

Specialize the two scans of ApertureDiagramConcatenation to actual natural
codes. Each reverse uses its word code as a primitive-recursion bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Graph

open Aperture hiding State Box Op clock step start wrap clockLabel Trace
open Aperture.KB (Word pack unpack before valid earlier)
open Aperture.Graded (State Box Op clock step start wrap clockLabel Trace capOmega)
open Aperture.Graded.Wide (literalOrder)

variable {g d : Nat} {h : Word}

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right hd tl inc pred constant pair
  chooseZero eqIf iterate loop runOne runTwo runPair runInc runIterate loopStep frozen)
open Aperture.Graded.Wide (literal literalSpec)


namespace Numeric

def scan : E :=
  let s : E := .proj 0
  let w := left s
  chooseZero w s (pair (tl w) (inc (pair (hd w) (right s))))

theorem empty (s : Nat) : unary scan (encode 0 s) = encode 0 s := by
  simp only [scan,clock_code]

theorem push (i : Nat) (w s : Word) :
    unary scan (encode (pack (i :: w)) (pack s)) = encode (pack w) (pack (i :: s)) := by
  simp only [scan,pack,clock_code]

theorem scanned (k : Nat) (w s : Word) (le : pack w ≤ k) :
    loop (unary scan) k (encode (pack w) (pack s)) =
    encode 0 (pack (w.reverse ++ s)) := by
  induction w generalizing k s with
  | nil => exact frozen (empty _) k
  | cons i w ih =>
    cases k with
    | zero => simp [pack] at le
    | succ k =>
      rw [loopStep,push,ih k _ (by rw [pack,Batch.encode] at le; omega)]
      simp

def rev : PR 2 :=
  one Code.second (two (iterate scan) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem rev_exact (w s : Word) : test rev (pack w) (pack s) = pack (w.reverse ++ s) := by
  unfold test rev
  rw [runOne,Code.runSecond,runTwo,runPair,runIterate]
  change (decode (loop (unary scan) (pack w) (encode (pack w) (pack s)))).2 = _
  rw [scanned _ _ _ (Nat.le_refl _),decoded]

def cat : PR 2 := two rev (two rev (.proj 0) .zero) (.proj 1)

theorem cat_exact (w s : Word) : test cat (pack w) (pack s) = pack (w ++ s) := by
  unfold test cat
  rw [runTwo,runTwo]
  change test rev (test rev (pack w) (pack [])) (pack s) = _
  rw [rev_exact,List.append_nil,rev_exact,List.reverse_reverse]

/-- A single binary PR program on literal codes and replies, with grade
and width both encoded in the first argument. -/
def answer : PR 2 :=
  one pred (two cat (inc (.proj 0)) (inc (pair (.proj 1) .zero)))

theorem answer_exact (g d : Nat) (h : Word) (n : Nat) :
    test answer (index g d h) n = index g d (h ++ [n]) := by
  unfold test answer
  rw [runOne,Code.runPred,runTwo,runInc,runInc,runPair]
  change test cat (index g d h + 1) (pack [n]) - 1 = _
  rw [index_succ,cat_exact]
  rfl

theorem yes {x y : Nat} : test literal y x = 1 ↔ literalOrder.lt y x := by
  rw [literalSpec]; split <;> simp_all

theorem fundamental (p : Port g d h) :
    let i := index g d h
    (∀ n, test literal (test answer i n) i = 1) ∧
    (∀ n m, test literal (test answer i n) (test answer i m) = 1 ↔ n < m) ∧
    (∀ y, test literal y i = 1 → test literal y (test answer i (y+1)) = 1) := by
  simp only [yes,answer_exact]
  exact ⟨p.smaller,p.increasing,fun _ => p.cofinal⟩

#print axioms answer_exact
#print axioms fundamental

end Numeric

end StockSponsor.Graph

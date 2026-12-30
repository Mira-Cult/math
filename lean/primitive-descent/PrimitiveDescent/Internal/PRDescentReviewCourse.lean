import PrimitiveDescent.Internal.PRDescentReviewRead
import PrimitiveDescent.Internal.PRDescentLists

/-! Course-of-values recursion realized by a literal PR expression.
    The step sees the current number and the previous values, newest first. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

def table (s : E) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let h := table s n
    unary s (encode n (pack h)) :: h

def frame (s : E) (n : Nat) := encode n (pack (table s n))
def advanceTable (s : E) := pair (inc (left arg)) (consCode s (right arg))

theorem tableSteps (s : E) (n : Nat) :
    loop (unary (advanceTable s)) n 0 = frame s n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [loop,h]
    simp only [advanceTable,frame,table,pack,clock_code]

def course (s : E) := via s (two (iterate (advanceTable s)) arg (constant 0))
def backAt (idx : E) := entry (right arg) (sub (left arg) (inc idx))

theorem current (s : E) (n : Nat) :
    unary (course s) n = unary s (frame s n) := by
  rw [course,oneE]
  congr 1
  unfold unary
  rw [runTwo,runIterate,← tableSteps]
  rfl

theorem previous (s : E) (n i : Nat) (h : i < n) :
    (table s n)[n-(i+1)]?.getD 0 = unary (course s) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i; rw [Nat.sub_self,table,current]; rfl
    · rw [show n+1-(i+1) = n-(i+1)+1 by omega,table,List.getElem?_cons_succ]
      exact ih (by omega)

@[clock_code] theorem frameLeft (s : E) (n : Nat) :
    unary (left arg) (frame s n) = n := by simp only [frame,clock_code]

theorem readBack {a s : E} {i n : Nat} (e : unary a (frame s n) = i) (h : i < n) :
    unary (backAt a) (frame s n) = unary (course s) i := by
  rw [backAt,atSpec (l:=table s n) (k:=n-(i+1)) (by simp only [frame,clock_code])
    (by rw [Aperture.Code.subEq,frameLeft,Aperture.Code.incEq,e])]
  exact previous s n i h

theorem splitN (x : Nat) : ∃ a b, x = encode a b :=
  ⟨_,_,(encoded x).symm⟩

#print axioms readBack
end DescentReview.Q

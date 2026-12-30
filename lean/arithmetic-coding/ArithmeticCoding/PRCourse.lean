import ArithmeticCoding.Word

/-! A real primitive-recursive combinator for course-of-values recursion
on numeric tree codes. The result table is packed in reverse order, so
a call to a smaller child code is a bounded table lookup. -/
namespace FiniteTrace.PRCourse
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch

def values (s : PR 2) : Nat → List Nat
  | 0 => []
  | n+1 => test s n (pack (values s n)) :: values s n

def table (s : PR 2) : PR 1 :=
  .recN .zero (inc (pair (two s (.proj 1) (.proj 0)) (.proj 0)))

def course (s : PR 2) : PR 1 := hd (one (table s) (inc (.proj 0)))

theorem tableCorrect (s : PR 2) (n : Nat) :
    unary (table s) n = pack (values s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (pair (two s (.proj 1) (.proj 0)) (.proj 0)) : PR 2).eval
      (cons (unary (table s) n) (cons n Fin.elim0)) = _
    rw [runInc,runPair,runTwo,ih]
    rfl

theorem courseCorrect (s : PR 2) (n : Nat) :
    unary (course s) n = test s n (pack (values s n)) := by
  unfold unary course
  rw [runHd,runOne,runInc]
  change (decode (Aperture.Code.unary (table s) (n+1)-1)).1 = _
  rw [tableCorrect,values,pack,Nat.add_sub_cancel,decoded]

theorem valuesLength (s : PR 2) (n : Nat) : (values s n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [values,ih]

theorem valuesEntry (s : PR 2) (n j : Nat) (h : j<n) :
    (values s n)[n-1-j]? = some (unary (course s) j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases he : j=n
    · subst j
      simp [values,courseCorrect]
    · have hj : j<n := by omega
      have eq : n+1-1-j=(n-1-j)+1 := by omega
      rw [eq,values,List.getElem?_cons_succ]
      exact ih j hj

/-- Arguments of s are [current code, previous result table]. This
    retrieves the result of a strictly smaller code j. -/
def prev (j : PR 2) : PR 2 :=
  hd (two (iterate tails) (sub (one pred (.proj 0)) j) (.proj 1))

theorem headPacked (w : Word) : (decode (pack w - 1)).1 = w.headD 0 := by
  cases w <;> simp [pack,decode,decoded]

theorem prevCorrect (s : PR 2) (j : PR 2) (n : Nat)
    (h : test j n (pack (values s n)) < n) :
    test (prev j) n (pack (values s n)) =
      unary (course s) (test j n (pack (values s n))) := by
  unfold prev test at *
  rw [runHd,runTwo,runSub,runOne,runPred]
  change (decode (Aperture.Bridge.test (iterate tails) (n-1-j.eval (cons n (cons (pack (values s n)) Fin.elim0))) (pack (values s n))-1)).1 = _
  rw [dropCode,headPacked]
  have headEq (xs : List Nat) : xs.headD 0 = (xs[0]?).getD 0 := by cases xs <;> rfl
  rw [headEq,List.getElem?_drop,Nat.add_zero,valuesEntry s n _ h]
  rfl

#print axioms courseCorrect
#print axioms valuesEntry
#print axioms prevCorrect
end FiniteTrace.PRCourse

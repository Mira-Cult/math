import ArithmeticCoding.Word

/-! Literal parameterized course-of-values primitive recursion in the
existing PR syntax, on actual packed numeric result words. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Code
open Bridge KB Batch

def three {n : Nat} (f : PR 3) (x y z : PR n) : PR n :=
  .comp f (Fin.cases x (Fin.cases y (fun _=>z)))

theorem runThree {n : Nat} (f : PR 3) (x y z : PR n) (xs : Fin n→Nat) :
    (three f x y z).eval xs=f.eval (cons (x.eval xs) (cons (y.eval xs) (cons (z.eval xs) Fin.elim0))) := by
  unfold three
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun k=>Fin.cases rfl (fun m=>Fin.elim0 m) k) j

def step3 (s : PR 3) (a n table : Nat) : Nat :=
  s.eval (cons a (cons n (cons table Fin.elim0)))

def paramTable (s : PR 3) (a : Nat) : Nat→List Nat
  | 0=>[]
  | n+1=>step3 s a n (pack (paramTable s a n)) :: paramTable s a n

/-- Input order [n,a], step arguments [parameter, current code, packed previous results]. -/
def paramTablePR (s : PR 3) : PR 2 :=
  .recN .zero (inc (pair (three s (.proj 2) (.proj 1) (.proj 0)) (.proj 0)))

theorem paramTablePR_exact (s : PR 3) (a n : Nat) :
    test (paramTablePR s) n a=pack (paramTable s a n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (inc (pair (three s (.proj 2) (.proj 1) (.proj 0)) (.proj 0)) : PR 3).eval
      (cons (test (paramTablePR s) n a) (cons n (cons a Fin.elim0)))=_
    rw [runInc,runPair,runThree,ih]
    rfl

def paramCoursePR (s : PR 3) : PR 2 := hd (two (paramTablePR s) (inc (.proj 0)) (.proj 1))

theorem paramCoursePR_exact (s : PR 3) (a n : Nat) :
    test (paramCoursePR s) n a=step3 s a n (pack (paramTable s a n)) := by
  unfold test paramCoursePR
  rw [runHd,runTwo,runInc]
  change (decode (test (paramTablePR s) (n+1) a-1)).1=_
  rw [paramTablePR_exact,paramTable,pack,Nat.add_sub_cancel,decoded]

theorem paramPrevious (s : PR 3) (a n i : Nat) (h : i<n) :
    (paramTable s a n)[n-1-i]?=some (test (paramCoursePR s) i a) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases he : i=n
    · subst i; simp [paramTable,paramCoursePR_exact]
    · have hi : i<n:=by omega
      rw [show n+1-1-i=(n-1-i)+1 by omega,paramTable,List.getElem?_cons_succ]
      exact ih hi

#print axioms paramTablePR_exact
#print axioms paramCoursePR_exact
#print axioms paramPrevious
end Aperture.Code

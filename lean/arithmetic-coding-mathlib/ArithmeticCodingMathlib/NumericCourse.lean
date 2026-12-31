import Mathlib.Computability.Primrec.List

/-! Bounded course-of-values iteration retaining a list of prior numerical
results. The parameter may contain fixed substitution/guard data. -/
set_option autoImplicit false
set_option warningAsError true
namespace ArithmeticCodingMathlib
variable {A B : Type} [Primcodable A] [Primcodable B]

def courseTable (step : A → Nat → List B → B) (a : A) : Nat → List B
  | 0 => []
  | n+1 => step a n (courseTable step a n) :: courseTable step a n

theorem courseTable_prim (step : A → Nat → List B → B)
    (h : Primrec (fun p : A × Nat × List B => step p.1 p.2.1 p.2.2)) :
    Primrec₂ (courseTable step) := by
  let s : Primrec₂ (fun (a : A) (p : Nat × List B) => step a p.1 p.2 :: p.2) :=
    Primrec.list_cons.comp h (Primrec.snd.comp Primrec.snd)
  apply (Primrec.nat_rec (Primrec.const []) s).of_eq
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => step a n l :: l) ih

def courseValue (step : A → Nat → List B → B) (a : A) (n : Nat) :=
  step a n (courseTable step a n)

theorem courseValue_prim (step : A → Nat → List B → B)
    (h : Primrec (fun p : A × Nat × List B => step p.1 p.2.1 p.2.2)) :
    Primrec₂ (courseValue step) :=
  h.comp (Primrec.fst.pair (Primrec.snd.pair (courseTable_prim step h)))

omit [Primcodable A] [Primcodable B] in theorem courseEntry (step : A → Nat → List B → B) (a : A) (n i : Nat)
    (hi : i<n) : (courseTable step a n)[n-1-i]? = some (courseValue step a i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i
      simp [courseTable,courseValue]
    · have hj : i<n := by omega
      rw [show n+1-1-i=(n-1-i)+1 by omega,courseTable,List.getElem?_cons_succ]
      exact ih hj

/-- Primitive recursion for a completely specified step and strict backward
branches, with deterministic default for malformed references. -/
def previous (d : B) (n : Nat) (l : List B) (i : Nat) :=
  l.getD (n-1-i) d

theorem previous_prim (d : B) :
    Primrec (fun p : Nat × List B × Nat => previous d p.1 p.2.1 p.2.2) :=
  (Primrec.list_getD d).comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) (Primrec.snd.comp Primrec.snd))

omit [Primcodable A] [Primcodable B] in theorem previous_correct (d : B) (s : A → Nat → List B → B) (a : A) (n i : Nat)
    (hi : i<n) : previous d n (courseTable s a n) i = courseValue s a i := by
  simp [previous,List.getD_eq_getElem?_getD,courseEntry s a n i hi]

#print axioms courseTable_prim
#print axioms courseValue_prim
#print axioms previous_correct
end ArithmeticCodingMathlib

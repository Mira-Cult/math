import Std

/-!
Search terms · first failed comparison | strict descent tree | chronological reader |
comparison from decreasing labels | exact residual labels | tree retraction

A transcript stores its latest entry at the head of the list. The only assumption
on the test needed to choose a failing reply is irreflexivity. The paper uses
well-ordering to evaluate the ordinal ranks, independently of these conversions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties.Reader

abbrev Test := Nat → Nat → Bool
abbrev History := List Nat

structure Tree where
  legal : History → Prop
  start : legal []
  parent : ∀ {a p}, legal (a :: p) → legal p

inductive Mark where
  | bottom
  | value (n : Nat)
  | top
  deriving DecidableEq, Repr

open Mark

def Below (D : Test) : Mark → Mark → Prop
  | top, _ => False
  | _, top => True
  | bottom, value _ => True
  | value a, value b => D a b = true
  | _, _ => False

/-- A run stops at bottom. The value of the total transition there is immaterial. -/
def update (D : Test) (q : Mark) (a : Nat) : Mark :=
  match q with
  | top => value a
  | value b => if D a b then value a else bottom
  | bottom => bottom

def run (D : Test) (z : Mark) : History → Mark
  | [] => z
  | a :: p => update D (run D z p) a

def valid (D : Test) (z : Mark) : History → Prop
  | [] => True
  | _ :: p => valid D z p ∧ run D z p ≠ bottom

variable {D : Test} {S : Tree} {z x y : Mark}

theorem drop (q : Mark) (a : Nat) (live : q ≠ bottom) :
    Below D (update D q a) q := by
  cases q with
  | bottom => contradiction
  | top => trivial
  | value b =>
    simp only [update]
    split <;> simp_all [Below]

/-- Answer a requested bottom by repetition if a previous entry exists. -/
def answer : Mark → Mark → Nat
  | _, value a => a
  | value a, _ => a
  | _, _ => 0

def Irreflexive (D : Test) : Prop := ∀ n, D n n = false

theorem hit (irr : Irreflexive D) (lt : Below D y x) :
    update D x (answer x y) = y ∨ (x = top ∧ y = bottom) := by
  cases x <;> cases y <;> simp_all [Below,update,answer,Irreflexive]

/-- A label decrease along each legal immediate edge. -/
structure Labelling (S : Tree) (D : Test) (z : Mark) where
  code : History → Mark
  starts : code [] = z
  steps : ∀ {a p}, S.legal (a :: p) → Below D (code (a :: p)) (code p)

/-- Only a single entry may be added to the target transcript per edge. -/
structure Comparison (S : Tree) (D : Test) (z : Mark) where
  map : History → History
  starts : map [] = []
  steps : ∀ {a p}, S.legal (a :: p) →
    ∃ b, map (a :: p) = b :: map p ∧ run D z (map p) ≠ bottom

theorem Comparison.validImage (f : Comparison S D z) {p : History} (ok : S.legal p) :
    valid D z (f.map p) := by
  induction p with
  | nil => rw [f.starts]; trivial
  | cons a p ih =>
    obtain ⟨b, e, live⟩ := f.steps ok
    rw [e]
    exact ⟨ih (S.parent ok), live⟩

def Comparison.pull (f : Comparison S D z) : Labelling S D z where
  code p := run D z (f.map p)
  starts := by rw [f.starts, run]
  steps := by
    intro a p ok
    obtain ⟨b, e, live⟩ := f.steps ok
    rw [e, run]
    exact drop _ _ live

def Labelling.write (b : Labelling S D z) : History → History
  | [] => []
  | a :: p => answer (b.code p) (b.code (a :: p)) :: b.write p

theorem noChildOfBottom (lt : Below D y x) : x ≠ bottom := by
  rintro rfl
  cases y <;> contradiction

theorem noTopChild (lt : Below D y x) : y ≠ top := by
  rintro rfl
  contradiction

theorem Labelling.onlyRoot (b : Labelling S D z) {p : History}
    (ok : S.legal p) (eq : b.code p = top) : p = [] ∧ z = top := by
  cases p with
  | nil => exact ⟨rfl, b.starts.symm.trans eq⟩
  | cons => exact False.elim (noTopChild (b.steps ok) eq)

/-- Only a request for bottom on the very first read can be exceeded.
That request necessarily ends the source branch. -/
theorem Labelling.delivers (b : Labelling S D z) (irr : Irreflexive D)
    {p : History} (ok : S.legal p) :
    run D z (b.write p) = b.code p ∨
      (z = top ∧ b.code p = bottom ∧ ∃ a, p = [a]) := by
  induction p with
  | nil => exact Or.inl b.starts.symm
  | cons a p ih =>
    have lt := b.steps ok
    rcases ih (S.parent ok) with eq | ⟨_,bad,_⟩
    · rw [Labelling.write, run, eq]
      rcases hit irr lt with good | ⟨init,last⟩
      · exact Or.inl good
      · obtain ⟨e,hz⟩ := b.onlyRoot (S.parent ok) init
        exact Or.inr ⟨hz,last,a,by rw [e]⟩
    · exact False.elim (noChildOfBottom lt bad)

def Labelling.compare (b : Labelling S D z) (irr : Irreflexive D) :
    Comparison S D z where
  map := b.write
  starts := rfl
  steps := by
    intro a p ok
    refine ⟨answer (b.code p) (b.code (a :: p)), rfl, ?_⟩
    have live := noChildOfBottom (b.steps ok)
    rcases b.delivers irr (S.parent ok) with eq | ⟨_,bad,_⟩
    · rw [eq]
      exact live
    · contradiction

theorem converts (irr : Irreflexive D) :
    Nonempty (Labelling S D z) ↔ Nonempty (Comparison S D z) :=
  ⟨fun ⟨b⟩ => ⟨b.compare irr⟩, fun ⟨f⟩ => ⟨f.pull⟩⟩

theorem exactAfterSeed (b : Labelling S D z) (irr : Irreflexive D)
    (seed : z ≠ top) {p : History} (ok : S.legal p) :
    (b.compare irr).pull.code p = b.code p := by
  rcases b.delivers irr ok with good | ⟨bad,_⟩
  · exact good
  · contradiction

/-- Only a comparison choosing the last entry itself on failure is canonical. -/
def Comparison.canonical (f : Comparison S D z) : Prop :=
  ∀ {a p y}, S.legal (a :: p) → f.map (a :: p) = y :: f.map p →
    ∀ n, f.pull.code p = value n → f.pull.code (a :: p) = bottom → y = n

theorem Labelling.canonical (b : Labelling S D z) (irr : Irreflexive D) :
    (b.compare irr).canonical := by
  intro a p y ok e n eq fail
  change run D z (b.write p) = value n at eq
  have e1 : b.code p = value n := by
    rcases b.delivers irr (S.parent ok) with good | ⟨_,bad,_⟩
    · exact good.symm.trans eq
    · exact False.elim (noChildOfBottom (b.steps ok) bad)
  have e2 : b.code (a :: p) = bottom := by
    rcases b.delivers irr ok with good | ⟨_,bad,_⟩
    · exact good.symm.trans fail
    · exact bad
  change answer (b.code p) (b.code (a :: p)) :: b.write p = y :: b.write p at e
  simp [e1,e2,answer] at e
  exact e.symm

theorem Comparison.recover (f : Comparison S D z) (chosen : f.canonical)
    (irr : Irreflexive D) {p : History} (ok : S.legal p) :
    (f.pull.compare irr).map p = f.map p := by
  change f.pull.write p = f.map p
  induction p with
  | nil => exact f.starts.symm
  | cons a p ih =>
    obtain ⟨y, eq, live⟩ := f.steps ok
    have step : f.pull.code (a :: p) = update D (f.pull.code p) y := by
      change run D z (f.map (a :: p)) = update D (run D z (f.map p)) y
      rw [eq,run]
    rw [Labelling.write,ih (S.parent ok),eq]
    have respond : answer (f.pull.code p) (f.pull.code (a :: p)) = y := by
      cases mark : f.pull.code p with
      | bottom => exact False.elim (live mark)
      | top => rw [step,mark]; rfl
      | value n =>
        rw [mark, update] at step
        split at step
        · rw [step]; rfl
        · rw [step]
          exact (chosen ok eq n mark step).symm
    rw [respond]

#print axioms drop
#print axioms Comparison.pull
#print axioms Labelling.compare
#print axioms Comparison.validImage
#print axioms Labelling.delivers
#print axioms converts
#print axioms exactAfterSeed
#print axioms Labelling.canonical
#print axioms Comparison.recover

end OrdinalProperties.Reader

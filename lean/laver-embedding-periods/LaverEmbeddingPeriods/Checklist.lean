import LaverEmbeddingPeriods.CutEscape

/-! External Tarski–Vaught test with finite support. Formula checklists
are concrete finite lists, not an assumed enumeration. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u
variable {V : Type u} {m : Rel V} {A B C D : V}

def atomList (n : Nat) : List Form :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    [Form.mem i j,.eq i j]

def expandList (l : List Form) : List Form :=
  l.flatMap fun p => [Form.ex p,.all p] ++
    l.flatMap fun q => [Form.and p q,.or p q,.imp p q,.bi p q]

def checklist : Nat → List Form
  | 0 => []
  | k+1 => checklist k ++ (atomList (k+1) ++ expandList (checklist k))

theorem checklist_later {p : Form} {k n : Nat} (h : p ∈ checklist k) (kn : k≤n) :
    p ∈ checklist n := by
  induction kn with
  | refl => exact h
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

theorem checklist_covers (p : Form) : ∃ k, p ∈ checklist k := by
  induction p with
  | mem i j | eq i j =>
    refine ⟨max i j + 1,?_⟩
    rw [checklist]
    apply List.mem_append.mpr
    right; apply List.mem_append.mpr; left
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
    simp
  | ex p h | all p h =>
    obtain ⟨k,pk⟩ := h
    refine ⟨k+1,?_⟩
    rw [checklist]
    apply List.mem_append.mpr
    right; apply List.mem_append.mpr; right
    refine List.mem_flatMap.mpr ⟨p,pk,?_⟩
    apply List.mem_append.mpr; left; simp
  | and p q h k | or p q h k | imp p q h k | bi p q h k =>
    obtain ⟨i,pi⟩ := h
    obtain ⟨j,qj⟩ := k
    refine ⟨max i j + 1,?_⟩
    rw [checklist]
    apply List.mem_append.mpr
    right; apply List.mem_append.mpr; right
    refine List.mem_flatMap.mpr ⟨p,checklist_later pi (Nat.le_max_left i j),?_⟩
    apply List.mem_append.mpr; right
    refine List.mem_flatMap.mpr ⟨q,checklist_later qj (Nat.le_max_right i j),?_⟩
    simp

/-- In D, witnesses for p with parameters from A can be found in B.
This statement does not say p is true in B. -/
def WitnessBound (m : Rel V) (D A B : V) (p : Form) :=
  ∀ σ : Nat → V, (∀ i, m (σ i) A) →
    (∃ y, m y D ∧ Sat m D (push y σ) p) → ∃ y, m y B ∧ Sat m D (push y σ) p

theorem WitnessBound.weaken {p : Form} (w : WitnessBound m D A B p)
    (inc : SetImage.Sub m B C) : WitnessBound m D A C p := by
  intro σ valid h
  obtain ⟨x,xb,sat⟩ := w σ valid h
  exact ⟨x,inc _ xb,sat⟩

theorem tarski_vaught (wf : WellFounded m) (sub : SetImage.Sub m A D)
    (tv : ∀ p, WitnessBound m D A A p) : Elementary m A D id := by
  refine ⟨sub,fun p σ valid => ?_⟩
  change Sat m A σ p ↔ Sat m D σ p
  induction p generalizing σ with
  | mem => rfl
  | eq => rfl
  | and p q h k => exact and_congr (h _ valid) (k _ valid)
  | or p q h k => exact or_congr (h _ valid) (k _ valid)
  | imp p q h k => exact imp_congr (h _ valid) (k _ valid)
  | bi p q h k => exact iff_congr (h _ valid) (k _ valid)
  | ex p h | all p h =>
    have go (x : V) (xa : m x A) :
        Sat m A (push x σ) p ↔ Sat m D (push x σ) p := by
      apply h
      intro i; cases i with
      | zero => exact xa
      | succ k => exact valid k
    first
    | change (∃ x, m x A ∧ Sat m A (push x σ) p) ↔ _
      constructor
      · rintro ⟨x,xa,xp⟩
        exact ⟨x,sub _ xa,(go _ xa).mp xp⟩
      · intro t
        obtain ⟨x,xa,xp⟩ := tv p σ valid t
        exact ⟨x,xa,(go _ xa).mpr xp⟩
    | constructor
      · intro h x xd
        apply Classical.byContradiction
        intro no
        obtain ⟨z,za,zbad⟩ := tv (.imp p (.mem 0 0)) σ valid
          ⟨x,xd,fun yes => False.elim (no yes)⟩
        exact no_self wf z (zbad ((go _ za).mp (h _ za)))
      · intro h x xa
        exact (go _ xa).mpr (h _ (sub _ xa))

/-- Actual source premise for one step: parameters are in Aₙ and
the witness bound is available in Aₙ₊₁ for formulas already listed. -/
def Exhausts (m : Rel V) (D : V) (U : Nat → V) :=
  ∀ n p, p ∈ checklist n → WitnessBound m D (U n) (U (n+1)) p

variable {U : Nat → V}

theorem by_stage (up : ∀ n, SetImage.Sub m (U n) (U (n+1))) {i j : Nat}
    (h : i ≤ j) : SetImage.Sub m (U i) (U j) := by
  induction h with
  | refl => exact incl _
  | step _ ih => exact incl_trans ih (up _)

theorem finite_support (up : ∀ n, SetImage.Sub m (U n) (U (n+1)))
    (cover : ∀ x, m x A ↔ ∃ n, m x (U n)) (σ : Nat → V)
    (valid : ∀ i, m (σ i) A) (k : Nat) :
    ∃ n, ∀ i, i ≤ k → m (σ i) (U n) := by
  induction k with
  | zero =>
    obtain ⟨n,h⟩ := (cover _).mp (valid 0)
    exact ⟨n,fun i hi => by rw [show i=0 by omega]; exact h⟩
  | succ k ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨j,hj⟩ := (cover _).mp (valid (k+1))
    refine ⟨max n j,fun i hi => ?_⟩
    by_cases a : i≤k
    · exact by_stage up (Nat.le_max_left _ _) _ (h i a)
    · rw [show i=k+1 by omega]
      exact by_stage up (Nat.le_max_right _ _) _ hj

/-- The assignment may have infinite range. Restrict only the finite
slots inspected by p and fill all unused positions with a low value. -/
theorem union_elementary (wf : WellFounded m) (sub : SetImage.Sub m A D)
    (up : ∀ n, SetImage.Sub m (U n) (U (n+1)))
    (cover : ∀ x, m x A ↔ ∃ n, m x (U n)) (run : Exhausts m D U) :
    Elementary m A D id := by
  apply tarski_vaught wf sub
  intro p σ valid h
  obtain ⟨i,low⟩ := finite_support up cover σ valid (arity p)
  obtain ⟨j,t⟩ := checklist_covers p
  let τ := fun k => if k ≤ arity p then σ k else σ 0
  have ready (k : Nat) : m (τ k) (U (max i j)) := by
    apply by_stage up (Nat.le_max_left i j)
    unfold τ; split
    · exact low _ (by assumption)
    · exact low _ (Nat.zero_le _)
  have same (x : V) : Sat m D (push x σ) p ↔ Sat m D (push x τ) p := by
    apply sat_congr
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change σ k=τ k
      exact (ite_eq_left (show k ≤ arity p by omega)).symm
  obtain ⟨x,xd,xp⟩ := h
  obtain ⟨y,yl,yp⟩ := run (max i j) p (checklist_later t (Nat.le_max_right i j))
    τ ready ⟨x,xd,(same x).mp xp⟩
  exact ⟨y,(cover _).mpr ⟨_,yl⟩,(same y).mpr yp⟩

#print axioms checklist_covers
#print axioms tarski_vaught
#print axioms union_elementary

end LaverCopy.Traces

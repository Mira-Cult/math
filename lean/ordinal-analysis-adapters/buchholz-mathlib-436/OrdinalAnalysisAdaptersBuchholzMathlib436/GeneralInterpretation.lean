import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralLaws
import OrdinalAnalysisAdaptersBuchholzMathlib436.IndexedFixedpoint
set_option autoImplicit false
namespace ClassicalBuchholz.Generalized
open Ordinal Order
open scoped Ordinal
open ClassicalBuchholz.Indexed hiding Principal
variable {κ : Ord} [Countable (Index κ)]
set_option linter.unusedSectionVars false
noncomputable def value : Term (Index κ) → Ord
  | .zero => 0
  | .cons i a t => psi i (value a)+value t

noncomputable def values : Term (Index κ) → List Ord
  | .zero => []
  | .cons i a t => psi i (value a)::values t

theorem value_word (t : Term (Index κ)) : wordValue (values t)=value t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [values,value,it]

/-- Semantic conditions use only the eligible ordinary ψ application and
nonincreasing principal values; they do not use syntactic comparison. -/
def SemNormal : Term (Index κ) → Prop
  | .zero => True
  | .cons i a t => SemNormal a ∧ SemNormal t ∧
      value a∈C (value a) i ∧
      ∀ p∈values t, p≤psi i (value a)

theorem sem_word {t : Term (Index κ)} (h : SemNormal t) : NormalWord (values t) := by
  induction t with
  | zero => exact ⟨List.Pairwise.nil,by simp [values]⟩
  | cons i a t ia it =>
    exact normal_cons (psi_principal i (value a)) (it h.2.1) h.2.2.2

theorem sem_nonzero {i : Index κ} {a t : Term (Index κ)} (h : SemNormal (.cons i a t)) :
    0<value (.cons i a t) := by
  rw [←value_word]
  exact normal_nonzero (sem_word h)

theorem semantic_lt {a b : Term (Index κ)} (ha : SemNormal a) (hb : SemNormal b)
    (h : LT a b) : value a<value b := by
  induction h with
  | zero => exact sem_nonzero hb
  | @index i j a b t u hij =>
    have hp : psi i (value a)<psi j (value b) :=
      (psi_lt_next i (value a)).trans_le
        ((next_le_marker hij).trans (marker_le_psi j (value b)))
    rw [←value_word (.cons i a t),←value_word (.cons j b u)]
    exact (normal_head_lt (sem_word ha) (psi_principal _ _) hp).trans_le
      (component_le_value (show psi j (value b)∈values (.cons j b u) by simp [values]))
  | @arg i a b t u hab ih =>
    have hp := psi_strict (ih ha.1 hb.1) ha.2.2.1
    rw [←value_word (.cons i a t),←value_word (.cons i b u)]
    exact (normal_head_lt (sem_word ha) (psi_principal _ _) hp).trans_le
      (component_le_value (show psi i (value b)∈values (.cons i b u) by simp [values]))
  | @tail i a t u htu ih =>
    exact (isNormal_add_right (psi i (value a))).strictMono (ih ha.2.1 hb.2.1)

theorem semantic_lt_iff {a b : Term (Index κ)} (ha : SemNormal a) (hb : SemNormal b) :
    LT a b ↔ value a<value b := by
  constructor
  · exact semantic_lt ha hb
  · intro h
    rcases trichotomy a b with ht|eq|ht
    · exact ht
    · subst b; exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (semantic_lt hb ha ht))

theorem semantic_inj {a b : Term (Index κ)} (ha : SemNormal a) (hb : SemNormal b)
    (h : value a=value b) : a=b := by
  rcases trichotomy a b with ht|eq|ht
  · exact False.elim ((semantic_lt ha hb ht).ne h)
  · exact eq
  · exact False.elim ((semantic_lt hb ha ht).ne h.symm)

theorem C_cons_iff {v : Index κ} {a p : Ord} {l : List Ord}
    (hn : NormalWord (p::l)) :
    wordValue (p::l)∈C a v ↔ p∈C a v ∧ wordValue l∈C a v := by
  constructor
  · intro h
    have h' := C_components hn h
    exact ⟨h' _ (by simp),C_word (normal_tail hn) (fun x hx => h' _ (List.mem_cons_of_mem _ hx))⟩
  · rintro ⟨hp,hl⟩
    apply C_word hn
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    · exact C_components (normal_tail hn) hl _ hx

theorem C_value_iff {t : Term (Index κ)} (h : SemNormal t) (v : Index κ) (a : Ord) :
    value t∈C a v ↔ ∀ u∈G v t, value u<a := by
  induction t with
  | zero => exact ⟨fun _ => by simp [G],fun _ => C_base (markerFull_pos _)⟩
  | cons i t r it ir =>
    have hh := (C_cons_iff (sem_word h) : wordValue (values (.cons i t r))∈C a v ↔ _)
    change wordValue (psi i (value t)::values r)∈C a v ↔
      psi i (value t)∈C a v ∧ wordValue (values r)∈C a v at hh
    simp only [wordValue_cons,value_word] at hh
    change psi i (value t)+value r∈C a v ↔ _
    rw [hh,psi_mem_iff h.2.2.1,it h.1,ir h.2.1]
    by_cases hi : i < v
    · simp [G,hi]
    · simp [G,hi,List.mem_append,List.mem_cons]
      constructor
      · rintro ⟨⟨ht,hG⟩,hr⟩
        refine ⟨ht,?_⟩
        intro u hu
        rcases hu with h|h
        · exact hG _ h
        · exact hr _ h
      · rintro ⟨ht,h⟩
        exact ⟨⟨ht,fun u hu => h _ (Or.inl hu)⟩,
          fun u hu => h _ (Or.inr hu)⟩

theorem semantic_G {t : Term (Index κ)} (h : SemNormal t) (v : Index κ)
    {u : Term (Index κ)} (hu : u∈G v t) : SemNormal u := by
  induction t with
  | zero => simp [G] at hu
  | cons i a t ia it =>
    simp only [G,List.mem_append] at hu
    rcases hu with ha|ht
    · by_cases hi : i < v
      · simp [hi] at ha
      · simp [hi] at ha
        rcases ha with rfl|ha
        · exact h.1
        · exact ia h.1 ha
    · exact it h.2.1 ht

theorem semantic_of_legal {t : Term (Index κ)} (hl : Legal t)  :
    SemNormal t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have ha := ia hl.1
    have ht := it hl.2.1
    refine ⟨ha,ht,?_,?_⟩
    · apply (C_value_iff ha i (value a)).2
      intro u hu
      exact semantic_lt (semantic_G ha i hu) ha (hl.2.2.1 _ hu)
    · cases t with
      | zero => simp [values]
      | cons j b t =>
        have hhead : psi j (value b)≤psi i (value a) := by
          rcases hl.2.2.2 with hj|⟨he,hlt|he'⟩
          · exact ((psi_lt_next j (value b)).trans_le
              ((next_le_marker hj).trans (marker_le_psi i (value a)))).le
          · subst j
            exact psi_mono (semantic_lt ht.1 ha hlt).le i
          · subst j; subst b; exact le_rfl
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hhead
        · exact (ht.2.2.2 _ hp).trans hhead

theorem legal_of_semantic {t : Term (Index κ)} (h : SemNormal t) :
    Legal t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have ha := ia h.1
    have ht := it h.2.1
    refine ⟨ha,ht,?_,?_⟩
    · intro u hu
      exact (semantic_lt_iff (semantic_G h.1 i hu) h.1).2
        ((C_value_iff h.1 i (value a)).1 h.2.2.1 _ hu)
    · cases t with
      | zero => trivial
      | cons j b t =>
        have hh := h.2.2.2 (psi j (value b)) (by simp [values])
        have hj : j ≤ i := by
          by_contra! ht
          have hp := (psi_lt_next i (value a)).trans_le
            ((next_le_marker ht).trans (marker_le_psi j (value b)))
          exact hp.not_ge hh
        by_cases hj' : j < i
        · exact Or.inl hj'
        · have he : j=i := le_antisymm hj (le_of_not_gt hj')
          subst j
          right
          refine ⟨rfl,?_⟩
          rcases trichotomy b a with hl|eq|hg
          · exact Or.inl hl
          · exact Or.inr eq
          · exact False.elim ((psi_strict (semantic_lt h.1 h.2.1.1 hg) h.2.2.1).not_ge hh)

theorem semantic_iff (t : Term (Index κ)) :
    SemNormal t ↔ Legal t :=
  ⟨legal_of_semantic,semantic_of_legal⟩


#print axioms semantic_lt_iff
#print axioms C_value_iff
#print axioms semantic_iff
end ClassicalBuchholz.Generalized

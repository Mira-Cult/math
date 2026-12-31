import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryPsiLaws
import ParameterFreeReaders.BuchholzFiniteUnion

/-! Exact interpretation of the existing finite-index Buchholz words into
the independently defined ordinary ordinal ψ functions. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order
open scoped Ordinal
open ParameterFreeReaders.Buchholz

noncomputable def value (m : Nat) : Term → Ord
  | .zero => 0
  | .cons i a t => psi m i (value m a)+value m t

noncomputable def values (m : Nat) : Term → List Ord
  | .zero => []
  | .cons i a t => psi m i (value m a)::values m t

theorem value_word (m : Nat) (t : Term) : wordValue (values m t)=value m t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [values,value,it]

/-- Semantic conditions use only the eligible ordinary ψ application and
nonincreasing principal values; they do not use syntactic comparison. -/
def SemNormal (m : Nat) : Term → Prop
  | .zero => True
  | .cons i a t => i ≤ m ∧ SemNormal m a ∧ SemNormal m t ∧
      value m a∈C m (value m a) i ∧
      ∀ p∈values m t, p≤psi m i (value m a)

theorem sem_word {m : Nat} {t : Term} (h : SemNormal m t) : NormalWord (values m t) := by
  induction t with
  | zero => exact ⟨List.Pairwise.nil,by simp [values]⟩
  | cons i a t ia it =>
    exact normal_cons (psi_principal m i (value m a)) (it h.2.2.1) h.2.2.2.2

theorem sem_nonzero {m i : Nat} {a t : Term} (h : SemNormal m (.cons i a t)) :
    0<value m (.cons i a t) := by
  rw [←value_word]
  exact normal_nonzero (sem_word h)

theorem semantic_lt {m : Nat} {a b : Term} (ha : SemNormal m a) (hb : SemNormal m b)
    (h : LT a b) : value m a<value m b := by
  induction h with
  | zero => exact sem_nonzero hb
  | @index i j a b t u hij =>
    have hp : psi m i (value m a)<psi m j (value m b) :=
      (psi_lt_marker m i (value m a)).trans_le
        ((marker_mono (show i+1≤j by omega)).trans (marker_le_psi m j (value m b)))
    rw [←value_word m (.cons i a t),←value_word m (.cons j b u)]
    exact (normal_head_lt (sem_word ha) (psi_principal _ _ _) hp).trans_le
      (component_le_value (show psi m j (value m b)∈values m (.cons j b u) by simp [values]))
  | @arg i a b t u hab ih =>
    have hp := psi_strict ha.1 (ih ha.2.1 hb.2.1) ha.2.2.2.1
    rw [←value_word m (.cons i a t),←value_word m (.cons i b u)]
    exact (normal_head_lt (sem_word ha) (psi_principal _ _ _) hp).trans_le
      (component_le_value (show psi m i (value m b)∈values m (.cons i b u) by simp [values]))
  | @tail i a t u htu ih =>
    exact (isNormal_add_right (psi m i (value m a))).strictMono (ih ha.2.2.1 hb.2.2.1)

theorem semantic_lt_iff {m : Nat} {a b : Term} (ha : SemNormal m a) (hb : SemNormal m b) :
    LT a b ↔ value m a<value m b := by
  constructor
  · exact semantic_lt ha hb
  · intro h
    rcases trichotomy a b with ht|eq|ht
    · exact ht
    · subst b; exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (semantic_lt hb ha ht))

theorem semantic_inj {m : Nat} {a b : Term} (ha : SemNormal m a) (hb : SemNormal m b)
    (h : value m a=value m b) : a=b := by
  rcases trichotomy a b with ht|eq|ht
  · exact False.elim ((semantic_lt ha hb ht).ne h)
  · exact eq
  · exact False.elim ((semantic_lt hb ha ht).ne h.symm)

theorem C_cons_iff {m v : Nat} {a p : Ord} {l : List Ord}
    (hn : NormalWord (p::l)) :
    wordValue (p::l)∈C m a v ↔ p∈C m a v ∧ wordValue l∈C m a v := by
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

theorem C_value_iff {m : Nat} {t : Term} (h : SemNormal m t) (v : Nat) (a : Ord) :
    value m t∈C m a v ↔ ∀ u∈G v t, value m u<a := by
  induction t with
  | zero => exact ⟨fun _ => by simp [G],fun _ => C_zero _ _ _⟩
  | cons i t r it ir =>
    have hh := (C_cons_iff (sem_word h) : wordValue (values m (.cons i t r))∈C m a v ↔ _)
    change wordValue (psi m i (value m t)::values m r)∈C m a v ↔
      psi m i (value m t)∈C m a v ∧ wordValue (values m r)∈C m a v at hh
    simp only [wordValue_cons,value_word] at hh
    change psi m i (value m t)+value m r∈C m a v ↔ _
    rw [hh,psi_mem_iff h.1 h.2.2.2.1,it h.2.1,ir h.2.2.1]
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

theorem semantic_G {m : Nat} {t : Term} (h : SemNormal m t) (v : Nat)
    {u : Term} (hu : u∈G v t) : SemNormal m u := by
  induction t with
  | zero => simp [G] at hu
  | cons i a t ia it =>
    simp only [G,List.mem_append] at hu
    rcases hu with ha|ht
    · by_cases hi : i < v
      · simp [hi] at ha
      · simp [hi] at ha
        rcases ha with rfl|ha
        · exact h.2.1
        · exact ia h.2.1 ha
    · exact it h.2.2.1 ht

theorem semantic_of_legal {m : Nat} {t : Term} (hl : Legal t) (hb : Bounded m t) :
    SemNormal m t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have ha := ia hl.1 hb.2.1
    have ht := it hl.2.1 hb.2.2
    refine ⟨hb.1,ha,ht,?_,?_⟩
    · apply (C_value_iff ha i (value m a)).2
      intro u hu
      exact semantic_lt (semantic_G ha i hu) ha (hl.2.2.1 _ hu)
    · cases t with
      | zero => simp [values]
      | cons j b t =>
        have hhead : psi m j (value m b)≤psi m i (value m a) := by
          rcases hl.2.2.2 with hj|⟨he,hlt|he'⟩
          · exact ((psi_lt_marker m j (value m b)).trans_le
              ((marker_mono (show j+1 ≤ i by omega)).trans (marker_le_psi m i (value m a)))).le
          · subst j
            exact psi_mono (semantic_lt ht.2.1 ha hlt).le
          · subst j; subst b; exact le_rfl
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hhead
        · exact (ht.2.2.2.2 _ hp).trans hhead

theorem legal_of_semantic {m : Nat} {t : Term} (h : SemNormal m t) :
    Legal t ∧ Bounded m t := by
  induction t with
  | zero => exact ⟨trivial,trivial⟩
  | cons i a t ia it =>
    have ha := ia h.2.1
    have ht := it h.2.2.1
    refine ⟨⟨ha.1,ht.1,?_,?_⟩,h.1,ha.2,ht.2⟩
    · intro u hu
      exact (semantic_lt_iff (semantic_G h.2.1 i hu) h.2.1).2
        ((C_value_iff h.2.1 i (value m a)).1 h.2.2.2.1 _ hu)
    · cases t with
      | zero => trivial
      | cons j b t =>
        have hh := h.2.2.2.2 (psi m j (value m b)) (by simp [values])
        have hj : j ≤ i := by
          by_contra! ht
          have hp := (psi_lt_marker m i (value m a)).trans_le
            ((marker_mono (show i+1≤j by omega)).trans (marker_le_psi m j (value m b)))
          exact hp.not_ge hh
        by_cases hj' : j < i
        · exact Or.inl hj'
        · have he : j=i := by omega
          subst j
          right
          refine ⟨rfl,?_⟩
          rcases trichotomy b a with hl|eq|hg
          · exact Or.inl hl
          · exact Or.inr eq
          · exact False.elim ((psi_strict h.1 (semantic_lt h.2.1 h.2.2.1.2.1 hg) h.2.2.2.1).not_ge hh)

theorem semantic_iff (m : Nat) (t : Term) :
    SemNormal m t ↔ Legal t ∧ Bounded m t :=
  ⟨legal_of_semantic,fun h => semantic_of_legal h.1 h.2⟩

#print axioms semantic_lt_iff
#print axioms C_value_iff
#print axioms semantic_iff
end ClassicalBuchholz

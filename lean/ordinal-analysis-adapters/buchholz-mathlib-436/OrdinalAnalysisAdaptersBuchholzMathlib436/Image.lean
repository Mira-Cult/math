import OrdinalAnalysisAdaptersBuchholzMathlib436.TermInterpretation

/-! Completeness of the ordinal-term interpretation for the independently
generated C₀ closure, by induction on actual finite closure stages. -/
set_option autoImplicit false
namespace ClassicalBuchholz
open Ordinal Order
open scoped Ordinal
open ParameterFreeReaders.Buchholz

theorem values_nil {m : Nat} {t : Term} (h : values m t=[]) : t=.zero := by
  cases t with
  | zero => rfl
  | cons i a t => cases h

theorem principal_term_shape {m : Nat} {t : Term} (ht : SemNormal m t)
    (h : Principal (value m t)) : ∃ i a, t=.cons i a .zero := by
  cases t with
  | zero => exact False.elim (lt_irrefl _ h.1)
  | cons i a t =>
    have hh := principal_word_unique h (sem_word ht) (value_word _ _)
    change psi m i (value m a)::values m t=[value m (.cons i a t)] at hh
    have eq := values_nil (List.cons.inj hh).2
    exact ⟨i,a,by rw [eq]⟩

/-- A decreasing ordinal word of represented principals has one
represented term, using the original cons syntax and actual semantic
legality of its arguments. -/
theorem represent_word {m : Nat} {l : List Ord} (hn : NormalWord l)
    (h : ∀ p∈l, ∃ t : Term, SemNormal m t ∧ value m t=p) :
    ∃ t : Term, SemNormal m t ∧ values m t=l := by
  induction l with
  | nil => exact ⟨.zero,trivial,rfl⟩
  | cons p l ih =>
    obtain ⟨a,ha,he⟩ := h p (by simp)
    have hap : Principal (value m a) := he ▸ normal_head hn
    obtain ⟨i,b,rfl⟩ := principal_term_shape ha hap
    have hval : psi m i (value m b)=p := by simpa [value] using he
    obtain ⟨t,ht,hv⟩ := ih (normal_tail hn) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨.cons i b t,⟨ha.1,ha.2.1,ht,ha.2.2.2.1,?_⟩,?_⟩
    · rw [hv,hval]
      exact normal_head_bound hn
    · simp [values,hval,hv]

theorem C0_image {m : Nat} {a y : Ord} (hy : y∈C m a 0) :
    ∃ t : Term, SemNormal m t ∧ value m t=y := by
  obtain ⟨n,hn⟩ := mem_C_iff.mp hy
  clear hy
  induction n generalizing y with
  | zero =>
    change y<marker 0 at hn
    simp only [marker,ite_true] at hn
    exact ⟨.zero,trivial,(lt_one_iff.mp hn).symm⟩
  | succ n ih =>
    rcases hn with (h|⟨l,hl,rfl⟩)|⟨x,u,hx,hu,he,rfl⟩
    · exact ih h
    · obtain ⟨t,ht,he⟩ := represent_word (m:=m) hl (fun p hp => by
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
        exact ih q.property)
      refine ⟨t,ht,?_⟩
      rw [←value_word,he]
    · obtain ⟨t,ht,hv⟩ := ih x.property
      refine ⟨.cons u t .zero,⟨hu,ht,trivial,?_,by simp [values]⟩,?_⟩
      · rw [hv]; exact he
      · simp [value,hv,psi]

#print axioms represent_word
#print axioms C0_image
end ClassicalBuchholz

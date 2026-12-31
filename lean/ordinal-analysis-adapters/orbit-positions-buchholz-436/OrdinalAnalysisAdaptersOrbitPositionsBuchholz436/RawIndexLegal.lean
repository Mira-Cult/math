import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawIndexInterpretation
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralImage
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeRules
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTop
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz Indexed
open Ordinal
noncomputable section
variable {I : Index} {κ : Ord} (A : OrdinalTags I κ)

theorem ordinal_generators (i : Nat) (hi : I.valid i=true)
    (t : RawTerm) (ht : rawLabels I t) :
    (generators I i t).map (ordinalTerm A)=Indexed.G (label A i) (ordinalTerm A t) := by
  induction t with
  | zero=>rfl
  | cons j a t ia it =>
    have eq := label_before A ht.1 hi
    by_cases h : I.before j i=true
    · have h' := eq.mp h
      simp [generators,ordinalTerm,Indexed.G,h,h',it ht.2.2]
    · have h' := mt eq.mpr h
      simp [generators,ordinalTerm,Indexed.G,h,h',ia ht.2.1,it ht.2.2]

theorem generator_valid (i : Nat) (t : RawTerm) (ht : rawLabels I t) :
    ∀ g∈generators I i t, rawLabels I g := by
  induction t with
  | zero=>simp [generators]
  | cons j a t ia it =>
    intro g hg
    rw [generators] at hg
    rcases List.mem_append.mp hg with h|h
    · split at h
      · simp at h
      · rcases List.mem_cons.mp h with rfl|h
        · exact ht.2.1
        · exact ia ht.2.1 g h
    · exact it ht.2.2 g h

theorem ordinal_headOK (i : Nat) (a t : RawTerm) (hi : I.valid i=true)
    (ha : rawLabels I a) (ht : rawLabels I t) :
    headOK I i a t=true ↔ Indexed.headLE (label A i) (ordinalTerm A a) (ordinalTerm A t) := by
  cases t with
  | zero=>simp [headOK,ordinalTerm,Indexed.headLE]
  | cons j b u =>
    simp only [headOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',ordinalTerm,Indexed.headLE]
    rw [label_before A ht.1 hi,label_eq A ht.1 hi]
    have h := ordinal_before A a b ha ht.2.1
    have eq := ordinal_eq A a b ha ht.2.1
    constructor
    · rintro (h|⟨hj,hb⟩)
      · exact Or.inl h
      · right
        refine ⟨hj,?_⟩
        rcases Indexed.trichotomy (ordinalTerm A b) (ordinalTerm A a) with lt|eq|lt
        · exact Or.inl lt
        · exact Or.inr eq
        · exact False.elim (Bool.false_ne_true (hb ▸ h.mpr lt))
    · rintro (h'|⟨hj,hb⟩)
      · exact Or.inl h'
      · right
        refine ⟨hj,?_⟩
        cases e : rawBefore I a b
        · rfl
        · exfalso
          have l := h.mp e
          rcases hb with l'|eq'
          · exact Indexed.irrefl _ (Indexed.trans l l')
          · exact Indexed.irrefl _ (eq' ▸ l)

theorem ordinal_legal (t : RawTerm) (h : rawLabels I t) :
    rawLegal I t=true ↔ Indexed.Legal (ordinalTerm A t) := by
  induction t with
  | zero=>simp [rawLegal,ordinalTerm,Indexed.Legal]
  | cons i a t ia it =>
    simp only [rawLegal,h.1,Bool.true_and,Bool.and_eq_true,List.all_eq_true,ordinalTerm,Indexed.Legal,Indexed.O]
    rw [ia h.2.1,it h.2.2,ordinal_headOK A i a t h.1 h.2.1 h.2.2]
    have z : (∀ g∈generators I i a, rawBefore I g a=true) ↔
        ∀ g∈Indexed.G (label A i) (ordinalTerm A a), Indexed.LT g (ordinalTerm A a) := by
      rw [←ordinal_generators A i h.1 a h.2.1]
      constructor
      · intro P g hg
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
        exact (ordinal_before A u a (generator_valid i a h.2.1 u hu) h.2.1).mp (P u hu)
      · intro P g hg
        exact (ordinal_before A g a (generator_valid i a h.2.1 g hg) h.2.1).mpr
          (P _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
    rw [z]
    tauto

#print axioms ordinal_legal
#print axioms ordinal_before
end
end NativeLongAsk.OrderSemantic.OrbitPosition

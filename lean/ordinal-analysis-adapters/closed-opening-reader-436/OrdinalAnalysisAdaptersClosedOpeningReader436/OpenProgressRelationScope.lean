import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRelation
import L2Logic.Pi11AccessibilityPR
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource
open L2Logic.Arithmetized

theorem varsScope (k : Nat) (n : Nat) (h : n∈(vars k).flatMap NTerm.free) : n<k := by
  obtain ⟨t,ht,hn⟩ := List.mem_flatMap.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  simp [NTerm.free] at hn
  omega

theorem relationCodeLower (sets : Nat→Formula) {k i : Nat} (r : Relation k)
    (h : ∀ X∈r.setNames,(sets X).lower i) : (relationCode sets r).lower i := by
  induction r with
  | check => trivial
  | mem X p => exact ⟨True.intro,h X (by simp [Relation.setNames])⟩
  | imp a b ia ib =>
    exact ⟨(Formula.lower_neg _ _).2 (ia (fun X hx=>h X (List.mem_append_left _ hx))),
      ib (fun X hx=>h X (List.mem_append_right _ hx))⟩
  | neg a ia => exact (Formula.lower_neg _ _).2 (ia h)
  | all a ia => exact ia h

theorem relationCodeScope (sets : Nat→Formula) {k : Nat} (r : Relation k)
    (h : ∀ X∈r.setNames,∀ n∈(sets X).free,n=0) :
    ∀ n∈(relationCode sets r).free,n<k := by
  induction r with
  | check p =>
    intro n hn
    exact varsScope _ _ (by simpa [relationCode,graphAtom,Formula.free,NTerm.free] using hn)
  | mem X p =>
    intro n hn
    have hn := mem_bindFree.mp hn
    rcases List.mem_append.mp hn with hg|hs
    · simp [graphBody,graphAtom,Formula.free,NTerm.free] at hg
      obtain ⟨t,ht,hn⟩ := hg
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
      simp [NTerm.rename] at hn
      omega
    · have := h X (by simp [Relation.setNames]) _ hs
      omega
  | imp a b ia ib =>
    intro n hn
    rcases List.mem_append.mp hn with ha|hb
    · exact ia (fun X hx=>h X (List.mem_append_left _ hx)) n (by simpa only [Formula.free_neg] using ha)
    · exact ib (fun X hx=>h X (List.mem_append_right _ hx)) n hb
  | neg a ia =>
    intro n hn
    exact ia h n (by simpa only [relationCode,Formula.free_neg] using hn)
  | all a ia =>
    intro n hn
    have he := ia h (n+1) (mem_bindFree.mp hn)
    omega

#print axioms relationCodeLower
#print axioms relationCodeScope
end ParameterFreeReaders.Buchholz.ID.OpenProgress

import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSaturation
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth)
open Classical

theorem hasConj (A D : Formula) : s.Has (.conj A D) ↔ s.Has A∧s.Has D := by
  constructor
  · intro h
    constructor
    · by_contra e
      have n := (s.hasNeg A).mpr e
      let d := UniformInitial.disj (B:=B) (truth:=truth) (Γ:=[A]) A.neg D.neg false
        (UniformInitial.identity A.neg |>.weaken (by
          intro p hp
          simpa [Formula.neg_neg] using hp))
      apply s.hasNegatedSequent _ d
      intro p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with e|e
      · subst p
        simpa [Formula.neg,Formula.neg_neg] using h
      · subst p; exact n
    · by_contra e
      have n := (s.hasNeg D).mpr e
      let d := UniformInitial.disj (B:=B) (truth:=truth) (Γ:=[D]) A.neg D.neg true
        (UniformInitial.identity D.neg |>.weaken (by
          intro p hp
          simpa [Formula.neg_neg] using hp))
      apply s.hasNegatedSequent _ d
      intro p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with e|e
      · subst p
        simpa [Formula.neg,Formula.neg_neg] using h
      · subst p; exact n
  · rintro ⟨a,d⟩
    by_contra h
    have n := (s.hasNeg (.conj A D)).mpr h
    let da : UniformInitial B truth (A::[A.neg,D.neg]) := (UniformInitial.identity A).weaken (by
      intro p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp ⊢
      rcases hp with h|h
      · exact .inl h
      · exact .inr (.inl h))
    let dd : UniformInitial B truth (D::[A.neg,D.neg]) := (UniformInitial.identity D).weaken (by
      intro p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp ⊢
      rcases hp with h|h
      · exact .inl h
      · exact .inr (.inr h))
    apply s.hasNegatedSequent _ (UniformInitial.conj A D da dd)
    intro p hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with h|h|h
    · subst p;exact n
    · subst p;simpa [Formula.neg_neg] using a
    · subst p;simpa [Formula.neg_neg] using d

theorem hasDisj (A D : Formula) : s.Has (.disj A D) ↔ s.Has A∨s.Has D := by
  have h := s.hasConj A.neg D.neg
  have e : s.Has (.conj A.neg D.neg) ↔ ¬s.Has (.disj A D) :=
    s.hasNeg (.disj A D)
  rw [e,s.hasNeg A,s.hasNeg D] at h
  tauto

theorem hasExIff (A : Formula) : s.Has (.ex A) ↔ ∃ t : NTerm,s.Has (A.at t) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩:=s.hasEx h
    exact ⟨.var i,hi⟩
  · rintro ⟨t,ht⟩
    by_contra h
    have n := (s.hasNeg (.ex A)).mpr h
    let d := UniformInitial.ex A t (Γ:=[(A.at t).neg])
      (UniformInitial.identity (B:=B) (truth:=truth) (A.at t))
    apply s.hasNegatedSequent _ d
    intro p hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with e|e
    · subst p;exact n
    · subst p;simpa [Formula.neg_neg] using ht

theorem hasAllIff (A : Formula) : s.Has (.all A) ↔ ∀ t : NTerm,s.Has (A.at t) := by
  constructor
  · intro h t
    by_contra e
    have n := (s.hasNeg (A.at t)).mpr e
    have hn : s.Has (A.neg.at t) := by simpa [Formula.at,Formula.neg_subst] using n
    have hex := (s.hasExIff A.neg).mpr ⟨t,hn⟩
    exact s.hasClash h hex
  · intro h
    by_contra e
    have n := (s.hasNeg (.all A)).mpr e
    obtain ⟨t,ht⟩:=(s.hasExIff A.neg).mp n
    apply s.hasClash (h t)
    simpa [Formula.at,Formula.neg_subst] using ht

#print axioms hasAllIff
#print axioms hasConj
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed

import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressFresh
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace UniformHenkin
variable {V : Type} (B : Bank) (truth : V→Nat→List Nat→Bool)
abbrev Cons (Γ : Sequent) : Prop := ¬Nonempty (UniformInitial B truth (Γ.map Formula.neg))
variable {B truth}
theorem consSub {Γ Δ : Sequent} (h : Cons B truth Δ) (s : Γ.Sub Δ) : Cons B truth Γ :=
  fun ⟨p⟩=>h ⟨p.weaken (Sequent.map_sub Γ Δ Formula.neg s)⟩

theorem consNeg {Γ : Sequent} (h : Cons B truth Γ) (A : Formula)
    (n : ¬Cons B truth (A::Γ)) : Cons B truth (A.neg::Γ) := by
  classical
  obtain ⟨x⟩ := Classical.byContradiction (p:=Nonempty (UniformInitial B truth ((A::Γ).map Formula.neg))) n
  intro ⟨y⟩
  have x' : UniformInitial B truth (A.neg::Γ.map Formula.neg) := x
  have y' : UniformInitial B truth (A::Γ.map Formula.neg) := by simpa [Formula.neg_neg] using y
  exact h ⟨UniformInitial.cut A y' x'⟩

theorem consWitness (v : V) (hB : B.scoped) {Γ : Sequent} (A : Formula)
    (h : Cons B truth Γ) (hm : Formula.ex A∈Γ)
    (i : Nat) (hi : ∀ f∈Γ,i∉f.free) :
    Cons B truth (A.at (.var i)::Γ) := by
  intro ⟨d⟩
  have d' : UniformInitial B truth (A.neg.at (.var i)::Γ.map Formula.neg) := by
    simpa [Formula.at,Formula.neg_subst] using d
  have hv : i∉(Formula.all A.neg).free := by
    change i∉(Formula.ex A).neg.free
    rw [Formula.free_neg]
    exact hi _ hm
  have hg : ∀ f∈Γ.map Formula.neg,i∉f.free := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    rw [Formula.free_neg]
    exact hi _ ha
  have q := UniformInitial.freshGeneralize v hB (Γ.map Formula.neg) A.neg i hv hg d'
  have q' : UniformInitial B truth ((Formula.ex A).neg::Γ.map Formula.neg) := q
  have z : UniformInitial B truth (Formula.ex A::Γ.map Formula.neg) :=
    (UniformInitial.identity (B:=B) (truth:=truth) (Formula.ex A)).weaken (by
      intro f hf
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf ⊢
      rcases hf with rfl|rfl
      · exact .inl rfl
      · exact .inr (List.mem_map.mpr ⟨_,hm,rfl⟩))
  exact h ⟨UniformInitial.cut (Formula.ex A) z q'⟩

def maxName : List Nat→Nat
  | []=>0
  | n::ns=>max n (maxName ns)
theorem leMaxName {n : Nat} {ns : List Nat} (h : n∈ns) : n≤maxName ns := by
  induction ns with
  | nil=>cases h
  | cons x xs ih=>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

def freshName (Γ : Sequent) : Nat := maxName (Γ.flatMap Formula.free)+1
theorem freshNameFresh (Γ : Sequent) (p : Formula) (h : p∈Γ) : freshName Γ∉p.free := by
  intro q
  have e := leMaxName (List.mem_flatMap.mpr ⟨p,h,q⟩)
  unfold freshName at e
  omega

#print axioms consWitness
end UniformHenkin
end ParameterFreeReaders.Buchholz.ID

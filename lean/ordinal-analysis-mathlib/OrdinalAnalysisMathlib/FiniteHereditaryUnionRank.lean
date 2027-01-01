import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Data.Finset.Lattice.Fold

/-! Rank of a finite union of hereditary subtrees. Branches may be
selected by a different live label at each node; heredity ensures
that a label cannot reappear after its first failure. This excludes
arbitrary unions of well-founded relations, which can cycle. -/
set_option autoImplicit false
set_option warningAsError true

namespace OrdinalAnalysis.FiniteHereditaryUnionRank
universe u

variable {A : Type u} {n : Nat}

def component (step : A → A → Prop) (live : Fin n → A → Prop) (i : Fin n) :
    A → A → Prop :=
  fun a b => step a b ∧ live i a

def union (step : A → A → Prop) (live : Fin n → A → Prop) : A → A → Prop :=
  fun a b => step a b ∧ ∃ i, live i a

variable (step : A → A → Prop) (live : Fin n → A → Prop)
variable (heredity : ∀ i a b, step a b → live i a → live i b)
variable (wf : ∀ i, WellFounded (component step live i))

noncomputable def componentRank (i : Fin n) (a : A) : Ordinal.{u} :=
  @WellFounded.rank A (component step live i) (wf i) a

noncomputable def maxRank (a : A) : Ordinal.{u} :=
  Finset.univ.sup (fun i : Fin n => componentRank step live wf i a)

theorem componentRank_le (i : Fin n) (a : A) :
    componentRank step live wf i a ≤ maxRank step live wf a :=
  Finset.le_sup (f:=fun i => componentRank step live wf i a) (Finset.mem_univ i)

include heredity in
theorem componentRank_dead (i : Fin n) (a : A) (h : ¬ live i a) :
    componentRank step live wf i a = 0 := by
  unfold componentRank
  rw [WellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro b
    exact False.elim (h (heredity i b.val a b.property.1 b.property.2))
  · exact bot_le

theorem componentRank_step (i : Fin n) {a b : A}
    (hs : step a b) (hl : live i a) :
    componentRank step live wf i a < componentRank step live wf i b :=
  @WellFounded.rank_lt_of_rel A a b (component step live i) (wf i) ⟨hs,hl⟩

include heredity in
theorem maxRank_step {a b : A} (h : union step live a b) :
    maxRank step live wf a < maxRank step live wf b := by
  obtain ⟨hs,i,hi⟩ := h
  have pp : ⊥ < maxRank step live wf b :=
    bot_le.trans_lt ((componentRank_step step live wf i hs hi).trans_le
      (componentRank_le step live wf i b))
  apply (Finset.sup_lt_iff pp).mpr
  intro j _
  by_cases hj : live j a
  · exact (componentRank_step step live wf j hs hj).trans_le
      (componentRank_le step live wf j b)
  · rw [componentRank_dead step live heredity wf j a hj]
    exact pp

include heredity wf in
theorem unionWF : WellFounded (union step live) :=
  Subrelation.wf (fun h => maxRank_step step live heredity wf h)
    (InvImage.wf (maxRank step live wf) Ordinal.lt_wf)

noncomputable def unionRank (a : A) : Ordinal.{u} :=
  @WellFounded.rank A (union step live) (unionWF step live heredity wf) a

theorem rank_exact (a : A) :
    unionRank step live heredity wf a = maxRank step live wf a := by
  let w := unionWF step live heredity wf
  have lower : ∀ a i, componentRank step live wf i a ≤ unionRank step live heredity wf a := by
    intro a
    induction a using w.induction with
    | h a ih =>
      intro i
      unfold componentRank
      rw [WellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro b
      have hu : union step live b.val a := ⟨b.property.1,i,b.property.2⟩
      have ht : Order.succ (unionRank step live heredity wf b.val) ≤
          unionRank step live heredity wf a := by
        unfold unionRank
        rw [@WellFounded.rank_eq A (union step live) w a]
        exact Ordinal.le_iSup _ (⟨b.val,hu⟩ : {x // union step live x a})
      exact (Order.succ_le_succ (ih b.val hu i)).trans ht
  apply le_antisymm
  · induction a using w.induction with
    | h a ih =>
      unfold unionRank
      rw [WellFounded.rank_eq]
      apply Ordinal.iSup_le
      intro b
      apply Order.succ_le_iff.mpr
      exact (ih b.val b.property).trans_lt
        (maxRank_step step live heredity wf b.property)
  · exact Finset.sup_le (fun i _ => lower a i)

end OrdinalAnalysis.FiniteHereditaryUnionRank

#print axioms OrdinalAnalysis.FiniteHereditaryUnionRank.unionWF
#print axioms OrdinalAnalysis.FiniteHereditaryUnionRank.rank_exact

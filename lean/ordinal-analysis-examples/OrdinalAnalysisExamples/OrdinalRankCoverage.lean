import Mathlib.SetTheory.Ordinal.Rank

/-! Bridge actual child-rank recurrence to ordinary ordinal-valued
labels using strict decrease and local child coverage. No executable
ranking function is inferred. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.OrdinalRank
open Ordinal

theorem rankExact {A : Type} {r : A → A → Prop} [w : WellFounded r]
    (label : A → Ordinal.{0}) (drops : ∀ {x y}, r x y → label x < label y)
    (cover : ∀ a d, d < label a → ∃ x, r x a ∧ d ≤ label x) :
    ∀ a, WellFounded.rank r a = label a := by
  intro a
  induction a using w.induction with
  | h a ih =>
    rw [WellFounded.rank_eq]
    apply le_antisymm
    · apply Ordinal.iSup_le
      rintro ⟨x,hx⟩
      rw [ih _ hx]
      exact (Order.succ_le_iff).mpr (drops hx)
    · apply le_of_not_gt
      intro hlt
      obtain ⟨x,hx,le⟩ := cover a _ hlt
      have lower := Ordinal.le_iSup (fun b : {b // r b a} => Order.succ (WellFounded.rank r b.val)) ⟨x,hx⟩
      rw [ih _ hx] at lower
      exact (not_lt_of_ge lower) (le.trans_lt (Order.lt_succ _))

#print axioms rankExact
end OrdinalProperties.OrdinalRank

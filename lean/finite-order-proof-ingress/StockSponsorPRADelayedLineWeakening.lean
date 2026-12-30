import StockSponsorPRADelayedAdvanceSound
/-!
**Search terms** · arbitrary PRA models | induction | anchored numeral | equality line weakening
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open Linked (Keeps Support)
variable {M : Type} [Ops M] [Model M] {D H : M}
attribute [local instance] Classical.propDecidable

theorem line_weaken (h : Keeps D H) : ∀ d : M, lineCheckM d D = O → lineCheckM d H = O := by
  apply strongQF
  · unfold lineCheckM; pra_matrix
  intro d ih v
  rw [lineCheckM_rec] at v ⊢
  by_cases e : fieldM d 0 = lit 0
  · rw [ite_eq_left e] at v ⊢
    exact h.mem v
  rw [ite_eq_right e] at v ⊢
  have nz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at e)
  have l := ih _ (fieldM_lt_any nz 1)
  have r := ih _ (fieldM_lt_any nz 2)
  have t := ih _ (fieldM_lt_any nz 3)
  have bit (p : Prop) [Decidable p] : (if p then (O : M) else Z) = O ↔ p := by
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (Ne.symm oneNeZero) (by assumption)
  by_cases e0 : fieldM d 0 = lit 1
  · rw [ite_eq_left e0] at v ⊢
  rw [ite_eq_right e0] at v ⊢
  by_cases e1 : fieldM d 0 = lit 2
  · rw [ite_eq_left e1] at v ⊢
    exact l v
  rw [ite_eq_right e1] at v ⊢
  by_cases e2 : fieldM d 0 = lit 3
  · rw [ite_eq_left e2] at v ⊢
    simp only [bit] at v ⊢; exact ⟨l v.1,r v.2.1,v.2.2⟩
  rw [ite_eq_right e2] at v ⊢
  by_cases e3 : fieldM d 0 = lit 4
  · rw [ite_eq_left e3] at v ⊢
    exact l v
  rw [ite_eq_right e3] at v ⊢
  by_cases e4 : fieldM d 0 = lit 5
  · rw [ite_eq_left e4] at v ⊢
    simp only [bit] at v ⊢; exact ⟨l v.1,r v.2⟩
  rw [ite_eq_right e4] at v ⊢
  by_cases e5 : fieldM d 0 = lit 6
  · rw [ite_eq_left e5] at v ⊢
    simp only [bit] at v ⊢; exact ⟨l v.1,r v.2⟩
  rw [ite_eq_right e5] at v ⊢
  by_cases e6 : fieldM d 0 = lit 7
  · rw [ite_eq_left e6] at v ⊢
    simp only [bit] at v ⊢; exact ⟨t v.1,v.2⟩
  rw [ite_eq_right e6] at v ⊢
  exact v

theorem support_keep {a b d : M} (h : Keeps D H) (u : Support D a b d) : Support H a b d :=
  u.imp id (fun g => ⟨g.1,line_weaken h d g.2.1,g.2.2⟩)

#print axioms line_weaken
#print axioms support_keep
end StockSponsor.PRA.Delayed.Covariance

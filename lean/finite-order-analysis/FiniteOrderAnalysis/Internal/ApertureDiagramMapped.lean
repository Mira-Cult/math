import FiniteOrderAnalysis.Internal.ApertureDiagramIndexing

/-! Every declared slot of the actual double-pass map has exactly the intended index, even in a malformed pool. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {i j n : Q B}

theorem sweep_item (p : PR 1) (w : Q B) (e : S (j+i) = n) :
    item (second (sweep p w n)) i = one p (item w j) := by
  refine inductionQ (P := fun n => ∀ i j, S (j+i)=n →
    item (second (sweep p w n)) i = one p (item w j)) ?_ ?_ ?_ n i j e
  · apply allQ; apply allQ; apply Form.arr
    · word_expr
    · apply same
      · apply Term.item
        · apply Term.second; apply Term.sweep <;> word_expr
        · word_expr
      · apply Term.one; apply Term.item <;> word_expr
  · intro i j e; exact (S_ne_zero _ e).elim
  · intro n h i j u
    rw [sweep_step,second_pair]
    rcases split i with rfl|⟨i,rfl⟩
    · rw [add_zero,S_inj] at u
      rw [item_zero,head_push,sweep_tail,u]; rfl
    · rw [S_inj,add_s] at u
      rw [item_push,h i j u]

theorem map_item (p : PR 1) (w : Q B) (h : i<n) :
    item (two (Code.mapCode p) n w) i = one p (item w i) := by
  obtain ⟨j,e⟩ := h
  rw [s_add] at e
  have r := e
  rw [add_comm] at r
  rw [evMap,sweep_item _ _ r,evProj1,sweep_item _ _ e]

theorem rem_zero (m : Q B) : two Code.remainder 0 m = 0 := by
  rw [two,Code.remainder,evBase,evZero]

theorem rem_s (n m : Q B) : two Code.remainder (S n) m =
    if S (two Code.remainder n m)=m then 0 else S (two Code.remainder n m) := by
  rw [two,Code.remainder,evStep,eqIf,evInc,evZero,evProj,evProj]
  rfl

theorem rem_lt (n m : Q B) (e : m ≠ 0) : two Code.remainder n m < m := by
  have p := lt_of_le (zero_le m) (Ne.symm e)
  refine inductionQ (P := fun i => two Code.remainder i m < m) ?_ ?_ ?_ n
  · apply seenLt
    · apply Term.two <;> word_expr
    · word_expr
  · rw [rem_zero]; exact p
  · intro i h
    rw [rem_s]
    by_cases u : S (two Code.remainder i m)=m
    · rw [ite_eq_left u]; exact p
    · rw [ite_eq_right u]; exact lt_of_le h u

theorem rem_three (n : Q B) :
    let j := two Code.remainder n (numeral B 3)
    j = 0 ∨ j = numeral B 1 ∨ j = numeral B 2 := by
  have h := rem_lt n (numeral B 3) (by simp)
  rcases small_s h with e|e
  · rcases small_s e with p|p
    · rcases small_s p with q|q
      · exact (no_lt_zero _ q).elim
      · exact Or.inl q
    · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr e)

end
end Aperture.Names.Mixed.Numerics

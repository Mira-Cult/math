import Z2Reply97Normal
namespace Z2Reply97Normal
open TMLib.Sparse TMLib.Stream Z2WarmExact

theorem scanRight (q : Nat) (a b : Int) (t : Int → Nat) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b →
      raw q (t x) = some ⟨t x,.right,.work q,none⟩) :
    Trace (C q a t) (b-a).toNat (C q b t) [] := by
  have eq : ((b-a).toNat : Int) = b-a := Int.toNat_of_nonneg (by omega)
  have z := scan q a t .right (b-a).toNat (by
    intro i hi
    have hz : atHead .right a i = a + i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .right a (b-a).toNat = b by simp [atHead,eq] <;> omega] at z
  exact z

theorem scanLeft (q : Nat) (a b : Int) (t : Int → Nat) (hab : b ≤ a)
    (h : ∀ x, b < x → x ≤ a →
      raw q (t x) = some ⟨t x,.left,.work q,none⟩) :
    Trace (C q a t) (a-b).toNat (C q b t) [] := by
  have eq : ((a-b).toNat : Int) = a-b := Int.toNat_of_nonneg (by omega)
  have z := scan q a t .left (a-b).toNat (by
    intro i hi
    have hz : atHead .left a i = a - i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .left a (a-b).toNat = b by simp [atHead,eq] <;> omega] at z
  exact z


theorem roster (c : Nat→Config) (cost : Nat→Nat) (n : Nat)
    (rows : ∀ i<n, Trace (c i) (cost i) (c (i+1)) []) :
    Trace (c 0) (((List.range n).map cost).sum) (c n) [] := by
  induction n with
  | zero =>
      simp only [List.range_zero,List.map_nil,List.sum_nil]
      exact zero _
  | succ n ih =>
      have x := (ih (fun i p=>rows i (by omega))).comp (rows n (by omega))
      simpa [List.range_succ] using x

end Z2Reply97Normal

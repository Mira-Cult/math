import Z2Prelude94Fence
namespace Z2Prelude94Trace
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Chart

theorem scanRight (q : Nat) (a b : Int) (t : Int → Nat) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b →
      raw93 q (t x) = some ⟨t x,.right,.work q,none⟩) :
    Trace (C q a t) (b-a).toNat (C q b t) [] := by
  have eq : ((b-a).toNat : Int) = b-a := Int.toNat_of_nonneg (by omega)
  have z := safeScanRows (q:=q) (h:=a) (t:=t) (d:=.right) (n:=(b-a).toNat) (by
    intro i hi
    have hz : atHead .right a i = a + i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .right a (b-a).toNat = b by simp [atHead,eq]] at z
  exact z

theorem scanLeft (q : Nat) (a b : Int) (t : Int → Nat) (hab : b ≤ a)
    (h : ∀ x, b < x → x ≤ a →
      raw93 q (t x) = some ⟨t x,.left,.work q,none⟩) :
    Trace (C q a t) (a-b).toNat (C q b t) [] := by
  have eq : ((a-b).toNat : Int) = a-b := Int.toNat_of_nonneg (by omega)
  have z := safeScanRows (q:=q) (h:=a) (t:=t) (d:=.left) (n:=(a-b).toNat) (by
    intro i hi
    have hz : atHead .left a i = a - i := rfl
    exact h _ (by rw [hz]; omega) (by rw [hz]; omega))
  rw [show atHead .left a (a-b).toNat = b by simp [atHead,eq]] at z
  exact z

theorem kick {q q' a b : Nat} {h h' : Int} {t : Int → Nat}
    {d : Direction} (rr : t h = a)
    (row : raw93 q a = some ⟨b,d,.work q',none⟩) (mv : d.move h = h') (guard : (q,a)≠(1,27) := by decide) :
    Trace (C q h t) 1 (C q' h' (patch t h b)) [] := by
  rw [← mv]
  exact safeOne rr row (fun q1 a27 => (guard (Prod.ext q1 a27)).elim)


theorem roster (c : Nat→Config) (cost : Nat→Nat) (n : Nat)
    (rows : ∀ i<n, Trace (c i) (cost i) (c (i+1)) []) :
    Trace (c 0) (((List.range n).map cost).sum) (c n) [] := by
  induction n with
  | zero =>
      simp only [List.range_zero,List.map_nil,List.sum_nil]
      exact ⟨⟨rfl,rfl⟩,by intro i e; omega⟩
  | succ n ih =>
      have x := (ih (fun i p=>rows i (by omega))).comp (rows n (by omega))
      simpa [List.range_succ] using x

end Z2Prelude94Trace

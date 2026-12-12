module

public import Mathlib.Data.Fin.Basic

/-!
# Ordered witnesses for rank drops

At index `s : Fin (d - 1)` we test the rank `s.val + 2`. To certify that the
rank has fallen below a threshold, we require one ordered marker for each
visited rank at least that large. Skipped ranks impose no conditions.
-/

@[expose] public section

namespace UnaryDyn

/-- All parameters of this matrix range over fixed finite tables of truth
values. The order test `lt t s` compares the witnesses for ranks `t` and `s`. -/
def markerMatrix {k : ℕ} (i : Fin k) (vis hit after before : Fin k → Prop)
    (lt : Fin k → Fin k → Prop) : Prop :=
  (∀ s, i ≤ s → vis s → after s ∧ before s ∧ hit s) ∧
  (∀ s t, i ≤ s → s < t → vis s → vis t → lt t s)

/-- A visited rank strictly above the final rank is left at some slot. -/
private theorem exit_exists {a b n r : ℕ} (R : ℕ → ℕ) (hb : b ≤ n)
    (hanti : ∀ p q : ℕ, a < p → p ≤ q → q ≤ n → R q ≤ R p)
    (hend : R b < r) (p : ℕ) (hp : a < p) (hpb : p ≤ b) (hr : R p = r) :
    ∃ x : Fin n, a < x.val ∧ x.val < b ∧ R x.val = r ∧ R (x.val + 1) < r := by
  suffices ∀ m q : ℕ, a < q → q + m = b → R q = r →
      ∃ x : Fin n, a < x.val ∧ x.val < b ∧ R x.val = r ∧ R (x.val + 1) < r by
    exact this (b - p) p hp (by omega) hr
  intro m
  induction m with
  | zero =>
    intro q _ heq hq
    rw [Nat.add_zero] at heq
    exact False.elim ((Nat.ne_of_lt hend) (heq ▸ hq))
  | succ m ih =>
    intro q hq heq hrq
    have hnext := hanti q (q + 1) hq (by omega) (by omega)
    by_cases he : R (q + 1) = r
    · exact ih (q + 1) (by omega) (by omega) he
    · exact ⟨⟨q, by omega⟩, hq, by simpa using (show q < b by omega), hrq,
        show R (q + 1) < r by omega⟩

/-- `R p` is the rank just before position `p`, allowing `p = n`.
A marker need only be correct at positions of its own rank. -/
theorem rank_lt_iff_markers {n d : ℕ} {a b : Fin n} (hab : a < b)
    (R : ℕ → ℕ) (vis : Fin (d - 1) → Prop) (B : Fin (d - 1) → Fin n → Prop)
    (hstart : R (a.val + 1) = d)
    (hanti : ∀ p q : ℕ, a.val < p → p ≤ q → q ≤ n → R q ≤ R p)
    (hvis : ∀ s, vis s ↔ ∃ p : ℕ, a.val < p ∧ p ≤ n ∧ R p = s.val + 2)
    (hB : ∀ s p, a < p → R p.val = s.val + 2 → (B s p ↔ R (p.val + 1) < s.val + 2))
    (i : Fin (d - 1)) :
    R b.val < i.val + 2 ↔ ∃ w : Fin (d - 1) → Fin n,
      markerMatrix i vis (fun s => B s (w s)) (fun s => a < w s)
        (fun s => w s < b) (fun t s => w t < w s) := by
  constructor
  · intro hend
    -- For each required rank choose its true exit, using any filler elsewhere.
    have exits : ∀ s : Fin (d - 1), ∃ x : Fin n, i ≤ s → vis s →
        a < x ∧ x < b ∧ R x.val = s.val + 2 ∧ R (x.val + 1) < s.val + 2 := by
      intro s
      by_cases h : i ≤ s ∧ vis s
      · obtain ⟨p, hp, hpn, hr⟩ := (hvis s).mp h.2
        have hpb : p ≤ b.val := by
          by_contra hgt
          have := hanti b.val p hab (by omega) hpn
          omega
        obtain ⟨x, hx, hxb, hrx, hdrop⟩ :=
          exit_exists R (Nat.le_of_lt b.isLt) hanti (by omega : R b.val < s.val + 2)
            p hp hpb hr
        exact ⟨x, fun _ _ => ⟨hx, hxb, hrx, hdrop⟩⟩
      · exact ⟨a, fun his hv => False.elim (h ⟨his, hv⟩)⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice exits
    refine ⟨w, ?_, ?_⟩
    · intro s his hv
      obtain ⟨ha, hb, hr, he⟩ := hw s his hv
      exact ⟨ha, hb, (hB s (w s) ha hr).mpr he⟩
    · intro s t his hst hs ht
      obtain ⟨ha, _, hrs, _⟩ := hw s his hs
      obtain ⟨_, _, hrt, _⟩ := hw t (by omega) ht
      by_contra h
      have := hanti (w s).val (w t).val ha (by omega) (Nat.le_of_lt (w t).isLt)
      omega
  · rintro ⟨w, hhit, hord⟩
    -- A marker for the current rank can never precede the current position.
    -- Otherwise its own position would either see that same rank, where the
    -- marker is exact, or a higher rank with a still earlier witness.
    have late : ∀ p : ℕ, a.val < p → p ≤ n → ∀ s : Fin (d - 1),
        i ≤ s → R p = s.val + 2 → p ≤ (w s).val := by
      intro p
      induction p using Nat.strongRecOn with
      | ind p ih =>
        intro hap hpn s his hrs
        have hv := (hvis s).mpr ⟨p, hap, hpn, hrs⟩
        obtain ⟨ha, _, hb⟩ := hhit s his hv
        by_contra h
        have hwp : (w s).val < p := by omega
        have hlow := hanti (w s).val p ha (by omega) hpn
        by_cases he : R (w s).val = s.val + 2
        · have := (hB s (w s) ha he).mp hb
          have := hanti ((w s).val + 1) p (by omega) (by omega) hpn
          omega
        · have hw := Nat.le_of_lt (w s).isLt
          have := hanti (a.val + 1) (w s).val (by omega) (by omega) hw
          let t : Fin (d - 1) := ⟨R (w s).val - 2, by omega⟩
          have ht : R (w s).val = t.val + 2 := by dsimp [t]; omega
          have hvt := (hvis t).mpr ⟨(w s).val, ha, hw, ht⟩
          have := hord s t his (by omega) hv hvt
          have := ih (w s).val hwp ha hw t (by omega) ht
          omega
    by_contra h
    have hbn := Nat.le_of_lt b.isLt
    have := hanti (a.val + 1) b.val (by omega) (by omega) hbn
    let s : Fin (d - 1) := ⟨R b.val - 2, by omega⟩
    have hs : R b.val = s.val + 2 := by dsimp [s]; omega
    have his : i ≤ s := by omega
    have hv := (hvis s).mpr ⟨b.val, hab, hbn, hs⟩
    have hlt := (hhit s his hv).2.1
    have := late b.val hab hbn s his hs
    omega

/-- The threshold bits for ranks `2, ..., d` identify every rank in `1, ..., d`. -/
theorem rank_eq_of_bits {d r u : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (hu : 1 ≤ u) (hud : u ≤ d)
    (h : ∀ i : Fin (d - 1), r < i.val + 2 ↔ u < i.val + 2) : r = u := by
  rcases Nat.lt_trichotomy r u with hlt | heq | hgt
  · have := h ⟨r - 1, by omega⟩
    simp only at this
    omega
  · exact heq
  · have := h ⟨u - 1, by omega⟩
    simp only at this
    omega

end UnaryDyn

module

public import OneWitness.Early
public import Mathlib.Data.ZMod.Basic

/-!
# One witness for the rank of an open interval

We target the ordinal one greater than the number of early marks.
If the unseeded scan fails, its first failure supplies that mark. If
it never fails, this ordinal is out of reach. The same test therefore
handles infinity without a separate guard. The addition below is
modulo the state count plus one.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn.OneWitness

open scoped Classical

abbrev Residue (Q : Type) [Fintype Q] := ZMod (Fintype.card Q + 1)

variable {Q : Type} [Fintype Q] {n : ℕ}

/-- Marked slots strictly before cut `b`. -/
def marks (w : Fin n → Tr Q) (j : Threshold Q) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => p.val < b ∧ hit (label w p) j

theorem mem_marks {w : Fin n → Tr Q} {p : Fin n} {j : Threshold Q} {b : ℕ} :
    p ∈ marks w j b ↔ p.val < b ∧ hit (label w p) j := by
  simp only [marks, Finset.mem_filter, Finset.mem_univ, true_and]

theorem marks_succ (w : Fin n → Tr Q) (j : Threshold Q) (p : Fin n) :
    (marks w j (p.val + 1)).card =
      (marks w j p.val).card + (if hit (label w p) j then 1 else 0) := by
  by_cases hp : hit (label w p) j
  · have he : marks w j (p.val + 1) = insert p (marks w j p.val) := by
      ext q
      rw [Finset.mem_insert, mem_marks, mem_marks]
      by_cases h : q = p
      · subst q
        simp [hp]
      · by_cases hm : hit (label w q) j <;> simp [h, hm]
        omega
    rw [he, Finset.card_insert_of_notMem (by simp [mem_marks]), ite_eq_left hp]
  · have he : marks w j (p.val + 1) = marks w j p.val := by
      ext q
      rw [mem_marks, mem_marks]
      by_cases h : q = p
      · subst q
        simp [hp]
      · by_cases hm : hit (label w q) j <;> simp [hm]
        omega
    rw [he, ite_eq_right hp, Nat.add_zero]

/-- Marks at or after the first unseeded failure, if any. -/
def late (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => a < p ∧ p.val < b ∧ hit (label w p) j ∧
    scanRank w a (p.val + 1) < j.val + 2

theorem mem_late {w : Fin n → Tr Q} {a p : Fin n} {j : Threshold Q} {b : ℕ} :
    p ∈ late w a j b ↔ a < p ∧ p.val < b ∧ hit (label w p) j ∧
      scanRank w a (p.val + 1) < j.val + 2 := by
  simp only [late, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Partition at the cut through slot `a` and at the first unseeded failure. -/
theorem marks_split (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) {b : ℕ}
    (ha : a.val < b) :
    (marks w j b).card = (marks w j (a.val + 1)).card +
      (early w a j b).card + (late w a j b).card := by
  have he : marks w j b = (marks w j (a.val + 1) ∪ early w a j b) ∪ late w a j b := by
    ext p
    simp only [Finset.mem_union, mem_marks, mem_early, mem_late]
    by_cases hm : hit (label w p) j <;> simp [hm]
    omega
  have h₁ : Disjoint (marks w j (a.val + 1)) (early w a j b) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp' := (mem_marks.mp hp).1
    have hq' := (mem_early.mp hq).1
    omega
  have h₂ : Disjoint (marks w j (a.val + 1) ∪ early w a j b) (late w a j b) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_union, mem_marks, mem_early] at hp
    rw [mem_late] at hq
    omega
  rw [he, Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]

theorem marks_high (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) {b : ℕ}
    (ha : a.val < b) (hb : b ≤ n) (h : j.val + 2 ≤ scanRank w a b) :
    (marks w j b).card = (marks w j (a.val + 1)).card + (early w a j b).card := by
  have he : late w a j b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hap, hpb, _, hl⟩ := mem_late.mp hp
    exact Nat.not_le_of_lt hl (h.trans
      (scanRank_anti w a _ b (Nat.lt_succ_of_lt hap) hpb hb))
  rw [marks_split w a j ha, he, Finset.card_empty, Nat.add_zero]

theorem early_subset (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) (b : ℕ) :
    early w a j b ⊆ early w a j n := by
  intro p hp
  obtain ⟨hap, _, hm, hh⟩ := mem_early.mp hp
  exact mem_early.mpr ⟨hap, p.isLt, hm, hh⟩

theorem Fails.all_early {w : Fin n → Tr Q} {a p : Fin n} {j : Threshold Q}
    (hp : Fails w a j id p) : early w a j p.val = early w a j n := by
  apply Finset.Subset.antisymm (early_subset _ _ _ _)
  intro q hq
  obtain ⟨haq, _, hm, hh⟩ := mem_early.mp hq
  refine mem_early.mpr ⟨haq, ?_, hm, hh⟩
  have h := hp.low_iff (b := q.val + 1) (Nat.lt_succ_of_lt haq)
  change j.val + 2 ≤ rankAt w a id (q.val + 1) at hh
  omega

/-- The new logical field at position `x` counts marks through `x` inclusively. -/
def residue (w : Fin n → Tr Q) (x : Fin n) (j : Threshold Q) : Residue Q :=
  (marks w j (x.val + 1)).card

/-- Target ordinal of the witness, obtained entirely from the lower endpoint label. -/
def ordinal (z : Label Q) (j : Threshold Q) : ℕ :=
  (summaries z j (z.R (cutoff Q 1) id)).card + 1

theorem ordinal_le (z : Label Q) (j : Threshold Q) :
    ordinal z j ≤ Fintype.card Q := by
  have ht := threshold_le j
  have hs := summaries_le z j (z.R (cutoff Q 1) id)
  unfold ordinal
  omega

theorem ordinal_eq [Nonempty Q] (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) :
    ordinal (label w a) j = (early w a j n).card + 1 := by
  have h : 1 ≤ Fintype.card Q := Fintype.card_pos
  rw [early_card w a j a.isLt, ordinal]
  simp only [label, cutoff_val h, right_one]

/-- The rank is below the given threshold exactly when one marked slot
in the open interval has the prescribed residue. Later marks may wrap
around the modulus, but a premature witness cannot. -/
theorem scanRank_lt_iff_residue [Nonempty Q] (w : Fin n → Tr Q) {a b : Fin n}
    (hab : a < b) (j : Threshold Q) :
    scanRank w a b.val < j.val + 2 ↔ ∃ p : Fin n,
      a < p ∧ p < b ∧ hit (label w p) j ∧
        residue w p j = residue w a j + (ordinal (label w a) j : Residue Q) := by
  constructor
  · intro hl
    have hd : j.val + 2 ≤ rk (id : Tr Q) := by rw [rk_id]; exact threshold_le j
    obtain ⟨p, hp, hpb⟩ := fails_exists (w := w) (j := j) (a := a) (b := b.val)
      hd hab b.isLt.le hl
    refine ⟨p, hp.after, hpb, hp.mark_id, ?_⟩
    have hs := marks_high w a j (b := p.val) hp.after p.isLt.le hp.high
    rw [residue, residue, marks_succ, ite_eq_left hp.mark_id, hs, hp.all_early,
      Nat.add_assoc, Nat.cast_add, ordinal_eq]
  · rintro ⟨p, hap, hpb, _, hres⟩
    by_contra h
    have hh := (Nat.le_of_not_lt h).trans
      (scanRank_anti w a (p.val + 1) b.val (Nat.lt_succ_of_lt hap) hpb b.isLt.le)
    have hs := marks_high w a j (b := p.val + 1) (Nat.lt_succ_of_lt hap) p.isLt hh
    rw [residue, residue, hs, Nat.cast_add] at hres
    have he := congrArg ZMod.val (add_left_cancel hres)
    have hlt : (early w a j (p.val + 1)).card < ordinal (label w a) j := by
      rw [ordinal_eq]
      exact Nat.lt_succ_of_le (Finset.card_le_card (early_subset _ _ _ _))
    have hd := Nat.lt_succ_of_le (ordinal_le (label w a) j)
    rw [ZMod.val_natCast_of_lt (hlt.trans hd), ZMod.val_natCast_of_lt hd] at he
    exact hlt.ne he

end UnaryDyn.OneWitness

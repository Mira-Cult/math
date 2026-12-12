module

public import Regular.Scan
public import Regular.Positions
public import Regular.Markers
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Finite.Prod

/-!
# Finite labels and open-interval reconstruction

The rank parameter on each stored summary ranges over a finite type. Position
indices and interval lengths occur here only in the invariant, never in a label.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn

abbrev Cutoff (Q : Type) [Fintype Q] := Fin (Fintype.card Q + 1)

/-- One test and one witness variable for each threshold 2 through the state count. -/
abbrev Threshold (Q : Type) [Fintype Q] := Fin (Fintype.card Q - 1)

@[ext] structure Label (Q : Type) [Fintype Q] where
  letter : Tr Q
  L : Cutoff Q → Tr Q → Tr Q
  R : Cutoff Q → Tr Q → Tr Q

variable {Q : Type} [Fintype Q] {n : ℕ}

instance : Finite (Label Q) := by
  classical
  apply Finite.of_injective (fun z : Label Q => (z.letter, z.L, z.R))
  intro z t h
  simp only [Prod.mk.injEq] at h
  exact Label.ext h.1 h.2.1 h.2.2

/-- A total index conversion. The fallback is unused on all actual ranks. -/
def cutoff (Q : Type) [Fintype Q] (r : ℕ) : Cutoff Q :=
  if h : r ≤ Fintype.card Q then ⟨r, Nat.lt_succ_of_le h⟩ else 0

theorem cutoff_val {r : ℕ} (h : r ≤ Fintype.card Q) : (cutoff Q r).val = r := by
  simp [cutoff, h]

/-- Semantic label of a position. Its two summaries exclude the position itself. -/
def label (w : Fin n → Tr Q) (x : Fin n) : Label Q where
  letter := w x
  L r f := left r.val f (segment w 0 x)
  R r f := right r.val f (segment w (x.val + 1) n)

def startLabel (Q : Type) [Fintype Q] : Label Q := ⟨id, fun _ _ => id, fun _ _ => id⟩

theorem label_start (x : Fin n) : label (fun _ => (id : Tr Q)) x = startLabel Q := by
  apply Label.ext
  · rfl
  · funext r f
    exact left_all_id _ _ _ (fun _ h => mem_const_segment id h)
  · funext r f
    exact right_all_id _ _ _ (fun _ h => mem_const_segment id h)

def visited (z : Label Q) (s : Threshold Q) : Prop :=
  rk (z.R (cutoff Q (s.val + 2)) id) = s.val + 2

def hit (z : Label Q) (s : Threshold Q) : Prop :=
  rk (thenT (z.L (cutoff Q (s.val + 2)) id) z.letter) < s.val + 2

/-- Rank immediately before the cut `p` on a scan starting strictly after `a`. -/
def scanRank (w : Fin n → Tr Q) (a : Fin n) (p : ℕ) : ℕ :=
  rk (run (segment w (a.val + 1) p))

theorem scanRank_anti (w : Fin n → Tr Q) (a : Fin n) (p q : ℕ)
    (hp : a.val < p) (hpq : p ≤ q) (_ : q ≤ n) :
    scanRank w a q ≤ scanRank w a p := by
  unfold scanRank
  rw [segment_split w (show a.val + 1 ≤ p from hp) hpq, run_append]
  exact rk_thenT_le_left _ _

theorem visited_iff (w : Fin n → Tr Q) (a : Fin n) (s : Threshold Q) :
    visited (label w a) s ↔ ∃ p, a.val < p ∧ p ≤ n ∧ scanRank w a p = s.val + 2 := by
  have hs : s.val + 2 ≤ Fintype.card Q := by have := s.isLt; omega
  simp only [visited, label, cutoff_val hs, right_visit]
  exact segment_prefix w (show a.val + 1 ≤ n from a.isLt)
    (fun v => rk (run v) = s.val + 2)

theorem hit_iff (w : Fin n → Tr Q) (a : Fin n) (s : Threshold Q) (p : Fin n)
    (hp : a < p) (hr : scanRank w a p.val = s.val + 2) :
    hit (label w p) s ↔ scanRank w a (p.val + 1) < s.val + 2 := by
  have hs : s.val + 2 ≤ Fintype.card Q := by have := s.isLt; omega
  have hh : a.val + 1 ≤ p.val := hp
  simp only [hit, label, cutoff_val hs, scanRank]
  rw [segment_split w (Nat.zero_le _) hh,
    segment_split w hh (Nat.le_succ p.val), segment_single, run_snoc]
  exact marker_iff _ _ _ hr

/-- Each threshold test uses only order, the lower endpoint label and one old
label for each witness. It has a fixed number of variables even for skipped ranks. -/
theorem scanRank_lt_iff (w : Fin n → Tr Q) {a b : Fin n} (hab : a < b)
    (j : Threshold Q) :
    scanRank w a b.val < j.val + 2 ↔ ∃ p : Threshold Q → Fin n,
      markerMatrix j (visited (label w a)) (fun s => hit (label w (p s)) s)
        (fun s => a < p s) (fun s => p s < b) (fun t s => p t < p s) :=
  rank_lt_iff_markers (d := Fintype.card Q) hab (scanRank w a)
    (visited (label w a)) (fun s p => hit (label w p) s) (by simp [scanRank])
    (scanRank_anti w a) (visited_iff w a) (hit_iff w a) j

open scoped Classical in
/-- Finite reconstruction of a rank from the stored test bits. -/
def readRank {d : ℕ} (e : Fin (d - 1) → Bool) : ℕ :=
  if h : ∃ r, 1 ≤ r ∧ r ≤ d ∧ ∀ j : Fin (d - 1), e j = true ↔ r < j.val + 2
  then h.choose else 1

theorem readRank_eq {d r : ℕ} (e : Fin (d - 1) → Bool)
    (hpos : 1 ≤ r) (hd : r ≤ d)
    (he : ∀ j : Fin (d - 1), e j = true ↔ r < j.val + 2) :
    readRank e = r := by
  have h : ∃ u, 1 ≤ u ∧ u ≤ d ∧ ∀ j : Fin (d - 1), e j = true ↔ u < j.val + 2 :=
    ⟨r, hpos, hd, he⟩
  rw [readRank, dite_eq_left h]
  exact rank_eq_of_bits h.choose_spec.1 h.choose_spec.2.1 hpos hd
    (fun j => (h.choose_spec.2.2 j).symm.trans (he j))

/-- Decode the transformation on an open interval. No arithmetic on
positions is an argument of this function. -/
def interval (a b : Label Q) (e : Threshold Q → Bool) : Tr Q :=
  let r := readRank (d := Fintype.card Q) e
  let t := cutoff Q r
  recover r (a.R t id) (b.L t id) b.letter (b.R t)

theorem interval_eq [Nonempty Q] (w : Fin n → Tr Q) {a b : Fin n} (hab : a < b)
    (e : Threshold Q → Bool)
    (he : ∀ j, e j = true ↔ scanRank w a b.val < j.val + 2) :
    interval (label w a) (label w b) e = run (segment w (a.val + 1) b) := by
  have hpos : 1 ≤ scanRank w a b.val := rk_pos _
  have hd : scanRank w a b.val ≤ Fintype.card Q := rk_le _
  have hr := readRank_eq e hpos hd he
  have hh : a.val + 1 ≤ b.val := hab
  simp only [interval, label, hr, cutoff_val hd]
  rw [segment_at w b hh b.isLt, segment_split w (Nat.zero_le _) hh]
  exact recover_eq _ _ _ _ rfl

end UnaryDyn

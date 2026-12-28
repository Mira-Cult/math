import Init

/-! Classical ranks and cyclic residues, LD laws, growth, and uniqueness. -/


namespace LaverTools.FiniteLD

/-- Classical rank, equal to the usual label minus one. The last rank is top. -/
abbrev Rank (n : Nat) := Fin (n+1)

/-- The least classical rank, corresponding to the usual label 1. -/
def first (n : Nat) : Rank n := ⟨0, Nat.zero_lt_succ _⟩
/-- The greatest classical rank, corresponding to the last positive label. -/
def top (n : Nat) : Rank n := ⟨n, Nat.lt_succ_self _⟩

/-- Cyclic increment on the common finite carrier, wrapping the last rank to zero. -/
def cycle {n : Nat} (a : Rank n) : Rank n :=
  if h : a.val < n then ⟨a.val+1, Nat.succ_lt_succ h⟩ else first n

/-- Converts a residue whose zero denotes top to its classical rank. -/
def back {n : Nat} (a : Fin (n+1)) : Rank n :=
  if a.val = 0 then top n else ⟨a.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩

theorem back_cycle {n : Nat} (a : Rank n) : back (cycle a) = a := by
  apply Fin.ext
  by_cases h : a.val < n
  · simp [cycle, h, back]
  · have v := a.isLt
    have e : a.val = n := by omega
    simpa [cycle, h, back, first, top] using e.symm

theorem cycle_back {n : Nat} (a : Fin (n+1)) : cycle (back a) = a := by
  apply Fin.ext
  by_cases h : a.val = 0
  · simp [back, h, cycle, top, first]
  · have v := a.isLt
    have cut : a.val-1<n := by omega
    simp [back, h, cycle, cut]
    omega

/-- The two defining laws: generator successor and left self-distributivity. -/
structure Laws {n : Nat} (op : Rank n → Rank n → Rank n) : Prop where
  gen : ∀ a, op a (first n) = cycle a
  ld : ∀ a b c, op a (op b c) = op (op a b) (op a c)

/-- Derives the column recurrence directly from the two defining laws. -/
theorem recurrence {n} {op : Rank n → Rank n → Rank n}
    (h : Laws op) (a b : Rank n) :
    op a (cycle b) = op (op a b) (cycle a) := by
  rw [← h.gen b, h.ld, h.gen]

theorem top_row {n} {op : Rank n → Rank n → Rank n} (h : Laws op) :
    ∀ k (hk : k<n+1), op (top n) ⟨k,hk⟩ = ⟨k,hk⟩ := by
  intro k hk
  induction k with
  | zero =>
    change op (top n) (first n) = first n
    rw [h.gen]
    simp [cycle, top]
  | succ k ih =>
    have hn : k<n := by omega
    have r := recurrence h (top n) ⟨k,by omega⟩
    rw [ih (by omega)] at r
    simpa [cycle, top, hn, h.gen] using r

/-- A non-top row always returns a strictly higher classical rank. -/
theorem growth {n} {op : Rank n → Rank n → Rank n} (h : Laws op) :
    ∀ (a b : Rank n), a.val<n → a.val<(op a b).val := by
  suffices core : ∀ d, ∀ (a : Rank n), n-a.val=d → a.val<n →
      ∀ k (hk : k<n+1), a.val<(op a ⟨k,hk⟩).val by
    intro a b hn
    exact core _ a rfl hn b.val b.isLt
  intro d
  induction d using Nat.strongRecOn with
  | ind d higher =>
    intro a hd ha k hk
    induction k with
    | zero =>
      change a.val < (op a (first n)).val
      rw [h.gen]
      simp [cycle, ha]
    | succ k ih =>
      have kn : k<n := by omega
      let b : Rank n := ⟨k,by omega⟩
      let c := op a b
      have ac : a.val<c.val := ih b.isLt
      have cv := c.isLt
      have r : op a ⟨k+1,hk⟩ = op c (cycle a) := by
        simpa [cycle, b, kn] using recurrence h a b
      rw [r]
      by_cases cn : c.val<n
      · have g := higher (n-c.val) (by omega) c rfl cn (cycle a).val (cycle a).isLt
        exact Nat.lt_trans ac g
      · have ce : c=top n := Fin.ext (by simp [top]; omega)
        rw [ce, top_row h (cycle a).val (cycle a).isLt]
        simp [cycle, ha]

/-- There is at most one rank-indexed operation with these laws. -/
theorem unique_pointwise {n} {op₁ op₂ : Rank n → Rank n → Rank n}
    (h₁ : Laws op₁) (h₂ : Laws op₂) : ∀ a b, op₁ a b = op₂ a b := by
  suffices core : ∀ d, ∀ (a : Rank n), n-a.val=d →
      ∀ k (hk : k<n+1), op₁ a ⟨k,hk⟩ = op₂ a ⟨k,hk⟩ by
    intro a b
    exact core _ a rfl b.val b.isLt
  intro d
  induction d using Nat.strongRecOn with
  | ind d higher =>
    intro a hd k hk
    by_cases an : a.val<n
    · induction k with
      | zero => exact (h₁.gen a).trans (h₂.gen a).symm
      | succ k ih =>
        have kn : k<n := by omega
        let b : Rank n := ⟨k,by omega⟩
        let c := op₁ a b
        have hc : c=op₂ a b := ih b.isLt
        have ac : a.val<c.val := growth h₁ a b an
        have cv := c.isLt
        have r₁ : op₁ a ⟨k+1,hk⟩ = op₁ c (cycle a) := by
          simpa [cycle, b, kn] using recurrence h₁ a b
        have r₂ : op₂ a ⟨k+1,hk⟩ = op₂ c (cycle a) := by
          rw [hc]
          simpa [cycle, b, kn] using recurrence h₂ a b
        exact r₁.trans ((higher (n-c.val) (by omega) c rfl (cycle a).val (cycle a).isLt).trans r₂.symm)
    · have av := a.isLt
      have e : a=top n := Fin.ext (by simp [top]; omega)
      rw [e, top_row h₁ k hk, top_row h₂ k hk]


/-- Same finite carrier, now interpreted as residues: 0 is the top label. -/
abbrev Residue (n : Nat) := Fin (n+1)
def generator (n : Nat) : Residue n := cycle (first n)

/-- The defining laws in the zero-as-top residue presentation. -/
structure ResidueLaws {n : Nat} (op : Residue n → Residue n → Residue n) : Prop where
  gen : ∀ a, op a (generator n) = cycle a
  ld : ∀ a b c, op a (op b c) = op (op a b) (op a c)

def toRankTable {n : Nat} (r : Residue n → Residue n → Residue n) (a b : Rank n) :
    Rank n := back (r (cycle a) (cycle b))

theorem rank_laws {n : Nat} {r : Residue n → Residue n → Residue n}
    (h : ResidueLaws r) : Laws (toRankTable r) := by
  constructor
  · intro a
    unfold toRankTable
    change back (r (cycle a) (generator n)) = cycle a
    rw [h.gen, back_cycle]
  · intro a b c
    simp only [toRankTable, cycle_back]
    exact congrArg back (h.ld (cycle a) (cycle b) (cycle c))

/-- There is at most one residue-indexed operation with these laws. -/
theorem residue_unique_pointwise {n : Nat} {r s : Residue n → Residue n → Residue n}
    (hr : ResidueLaws r) (hs : ResidueLaws s) : ∀ a b, r a b = s a b := by
  intro a b
  have eq := unique_pointwise (rank_laws hr) (rank_laws hs) (back a) (back b)
  have e := congrArg (fun i : Fin (n+1) => cycle i) eq
  simpa only [toRankTable, cycle_back] using e


end LaverTools.FiniteLD

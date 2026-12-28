namespace LaverTools.FiniteLD

theorem succ_mod_fold (k w : Nat) :
    (k+1)%w = ((k%w)+1)%w := by
  calc
    (k+1)%w = ((k%w)+(1%w))%w := Nat.add_mod _ _ _
    _ = ((k%w)+1)%w := by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%w) 1 w).symm

def intervalStep (base width value : Nat) : Nat :=
  if value+1 < base+width then value+1 else base

theorem interval_walk {f : Nat → Nat} (base width : Nat) (hw : 0<width)
    (start : f 0=base) (next : ∀ k, f (k+1)=intervalStep base width (f k)) :
    ∀ k, f k = base + k%width := by
  intro k
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [next, ih, succ_mod_fold]
    have bd := Nat.mod_lt k hw
    by_cases h : k%width+1<width
    · rw [Nat.mod_eq_of_lt h]
      have hh : base + k%width +1 < base + width := by omega
      rw [intervalStep, if_pos hh]
      omega
    · have e : k%width+1=width := by omega
      have hh : ¬base + k%width +1 < base + width := by omega
      simp [intervalStep, hh, e]

theorem exact_interval_return {f : Nat → Nat} (base width : Nat) (hw : 0<width)
    (start : f 0=base) (next : ∀ k, f (k+1)=intervalStep base width (f k))
    (k : Nat) : f k=f 0 ↔ width ∣ k := by
  rw [interval_walk base width hw start next k, start, Nat.dvd_iff_mod_eq_zero]
  omega

#print axioms exact_interval_return

def natColumn (n k : Nat) : Rank n :=
  ⟨k % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem natColumn_zero (n : Nat) : natColumn n 0 = first n := by
  apply Fin.ext
  simp [natColumn, first]

theorem natColumn_wrap (n : Nat) : natColumn n (n+1) = first n := by
  apply Fin.ext
  simp [natColumn, first]

theorem natColumn_succ (n k : Nat) : natColumn n (k+1) = cycle (natColumn n k) := by
  apply Fin.ext
  change (k+1)%(n+1) = (cycle (natColumn n k)).val
  rw [succ_mod_fold]
  have hh : k%(n+1)<n+1 := Nat.mod_lt k (Nat.zero_lt_succ n)
  by_cases h : k%(n+1)<n
  · have h1 : k%(n+1)+1<n+1 := by omega
    simp [cycle, natColumn, h, Nat.mod_eq_of_lt h1]
  · have e : k%(n+1)+1=n+1 := by omega
    simp [cycle, natColumn, h, first, e]

/-- Once all non-top rows collapse the column successor of a to
the first column, that row is the exact contiguous upper interval cycle. -/
theorem forced_period_dvd {n} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (a : Rank n) (ha : a.val<n)
    (collapse : ∀ c : Rank n, c.val<n → op c (cycle a)=op c (first n)) :
    (n-a.val) ∣ (n+1) := by
  let f (k : Nat) := (op a (natColumn n k)).val
  have hw : 0<n-a.val := by omega
  have start : f 0 = a.val+1 := by
    dsimp [f]
    rw [natColumn_zero, law.gen]
    simp [cycle, ha]
  have next : ∀ k, f (k+1)=intervalStep (a.val+1) (n-a.val) (f k) := by
    intro k
    let c := op a (natColumn n k)
    have cv := c.isLt
    calc
      f (k+1) = (op c (cycle a)).val := by
        dsimp [f, c]
        rw [natColumn_succ, recurrence law]
      _ = intervalStep (a.val+1) (n-a.val) c.val := by
        by_cases cn : c.val<n
        · rw [collapse c cn, law.gen]
          have bb : c.val+1<a.val+1+(n-a.val) := by omega
          simp [intervalStep, bb, cycle, cn]
        · have ce : c=top n := Fin.ext (by simp [top]; omega)
          rw [ce, top_row law (cycle a).val (cycle a).isLt]
          have bb : ¬(top n).val+1<a.val+1+(n-a.val) := by simp [top]; omega
          simp [intervalStep, bb, cycle, ha]
  apply (exact_interval_return _ _ hw start next (n+1)).mp
  change (op a (natColumn n (n+1))).val = (op a (natColumn n 0)).val
  rw [natColumn_wrap, natColumn_zero]

#print axioms forced_period_dvd

theorem double_period_obstruction {n B : Nat} {op : Rank n → Rank n → Rank n}
    (law : Laws op) (hB : 0<B) (below : 2*B<n+1) (d : B ∣ n+1)
    (columnPeriod : ∀ c : Rank n, c.val<n → ∀ b : Rank n,
      B ∣ b.val → op c b=op c (first n)) :
    (2*B) ∣ (n+1) := by
  let a : Rank n := ⟨n-2*B,by omega⟩
  have ha : a.val<n := by change n-2*B<n; omega
  have da : B ∣ (cycle a).val := by
    have dd : B ∣ 2*B := ⟨2, Nat.mul_comm _ _⟩
    have delta := Nat.dvd_sub d dd
    have e : (n+1)-2*B = a.val+1 := by dsimp [a]; omega
    rw [e] at delta
    simpa [cycle, ha] using delta
  have div := forced_period_dvd law a ha
    (fun c hc => columnPeriod c hc (cycle a) da)
  have e : n-a.val = 2*B := by dsimp [a]; omega
  rwa [e] at div

#print axioms double_period_obstruction

end LaverTools.FiniteLD

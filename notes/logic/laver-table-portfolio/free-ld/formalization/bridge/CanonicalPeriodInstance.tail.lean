namespace LaverTools.FiniteLD.Doubling

/-- An actual canonical rank row at each level, with the exact adjacent
    reduction fixed as part of the input. -/
structure CoherentRows where
  a : (e : Nat) → Rank (canonicalRank e)
  adjacent : ∀ e, natColumn (canonicalRank e) (a (e+1)).val=a e

/-- The witness exists by actual finite dyadic table theory. This extraction
    uses Lean's classical choice, not a PA-executable period finder. -/
noncomputable def CoherentRows.periodExponent (R : CoherentRows) (e : Nat) : Nat :=
  Classical.choose (canonical_exact_period e (R.a e))

theorem CoherentRows.period_spec (R : CoherentRows) (e : Nat) :
    R.periodExponent e ≤ e ∧
    ExactRowPeriod (canonical e) (R.a e) (2^(R.periodExponent e)) :=
  Classical.choose_spec (canonical_exact_period e (R.a e))

theorem CoherentRows.period_adjacent (R : CoherentRows) (e : Nat) :
    R.periodExponent (e+1)=R.periodExponent e ∨
      R.periodExponent (e+1)=R.periodExponent e+1 := by
  apply canonical_exact_adjacent (R.a (e+1))
  · rw [R.adjacent]
    exact (R.period_spec e).2
  · exact (R.period_spec (e+1)).2

theorem CoherentRows.period_mono (R : CoherentRows) (m n : Nat) (h : m≤n) :
    R.periodExponent m≤R.periodExponent n := by
  induction n with
  | zero =>
    have hm : m=0 := by omega
    rw [hm]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases he : m=n+1
    · rw [he]
      exact Nat.le_refl _
    · have h0 := ih (by omega)
      have h1 := R.period_adjacent n
      omega

/-- All five arithmetic period premises are now instantiated by actual
    canonical Laver rows, in the residue-label convention. -/
noncomputable def CoherentRows.periodTrace (R : CoherentRows) : LaverGap.PeriodTrace where
  p := R.periodExponent
  row := fun e => residueRow (canonical e) (R.a e)
  bounded := fun e => (R.period_spec e).1
  mono := R.period_mono
  step := fun e => by have h := R.period_adjacent e; omega
  periodic := fun e x y h => ((R.period_spec e).2.residue_equal x y).2 h
  zero := fun e x => (R.period_spec e).2.residue_zero x

/-- Output residue rows commute with adjacent projection of the left row and
    of the arbitrary input value. -/
theorem CoherentRows.row_adjacent (R : CoherentRows) (e x : Nat) :
    R.periodTrace.row (e+1) x % 2^e = R.periodTrace.row e (x%2^e) := by
  change residueRow (canonical (e+1)) (R.a (e+1)) x % 2^e =
    residueRow (canonical e) (R.a e) (x%2^e)
  rw [← canonical_size e, canonical_residue_adjacent, R.adjacent, canonical_size]
  apply (R.period_spec e).2.residue_equal x (x%2^e) |>.2
  have hdiv : 2^(R.periodExponent e) ∣ 2^e :=
    Nat.pow_dvd_pow 2 (R.period_spec e).1
  exact (Nat.mod_mod_of_dvd _ hdiv).symm

/-- Actual canonical left rows map coherent residues to coherent residues
    across every pair of finite levels. -/
theorem CoherentRows.preserves_coherence (R : CoherentRows)
    {x : Nat → Nat} (hx : LaverGap.Coherent x) :
    LaverGap.Coherent (fun n => R.periodTrace.row n (x n)) := by
  intro m n hmn
  induction n with
  | zero =>
    have hm : m=0 := by omega
    subst m
    change R.periodTrace.row 0 (x 0)%2^0 = R.periodTrace.row 0 (x 0)
    exact Nat.mod_eq_of_lt (by
      change residueRow (canonical 0) (R.a 0) (x 0)<2^0
      exact Nat.lt_of_lt_of_eq (cycle (canonical 0 (R.a 0) (residueColumn _ (x 0)))).isLt
        (canonical_size 0))
  | succ n ih =>
    by_cases he : m=n+1
    · subst m
      exact Nat.mod_eq_of_lt (by
        change residueRow (canonical (n+1)) (R.a (n+1)) (x (n+1))<2^(n+1)
        exact Nat.lt_of_lt_of_eq (cycle (canonical (n+1) (R.a (n+1))
          (residueColumn _ (x (n+1))))).isLt (canonical_size (n+1)))
    · have hm : m≤n := by omega
      change R.periodTrace.row (n+1) (x (n+1)) % 2^m = _
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm),
        R.row_adjacent, hx n (n+1) (by omega)]
      exact ih hm

#print axioms CoherentRows.periodTrace
#print axioms CoherentRows.preserves_coherence
end LaverTools.FiniteLD.Doubling

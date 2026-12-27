namespace LaverTools.FiniteLD.Doubling

theorem top_exact_period {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) : ExactRowPeriod op (top n) (n+1) := by
  refine ⟨Nat.zero_lt_succ _,Nat.dvd_refl _,?_,?_⟩
  · intro k
    rw [top_row L]
    change k%(n+1)=n ↔ k%(n+1)=n+1-1
    simp
  · intro k l
    rw [top_row L,top_row L]
    exact ⟨fun eq => congrArg Fin.val eq,fun eq => Fin.ext eq⟩

theorem CoherentRows.period_top (R : CoherentRows) (e : Nat)
    (h : R.a e=top (canonicalRank e)) : R.periodExponent e=e := by
  have P := (R.period_spec e).2
  rw [h] at P
  have Q := top_exact_period (canonical_laws e)
  have hp : 2^(R.periodExponent e)=canonicalRank e+1 :=
    first_top_unique (f:=fun k => (canonical e (top (canonicalRank e)) (natColumn (canonicalRank e) k)).val) P.pos Q.pos P.first_top Q.first_top
  rw [canonical_size] at hp
  have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:Nat))).mp
    (show 2^e ∣ 2^(R.periodExponent e) by rw [hp]; exact Nat.dvd_refl _)
  exact Nat.le_antisymm (R.period_spec e).1 hle

theorem CoherentRows.period_proper (R : CoherentRows) (e : Nat)
    (h : (R.a e).val < canonicalRank e) : R.periodExponent e<e := by
  let n := canonicalRank e
  obtain ⟨m, hm, ⟨S⟩⟩ := actual_image (canonical_laws e) (R.a e) h
  have P := (R.period_spec e).2
  have Q : ExactRowPeriod (canonical e) (R.a e) (m+1) := by
    refine ⟨Nat.zero_lt_succ _,S.width_dvd,S.phase_top (canonical_laws e) h,?_⟩
    intro k l
    rw [← S.orbit k, ← S.orbit l]
    exact ⟨fun eq => congrArg Fin.val (S.inj eq),fun eq => congrArg S.emb (Fin.ext eq)⟩
  have hp : 2^(R.periodExponent e)=m+1 :=
    first_top_unique (f:=fun k => (canonical e (R.a e) (natColumn (canonicalRank e) k)).val) P.pos Q.pos P.first_top Q.first_top
  have hsize := canonical_size e
  by_cases he : e ≤ R.periodExponent e
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) he
    rw [← hsize, hp] at hpow
    omega
  · omega

def CoherentRows.value (R : CoherentRows) (e : Nat) : Nat :=
  (cycle (R.a e)).val

theorem CoherentRows.value_zero (R : CoherentRows) (e : Nat) :
    R.value e=0 ↔ R.a e=top (canonicalRank e) := by
  unfold CoherentRows.value
  rw [cycle_val_zero_iff]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem CoherentRows.value_adjacent (R : CoherentRows) (e : Nat) :
    R.value (e+1)%2^e=R.value e := by
  unfold CoherentRows.value
  rw [cycle_val_mod,cycle_val_mod,← canonical_size e]
  have hdiv : canonicalRank e+1 ∣ canonicalRank (e+1)+1 := by
    change canonicalRank e+1 ∣ 2*(canonicalRank e+1)-1+1
    rw [show 2*(canonicalRank e+1)-1+1=2*(canonicalRank e+1) by omega,Nat.mul_comm]
    exact ⟨2,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdiv, succ_mod_fold]
  have hh := congrArg (fun z : Rank (canonicalRank e) => z.val) (R.adjacent e)
  change (R.a (e+1)).val % (canonicalRank e+1) = (R.a e).val at hh
  rw [hh]

theorem CoherentRows.value_coherent (R : CoherentRows) :
    LaverGap.Coherent R.value := by
  intro m n hmn
  induction n with
  | zero =>
    have h : m=0 := by omega
    subst m
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (cycle (R.a 0)).isLt (canonical_size 0))
  | succ n ih =>
    by_cases h : m=n+1
    · subst m
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (cycle (R.a (n+1))).isLt (canonical_size (n+1)))
    · have hm : m≤n := by omega
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm), R.value_adjacent]
      exact ih hm

/-- Below the first nonidentity rank the actual good action fixes all ranks. -/
theorem CoherentRows.fixes_below_critical (R : CoherentRows) {r x j : Nat}
    (hr : LaverGap.HasRank R.value r) (hx : x<r)
    (hj : LaverGap.Crossing R.periodTrace x j) : j=x := by
  have h0 := R.period_top x ((R.value_zero x).mp ((hr x).mpr (by omega)))
  have h1 := R.period_top (x+1) ((R.value_zero _).mp ((hr _).mpr (by omega)))
  have hc : LaverGap.Crossing R.periodTrace x x := by
    change R.periodExponent x ≤ x ∧ x<R.periodExponent (x+1)
    rw [h0,h1]
    omega
  exact LaverGap.crossing_unique R.periodTrace hj hc

/-- At the critical rank itself the actual action strictly increases it. -/
theorem CoherentRows.moves_critical (R : CoherentRows) {r j : Nat}
    (hr : LaverGap.HasRank R.value r)
    (hj : LaverGap.Crossing R.periodTrace r j) : r<j := by
  have hnt : R.a (r+1) ≠ top (canonicalRank (r+1)) := by
    intro h
    have hz := (R.value_zero _).mpr h
    have hh := (hr (r+1)).mp hz
    omega
  have hlt : (R.a (r+1)).val < canonicalRank (r+1) := by
    by_cases h : (R.a (r+1)).val < canonicalRank (r+1)
    · exact h
    · have hh := (R.a (r+1)).isLt
      exact False.elim (hnt (Fin.ext (by simp [top]; omega)))
  have hp := R.period_proper (r+1) hlt
  have hc := (LaverGap.crossing_iff R.periodTrace hj (r+1)).mp
    (show R.periodTrace.p (r+1) ≤ r from by change R.periodExponent (r+1) ≤ r; omega)
  omega

/-- Any total good action selected by unique crossings moves every rank at
    or above the critical rank. No totality is presumed for bad rows. -/
theorem CoherentRows.moves_above_critical (R : CoherentRows) {r : Nat}
    (hr : LaverGap.HasRank R.value r) (J : Nat → Nat)
    (hJ : ∀ x, LaverGap.Crossing R.periodTrace x (J x)) :
    ∀ x, r≤x → x<J x := by
  intro x hx
  induction x with
  | zero =>
    have h : r=0 := by omega
    subst r
    exact R.moves_critical hr (hJ 0)
  | succ x ih =>
    by_cases h : r=x+1
    · subst r
      exact R.moves_critical hr (hJ (x+1))
    · have hx' := ih (by omega)
      have hs := LaverGap.crossing_strict R.periodTrace (hJ x) (hJ (x+1)) (by omega)
      omega

theorem CoherentRows.rows_down (R S : CoherentRows) :
    ∀ c, R.a c=S.a c → ∀ n, n≤c → R.a n=S.a n := by
  intro c
  induction c with
  | zero =>
    intro he n hn
    have h : n=0 := by omega
    subst n
    exact he
  | succ c ih =>
    intro he n hn
    have h : R.a c=S.a c := by
      rw [← R.adjacent c, ← S.adjacent c, he]
    by_cases h' : n=c+1
    · subst n
      exact he
    · exact ih h n (by omega)

/-- Trace locality: the common finite cut and the two crossing witnesses
    force equal action outputs if the first output lies below that cut. -/
theorem CoherentRows.trace_action_locality (R S : CoherentRows) {c x j k : Nat}
    (he : R.a c=S.a c)
    (hj : LaverGap.Crossing R.periodTrace x j)
    (hk : LaverGap.Crossing S.periodTrace x k) (hbelow : j<c) :
    j=k := by
  have down := R.rows_down S c he
  have pp : ∀ n, n≤c → R.periodExponent n=S.periodExponent n := by
    intro n hn
    have P := (R.period_spec n).2
    have Q := (S.period_spec n).2
    rw [down n hn] at P
    have heq := first_top_unique (f:=fun k => (canonical n (S.a n) (natColumn (canonicalRank n) k)).val) P.pos Q.pos P.first_top Q.first_top
    have h1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:Nat))).mp
      (show 2^(R.periodExponent n) ∣ 2^(S.periodExponent n) by rw [heq]; exact Nat.dvd_refl _)
    have h2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:Nat))).mp
      (show 2^(S.periodExponent n) ∣ 2^(R.periodExponent n) by rw [heq]; exact Nat.dvd_refl _)
    omega
  have hcross : LaverGap.Crossing S.periodTrace x j := by
    change S.periodExponent j ≤ x ∧ x < S.periodExponent (j+1)
    rw [← pp j (by omega), ← pp (j+1) (by omega)]
    exact hj
  exact LaverGap.crossing_unique S.periodTrace hcross hk

#print axioms CoherentRows.fixes_below_critical
#print axioms CoherentRows.moves_above_critical
#print axioms CoherentRows.trace_action_locality
end LaverTools.FiniteLD.Doubling

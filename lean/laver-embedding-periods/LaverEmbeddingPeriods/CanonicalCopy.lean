import LaverEmbeddingPeriods.FiniteCopy
import LaverTools.FiniteLD.Canonical

/-! Canonical finite table bridge. All previously stated finite row
requirements are derived here from the checked LaverTools table. The
only remaining nontrivial external data for the stronger first-clip
result concern realized ordinal actions. -/
set_option autoImplicit false
open LaverTools.FiniteLD
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Canonical

abbrev Row (n : Nat) := Rank (canonicalRank n)
def col (r x : Nat) : Row r := natColumn (canonicalRank r) x
def readAt (r x y : Nat) := (canonical r (col r x) (col r y)).val

noncomputable def val2 (x : Nat) : Nat :=
  if hx : 0 < x then Classical.choose (odd_factor x hx) else 0

theorem val2_spec {x : Nat} (hx : 0 < x) :
    ∃ z, x = 2^(val2 x) * z ∧ z%2 = 1 := by
  unfold val2
  rw [dite_eq_left hx]
  exact Classical.choose_spec (odd_factor x hx)

theorem val2_dvd {x : Nat} (hx : 0 < x) (k : Nat) :
    k ≤ val2 x ↔ 2^k ∣ x := by
  obtain ⟨z, eq, odd⟩ := val2_spec hx
  constructor
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) ⟨z,eq⟩
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show val2 x+1 ≤ k from lt)) h
    have q : 2^(val2 x + 1) ∣ 2^(val2 x)*z := eq ▸ d
    rw [Nat.pow_succ] at q
    have dvd := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (val2 x))).mp q
    have zero := Nat.dvd_iff_mod_eq_zero.mp dvd
    omega

theorem val2_pow (k : Nat) : val2 (2^k) = k := by
  have hd := val2_dvd (Nat.two_pow_pos k)
  have dv := (hd _).mp (Nat.le_refl _)
  have le := Nat.le_of_dvd (Nat.two_pow_pos k) dv
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
    ((hd _).mpr (Nat.dvd_refl _))

theorem col_val (r x : Nat) : (col r x).val=x%(canonicalRank r+1) := rfl

theorem col_id {r : Nat} (x : Row r) : col r x.val = x :=
  natColumn_val x

theorem col_proj {r n : Nat} (hr : r ≤ n) (x : Nat) :
    col r (col n x).val = col r x := by
  apply Fin.ext
  rw [col_val, col_val, col_val, canonical_size, canonical_size]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)

theorem read_proj {r n : Nat} (hr : r ≤ n) (x y : Nat) :
    readAt n x y % (canonicalRank r+1) = readAt r x y := by
  induction n with
  | zero =>
    have rz := Nat.eq_zero_of_le_zero hr
    subst r
    exact Nat.mod_eq_of_lt (canonical 0 (col 0 x) (col 0 y)).isLt
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hr with eq|lt
    · subst r
      exact Nat.mod_eq_of_lt (canonical _ (col _ x) (col _ y)).isLt
    have le := Nat.le_of_lt_succ lt
    have mod : (canonicalRank r+1) ∣ (canonicalRank n+1) := by
      rw [canonical_size, canonical_size]
      exact Nat.pow_dvd_pow 2 le
    rw [← Nat.mod_mod_of_dvd _ mod]
    have step := canonical_adjacent n (col (n+1) x) (col (n+1) y)
    change readAt (n+1) x y % (canonicalRank n+1) =
      (canonical n (col n (col (n+1) x).val) (col n (col (n+1) y).val)).val at step
    rw [col_proj (Nat.le_succ n),col_proj (Nat.le_succ n)] at step
    rw [step]
    exact ih le

theorem atTop (r k : Nat) : k%(canonicalRank r+1)=canonicalRank r ↔ 2^r ∣ k+1 := by
  rw [← canonical_size, Nat.dvd_iff_mod_eq_zero, succ_mod_fold]
  have h : k%(canonicalRank r+1) < canonicalRank r+1 := Nat.mod_lt k (Nat.zero_lt_succ (canonicalRank r))
  constructor
  · intro eq; rw [eq,Nat.mod_self]
  · intro eq
    by_cases lt : k%(canonicalRank r+1)+1 < canonicalRank r+1
    · rw [Nat.mod_eq_of_lt lt] at eq; omega
    · omega

noncomputable def period (r x : Nat) := (canonicalPhase r (col r x)).period
noncomputable def level (r x : Nat) := val2 (period r x)

theorem topPeriod {r : Nat} {x : Row r} (h : x.val = canonicalRank r) :
    (canonicalPhase r x).period = 2^r := by
  have topEq : x = top (canonicalRank r) := Fin.ext h
  let S := canonicalPhase r x
  have pos := S.pos
  have terminal : canonicalRow r x (S.period-1) = canonicalRank r := by
    have q := (S.topPositive (S.period-1)).mpr
      (by rw [Nat.sub_add_cancel pos]; exact Nat.dvd_refl _)
    exact q
  unfold canonicalRow at terminal
  have te : ∀ y, canonical r x y = y := by intro y; rw [topEq, top_row (canonical_laws r)]
  rw [te] at terminal
  change (S.period-1)%(canonicalRank r+1)=canonicalRank r at terminal
  have lo := (atTop r _).mp terminal
  rw [Nat.sub_add_cancel pos] at lo
  have hi : S.period ∣ 2^r := by rw [← canonical_size]; exact S.divides
  exact Nat.le_antisymm (Nat.le_of_dvd (Nat.two_pow_pos _) hi) (Nat.le_of_dvd pos lo)

theorem phaseStep (r x : Nat) :
    period (r+1) x = period r x ∨ period (r+1) x = 2*period r x := by
  by_cases lt : (col (r+1) x).val < canonicalRank (r+1)
  · have h := canonical_phase_step r (col (r+1) x) lt
    change period (r+1) x = period r (col (r+1) x).val ∨
      period (r+1) x = 2*period r (col (r+1) x).val at h
    unfold period at *
    rw [col_proj (Nat.le_succ r)] at h
    exact h
  · have h := (col (r+1) x).isLt
    have head : (col (r+1) x).val = canonicalRank (r+1) := by omega
    have old : (col r x).val = canonicalRank r :=
      (atTop r x).mpr (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r))
        ((atTop (r+1) x).mp head))
    right
    unfold period
    rw [topPeriod head, topPeriod old, Nat.pow_succ, Nat.mul_comm]

theorem dyadEq {p i : Nat} (h : p=2^i) : p=2^val2 p := by
  rw [h,val2_pow]

theorem period_pow (r x : Nat) : period r x = 2^level r x := by
  unfold level
  induction r with
  | zero =>
    have topEq : (col 0 x).val = canonicalRank 0 := by
      have h := (col 0 x).isLt
      have s := canonical_size 0
      rw [Nat.pow_zero] at s
      omega
    exact dyadEq (topPeriod topEq)
  | succ r ih =>
    rcases phaseStep r x with eq|eq
    · rw [eq]; exact ih
    · apply dyadEq (i:=val2 (period r x)+1)
      rw [eq, Nat.pow_succ, ←ih, Nat.mul_comm]

theorem level_le (r x : Nat) : level r x ≤ r := by
  have h : period r x ∣ 2^r := by
    rw [←canonical_size]
    exact (canonicalPhase r (col r x)).divides
  have le := Nat.le_of_dvd (Nat.two_pow_pos _) h
  rw [period_pow] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem level_growth (r x : Nat) : level (r+1) x ≤ level r x + 1 := by
  have h : period (r+1) x ≤ 2 * period r x := by
    rcases phaseStep r x with eq|eq <;> omega
  rw [period_pow,period_pow,Nat.mul_comm,←Nat.pow_succ] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem sizeBound {r : Nat} (a : Row r) (lt : a.val < canonicalRank r) :
    (canonicalPhase r a).period+(a.val+1) ≤ 2^r := by
  let S := canonicalPhase r a
  have pos := S.pos
  have rise : ∀ k, k < S.period → a.val + k + 1 ≤ canonicalRow r a k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact growth (canonical_laws r) a (col r 0) lt
    | succ k ih =>
      intro hk
      have prev := ih (Nat.lt_of_succ_lt hk)
      have hy : (canonical r a (col r k)).val < canonicalRank r := by
        have h := (canonical r a (col r k)).isLt
        apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h)
        intro ht
        have d := (S.topPositive k).mp ht
        exact Nat.not_le_of_gt hk (Nat.le_of_dvd (Nat.zero_lt_succ _) d)
      have next := growth (canonical_laws r) _ (cycle a) hy
      unfold canonicalRow
      rw [natColumn_succ,recurrence (canonical_laws r)]
      change a.val + k + 1 ≤ (canonical r a (col r k)).val at prev
      unfold col at *
      omega
  have endpt := rise (S.period-1) (by omega)
  have hi : canonicalRow r a (S.period-1) < canonicalRank r+1 :=
    (canonical r a (col r (S.period-1))).isLt
  change S.period+(a.val+1) ≤ 2^r
  rw [←canonical_size]
  omega

theorem level_full (r x : Nat) : level r x = r ↔ r ≤ val2 (x+1) := by
  rw [val2_dvd (Nat.zero_lt_succ x),← atTop]
  change level r x = r ↔ (col r x).val = canonicalRank r
  constructor
  · intro eq
    have hi := (col r x).isLt
    apply Nat.le_antisymm (Nat.le_of_lt_succ hi)
    apply Nat.le_of_not_gt
    intro lt
    have h := sizeBound _ lt
    change period r x + ((col r x).val+1) ≤ 2^r at h
    rw [period_pow, eq] at h
    omega
  · intro eq
    unfold level period
    rw [topPeriod eq, val2_pow]

noncomputable def critical {n : Nat} (x : Row n) := val2 (x.val+1)
noncomputable def pLevel {n : Nat} (x : Row n) (r : Nat) := level r x.val
def rep (n h : Nat) : Row n := col n (2^h-1)

theorem range {n : Nat} (x : Row n) : x.val+1 ≤ 2^n := by
  rw [←canonical_size]
  exact x.isLt

theorem fill (n : Nat) {q : Nat} (pos : 0 < q) (le : q ≤ 2^n) :
    (col n (q-1)).val+1=q := by
  rw [col_val,canonical_size,Nat.mod_eq_of_lt (by omega : q-1<2^n)]
  omega

theorem critical_le {n : Nat} (x : Row n) : critical x ≤ n := by
  have d := (val2_dvd (Nat.zero_lt_succ x.val) (critical x)).mp (Nat.le_refl _)
  have le := Nat.le_trans (Nat.le_of_dvd (Nat.zero_lt_succ x.val) d) (range x)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem rep_critical {n h : Nat} (le : h ≤ n) : critical (rep n h) = h := by
  unfold critical rep
  rw [fill n (Nat.two_pow_pos h) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr le),
    val2_pow]

theorem critical_proper {n : Nat} (x : Row n) :
    critical x < n ↔ x ≠ top (canonicalRank n) := by
  have ht : n ≤ critical x ↔ x = top (canonicalRank n) := by
    unfold critical
    rw [val2_dvd (Nat.zero_lt_succ _),←atTop,Nat.mod_eq_of_lt x.isLt]
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  exact ⟨fun lt h => Nat.not_le_of_gt lt (ht.mpr h),
    fun ne => Nat.lt_of_not_ge (fun h => ne (ht.mp h))⟩

theorem test {n : Nat} (x y : Row n) (r : Nat) (le : r ≤ n) :
    r ≤ critical (canonical n x y) ↔ pLevel x r ≤ critical y := by
  unfold critical pLevel
  rw [val2_dvd (Nat.zero_lt_succ _),←atTop]
  have pp := read_proj le x.val y.val
  unfold readAt at pp
  rw [col_id,col_id] at pp
  rw [pp]
  change canonicalRow r (col r x.val) y.val = canonicalRank r+1-1 ↔ _
  rw [(canonicalPhase r (col r x.val)).topPositive,
      val2_dvd (Nat.zero_lt_succ _)]
  change period r x.val ∣ y.val+1 ↔ _
  rw [period_pow]

theorem row_bound {n : Nat} (x : Row n) (lt : x.val+1 < 2^n) :
    2^pLevel x n + (x.val+1) ≤ 2^n := by
  have h : x.val < canonicalRank n := by
    rw [←canonical_size] at lt
    omega
  unfold pLevel
  rw [←period_pow]
  unfold period
  rw [col_id]
  exact sizeBound x h

noncomputable def action (n : Nat) := act critical (canonical n) (rep n)
def gen (n : Nat) : Row n := first (canonicalRank n)
def rightPower (n l : Nat) := LaverCopy.Laws.right (canonical n) (gen n) l

theorem actionLaws (n : Nat) :
    LaverCopy.Laws n critical (action n) (canonical n) :=
  rankAction (rep:=rep n) (e:=pLevel) critical_le (fun _ h => rep_critical h)
    test (fun x r _ => level_le r x.val)
    (fun x r _ => level_growth r x.val)
    (fun x r _ => level_full (r+1) x.val)
    (fun x y z => ((canonical_laws n).ld x y z).symm)

theorem clip {n : Nat} (x : Row n) (h : Nat) (le : h ≤ n) :
    action n x h < n ↔ h < pLevel x n := by
  have eq := test x (rep n h) n (Nat.le_refl _)
  rw [rep_critical le] at eq
  exact ⟨fun lt => Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt lt (eq.mpr ge)),
    fun lt => Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt lt (eq.mp ge))⟩

theorem generator_period (n : Nat) : (firstPhase n).period = 2^pLevel (gen n) n := by
  unfold pLevel
  rw [←period_pow]
  unfold period
  rw [col_id]
  rfl

/-- A live right power forces at least this many distinct critical indices
below its own. No trace realization hypothesis. -/
theorem proper (n l : Nat) (live : rightPower n l ≠ top (canonicalRank n)) :
    g l ≤ critical (rightPower n l) :=
  (actionLaws n).amplifier (gen n) l ((critical_proper _).mpr live)

/-- For an arbitrary canonical table we need one extra live step for
a strict bound on the period itself. -/
theorem ordinary (n l : Nat) (live : rightPower n (l+1) ≠ top (canonicalRank n)) :
    2^g l < (firstPhase n).period := by
  rw [generator_period]
  apply twoStrict
  exact (actionLaws n).arbitrary (gen n) l _ (clip (gen n)) ((critical_proper _).mpr live)

universe u

/-- At a realized critical endpoint, exact clipping replaces the extra
live step. Only the non-finite order and realization data are parameters. -/
theorem ranked (n l : Nat) {Y : Type u} (rel : Y → Y → Prop)
    (trans : ∀ a b d, rel a b → rel b d → rel a d)
    (C : Row n → Y) (F : Row n → Y → Y) (cutoff : Y)
    (order : ∀ x y z, y ≠ top (canonicalRank n) → z ≠ top (canonicalRank n) →
      (rel (F x (C y)) (F x (C z)) ↔ rel (C y) (C z)))
    (clipped : ∀ x y, y ≠ top (canonicalRank n) →
      (canonical n x y = top (canonicalRank n) ↔ rel cutoff (F x (C y))))
    (topRefl : rel cutoff cutoff)
    (live : rightPower n l ≠ top (canonicalRank n))
    (last : F (gen n) (C (rightPower n l)) = cutoff) :
    2^g l ≤ (firstPhase n).period := by
  rw [generator_period]
  apply Nat.pow_le_pow_right (by decide)
  apply rankedAmplifier (rep:=rep n) (e:=pLevel) critical_le (fun _ h => rep_critical h)
    test (fun x r _ => level_le r x.val)
    (fun x r _ => level_growth r x.val)
    (fun x r _ => level_full (r+1) x.val)
    (fun x y z => ((canonical_laws n).ld x y z).symm)
    (fun x => x.val+1) (fun q pos le => ⟨_, fill n pos le⟩)
    (fun x h _ d => (val2_dvd (Nat.zero_lt_succ x.val) h).mpr d)
    row_bound rel trans C F cutoff
    (fun x y z hy hz => order x y z ((critical_proper y).mp hy) ((critical_proper z).mp hz))
    _ topRefl (gen n) l ((critical_proper _).mpr live) last
  intro x y hy
  rw [← clipped x y ((critical_proper y).mp hy)]
  exact ⟨fun ge => Classical.byContradiction
          (fun ne => Nat.not_le_of_gt ((critical_proper _).mpr ne) ge),
    fun eq => Nat.le_of_not_gt (fun lt => (critical_proper _).mp lt eq)⟩

/-- Depth-six ordinary witness; the kernel proof uses monotonicity and
the symbolic growth theorem, not a generated table of this size. -/
theorem million (n m : Nat) (hm : m ≤ 1000000) (live : rightPower n 6 ≠ top (canonicalRank n)) :
    2^m < (firstPhase n).period :=
  Nat.lt_trans (twoStrict (Nat.lt_of_le_of_lt hm depthFive)) (ordinary n 5 live)

#check proper
#check ordinary
#check million
#check ranked
#print axioms actionLaws
#print axioms proper
#print axioms ordinary
#print axioms ranked
#print axioms million

end LaverCopy.Canonical

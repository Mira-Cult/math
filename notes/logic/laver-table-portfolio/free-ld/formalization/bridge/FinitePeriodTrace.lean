import Std

namespace LaverGap

/-- A coherent residue sequence. Its projections are modulo powers of two.
The coherence equality at equal levels implies each projection is normalized. -/
def Coherent (x : Nat → Nat) : Prop :=
  ∀ m n, m ≤ n → x n % (2^m) = x m

/-- A sequence has finite valuation r exactly when it vanishes at cuts ≤ r. -/
def HasRank (x : Nat → Nat) (r : Nat) : Prop :=
  ∀ n, x n = 0 ↔ n ≤ r

structure PeriodTrace where
  p : Nat → Nat
  row : Nat → Nat → Nat
  bounded : ∀ n, p n ≤ n
  mono : ∀ m n, m ≤ n → p m ≤ p n
  step : ∀ n, p (n+1) ≤ p n + 1
  periodic : ∀ n x y, x % (2^(p n)) = y % (2^(p n)) → row n x = row n y
  zero : ∀ n x, row n x = 0 ↔ x % (2^(p n)) = 0

/-- The first crossing of r occurs from level j to j+1. This specifies the
action by its finite witness, not by assuming its existence. -/
def Crossing (P : PeriodTrace) (r j : Nat) : Prop :=
  P.p j ≤ r ∧ r < P.p (j+1)

theorem crossing_iff (P : PeriodTrace) {r j : Nat} (h : Crossing P r j) :
    ∀ n, P.p n ≤ r ↔ n ≤ j := by
  intro n
  constructor
  · intro hp
    by_cases hnj : n ≤ j
    · exact hnj
    · have hm := P.mono (j+1) n (by omega)
      have h' := h.2
      omega
  · intro hn
    exact Nat.le_trans (P.mono n j hn) h.1

theorem crossing_exact (P : PeriodTrace) {r j : Nat} (h : Crossing P r j) :
    P.p j = r ∧ P.p (j+1) = r+1 := by
  have hstep := P.step j
  have h0 := h.1
  have h1 := h.2
  omega

theorem crossing_unique (P : PeriodTrace) {r j k : Nat}
    (hj : Crossing P r j) (hk : Crossing P r k) : j = k := by
  have h1 := (crossing_iff P hj k).1 hk.1
  have h2 := (crossing_iff P hk j).1 hj.1
  omega

/-- Strict increase of the action from one-step period-exponent growth. -/
theorem crossing_strict (P : PeriodTrace) {r s j k : Nat}
    (hj : Crossing P r j) (hk : Crossing P s k) (hrs : r < s) : j < k := by
  by_cases h : j < k
  · exact h
  · have hm := P.mono (k+1) (j+1) (by omega)
    have h1 := (crossing_exact P hj).2
    have h2 := (crossing_exact P hk).2
    omega

/-- Existence of a crossing follows from a witnessed period above the input
rank; no choice of an inverse-limit action is assumed. -/
theorem crossing_exists (P : PeriodTrace) (r N : Nat) (hN : r < P.p N) :
    ∃ j, Crossing P r j := by
  induction N with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (P.bounded 0) (Nat.zero_le r)) hN)
  | succ N ih =>
    by_cases h : r < P.p N
    · exact ih h
    · exact ⟨N, Nat.le_of_not_gt h, hN⟩

/-- At the output cut j of the action, equality of input projections at cut r
is transported to equality of the output rows. -/
theorem trace_transport (P : PeriodTrace) {r j : Nat}
    (h : Crossing P r j) {x y : Nat → Nat}
    (hx : Coherent x) (hy : Coherent y) (hxy : x r = y r) :
    P.row j (x j) = P.row j (y j) := by
  apply P.periodic
  rw [hx _ _ (P.bounded j), hy _ _ (P.bounded j)]
  rw [← hx _ _ h.1, ← hy _ _ h.1, hxy]

/-- Row zero-output test transports the valuation of any coherent input to
the same crossing rank, not just the representative power of two. -/
theorem rank_transport (P : PeriodTrace) {r j : Nat}
    (h : Crossing P r j) {x : Nat → Nat}
    (hx : Coherent x) (hr : HasRank x r) :
    HasRank (fun n => P.row n (x n)) j := by
  intro n
  rw [P.zero, hx _ _ (P.bounded n), hr (P.p n), crossing_iff P h n]

/-- Finite LL identity implies the action transport equation once each
projected action has a finite crossing witness and all input/output rows
being used are coherent. This is a conditional algebraic step, not a
construction of Laver rows. -/
theorem rank_unique {x : Nat → Nat} {r s : Nat}
    (hr : HasRank x r) (hs : HasRank x s) : r = s := by
  have h0 := (hr s).1 ((hs s).2 (Nat.le_refl _))
  have h1 := (hs r).1 ((hr r).2 (Nat.le_refl _))
  omega

theorem action_braid_rank (A B C : PeriodTrace)
    {r ra rb rca rab : Nat}
    (hA : Crossing A r ra) (hB : Crossing B r rb)
    (hC : Crossing C ra rca) (hAB : Crossing A rb rab)
    {x : Nat → Nat} (hx : Coherent x) (hr : HasRank x r)
    (hAx : Coherent (fun n => A.row n (x n)))
    (hBx : Coherent (fun n => B.row n (x n)))
    (hld : ∀ n, C.row n (A.row n (x n)) = A.row n (B.row n (x n))) :
    rca = rab := by
  have hAr := rank_transport A hA hx hr
  have hBr := rank_transport B hB hx hr
  have hCAr := rank_transport C hC hAx hAr
  have hABr := rank_transport A hAB hBx hBr
  have hsame : (fun n => C.row n (A.row n (x n))) =
      (fun n => A.row n (B.row n (x n))) := funext hld
  rw [hsame] at hCAr
  exact rank_unique hCAr hABr

def GoodPeriods (P : PeriodTrace) : Prop :=
  ∀ r, ∃ n, r < P.p n

def powerResidue (r n : Nat) : Nat := 2^r % 2^n

theorem power_coherent (r : Nat) : Coherent (powerResidue r) := by
  intro m n h
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem power_rank (r : Nat) : HasRank (powerResidue r) r := by
  intro n
  change 2^r % 2^n = 0 ↔ n ≤ r
  constructor
  · intro hz
    by_cases h : n ≤ r
    · exact h
    · have hp : 0 < (2:Nat)^r := Nat.pow_pos (by decide)
      have hn : n = r+1+(n-(r+1)) := by omega
      have hlt : (2:Nat)^r < 2^n := by
        calc
          (2:Nat)^r < 2^r * 2 := by omega
          _ ≤ 2^r * 2 * 2^(n-(r+1)) :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          _ = 2^(r+1+(n-(r+1))) := by rw [Nat.pow_add, Nat.pow_succ]
          _ = 2^n := congrArg (fun k : Nat => 2^k) hn.symm
      have hmod := Nat.mod_eq_of_lt hlt
      rw [hmod] at hz
      omega
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)

/-- Closure of unbounded periods under the pointwise LD relation.  This
derives goodness of C rather than assuming an action for C at the start.
The two row-coherence premises and pointwise LD premise are to be supplied
by the actual finite tables. -/
theorem good_periods_app (A B C : PeriodTrace)
    (ha : GoodPeriods A) (hb : GoodPeriods B)
    (hAcoh : ∀ x, Coherent x → Coherent (fun n => A.row n (x n)))
    (hBcoh : ∀ x, Coherent x → Coherent (fun n => B.row n (x n)))
    (hld : ∀ n x, C.row n (A.row n x) = A.row n (B.row n x)) :
    GoodPeriods C := by
  intro r
  let x := powerResidue r
  obtain ⟨nA, hnA⟩ := ha r
  obtain ⟨a, hca⟩ := crossing_exists A r nA hnA
  obtain ⟨nB, hnB⟩ := hb r
  obtain ⟨b, hcb⟩ := crossing_exists B r nB hnB
  obtain ⟨nAB, hnAB⟩ := ha b
  obtain ⟨c, hcc⟩ := crossing_exists A b nAB hnAB
  have hx : Coherent x := power_coherent r
  have hr : HasRank x r := power_rank r
  have hAr := rank_transport A hca hx hr
  have hBr := rank_transport B hcb hx hr
  have hABr := rank_transport A hcc (hBcoh x hx) hBr
  have hne : C.row (c+1) (A.row (c+1) (x (c+1))) ≠ 0 := by
    rw [hld]
    intro hz
    have := (hABr (c+1)).1 hz
    omega
  have hbound : r ≤ a := by
    have hp := A.bounded (a+1)
    have hh := hca.2
    omega
  exact ⟨c+1, by
    by_cases h : C.p (c+1) ≤ r
    · have hc : C.p (c+1) ≤ a := Nat.le_trans h hbound
      have hzero : C.row (c+1) (A.row (c+1) (x (c+1))) = 0 := by
        apply (C.zero _ _).2
        rw [hAcoh x hx _ _ (C.bounded (c+1))]
        exact (hAr (C.p (c+1))).2 hc
      exact False.elim (hne hzero)
    · omega⟩

#print axioms good_periods_app
#print axioms trace_transport
#print axioms rank_transport
#print axioms action_braid_rank
end LaverGap

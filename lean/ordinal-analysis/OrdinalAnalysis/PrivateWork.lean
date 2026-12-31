import OrdinalAnalysis.Notation
set_option autoImplicit false
namespace OrdinalAnalysis.PrivateWork
universe u v

/-- At (s,0) the public question at s is exposed. A reply chooses
a genuine child t and incurs the given finite delay. At (s,k+1)
the only step is a private instruction decreasing k. -/
inductive Step {State : Type u} (child : State → State → Prop)
    (delay : State → State → Nat) : State × Nat → State × Nat → Prop where
  | reply {s t} : child t s → Step child delay (t, delay t s) (s,0)
  | tick (s : State) (k : Nat) : Step child delay (s,k) (s,k+1)

/-- The actual expansion is well-founded: induct first on the query tree,
then on the remaining private work. No uniform numerical delay bound. -/
theorem wf {State : Type u} {child : State → State → Prop}
    (h : WellFounded child) (delay : State → State → Nat) :
    WellFounded (Step child delay) := by
  constructor
  rintro ⟨s,k⟩
  induction s using h.induction generalizing k with
  | h s ih =>
    induction k with
    | zero =>
      constructor
      intro t ht
      cases ht with
      | reply ht => exact ih _ ht _
    | succ k ik =>
      constructor
      intro t ht
      cases ht with
      | tick => exact ik

def advance {Rank : Type v} (succ : Rank → Rank) (k : Nat) (a : Rank) : Rank :=
  Nat.rec a (fun _ x => succ x) k

theorem at_private {State : Type u} {Rank : Type v}
    {child : State → State → Prop} {delay : State → State → Nat}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {r : State × Nat → Rank}
    (R : Capability.Calibration.RankRecursion (Step child delay) le succ r)
    (refl : ∀ a, le a a) (s : State) (k : Nat) :
    RankEquivalence le (r (s,k+1)) (succ (r (s,k))) := by
  constructor
  · apply (R.exact (s,k+1) _).mpr
    intro t ht
    cases ht
    exact refl _
  · exact (R.exact (s,k+1) _).mp (refl _) _ (.tick s k)

theorem rank_delay_mono {State : Type u} {Rank : Type v}
    {child : State → State → Prop} {delay : State → State → Nat}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {r : State × Nat → Rank}
    (R : Capability.Calibration.RankRecursion (Step child delay) le succ r)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (inflation : ∀ a, le a (succ a)) (s : State) (k : Nat) :
    le (r (s,0)) (r (s,k)) := by
  induction k with
  | zero => exact refl _
  | succ k ih =>
    exact trans _ _ _ (trans _ _ _ ih (inflation _)) (at_private R refl s k).backward

/-- The finite-work proposition, as a rank-algebra theorem.
M is left multiplication by omega when ranks are ordinals.
The only arithmetic requirements on M are monotonicity and the
ordinal inequality M(a)+k ≤ M(a+1) for every finite k.
The rank assignments must satisfy the independent genuine
upper-cut recursion for their respective step relations. -/
theorem rank_bounds {State : Type u} {Rank : Type v}
    {child : State → State → Prop} {delay : State → State → Nat}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rho : State → Rank} {r : State × Nat → Rank}
    (R : Capability.Calibration.RankRecursion child le succ rho)
    (E : Capability.Calibration.RankRecursion (Step child delay) le succ r)
    (h : WellFounded child)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (inflation : ∀ a, le a (succ a))
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (M : Rank → Rank)
    (Mmono : ∀ a b, le a b → le (M a) (M b))
    (finite : ∀ a k, le (advance succ k (M a)) (M (succ a))) :
    ∀ s, le (rho s) (r (s,0)) ∧ ∀ k, le (r (s,k)) (advance succ k (M (rho s))) := by
  intro s
  induction s using h.induction with
  | h s ih =>
    constructor
    · apply (R.exact s _).mpr
      intro t ht
      have lower := (ih t ht).1
      have late := rank_delay_mono E refl trans inflation t (delay t s)
      have before := (E.exact (s,0) (r (s,0))).mp (refl _) (t,delay t s) (.reply ht)
      exact trans _ _ _ (mono _ _ (trans _ _ _ lower late)) before
    · intro k
      induction k with
      | zero =>
        apply (E.exact (s,0) _).mpr
        intro u hu
        cases hu with
        | reply ht =>
          rename_i t
          have upper := (ih t ht).2 (delay t s)
          have ordinal := finite (rho t) (delay t s+1)
          have before := (R.exact s (rho s)).mp (refl _) t ht
          exact trans _ _ _ (mono _ _ upper) (trans _ _ _ ordinal (Mmono _ _ before))
      | succ k ik =>
        exact trans _ _ _ (at_private E refl s k).forward (mono _ _ ik)
/-- Finite launch delay adds the successor k times on the right;
this is an exact rank equivalence, not only a bound. -/
theorem exact_delay {State : Type u} {Rank : Type v}
    {child : State → State → Prop} {delay : State → State → Nat}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {r : State × Nat → Rank}
    (R : Capability.Calibration.RankRecursion (Step child delay) le succ r)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b)) :
    ∀ s k, RankEquivalence le (r (s,k)) (advance succ k (r (s,0))) := by
  intro s k
  induction k with
  | zero => exact ⟨refl _,refl _⟩
  | succ k ih =>
    have h := at_private R refl s k
    exact ⟨trans _ _ _ h.forward (mono _ _ ih.forward),
      trans _ _ _ (mono _ _ ih.backward) h.backward⟩

theorem unchanged_of_absorption {State : Type u} {Rank : Type v}
    {child : State → State → Prop} {delay : State → State → Nat}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rho : State → Rank} {r : State × Nat → Rank}
    (R : Capability.Calibration.RankRecursion child le succ rho)
    (E : Capability.Calibration.RankRecursion (Step child delay) le succ r)
    (h : WellFounded child)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (inflation : ∀ a, le a (succ a))
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (M : Rank → Rank)
    (Mmono : ∀ a b, le a b → le (M a) (M b))
    (finite : ∀ a k, le (advance succ k (M a)) (M (succ a)))
    (s : State) (absorbs : M (rho s) = rho s) :
    RankEquivalence le (r (s,0)) (rho s) := by
  have h := rank_bounds R E h refl trans inflation mono M Mmono finite s
  have h0 := h.2 0
  change le (r (s,0)) (M (rho s)) at h0
  rw [absorbs] at h0
  exact ⟨h0,h.1⟩
#print axioms exact_delay
#print axioms unchanged_of_absorption

#print axioms wf
#print axioms at_private
#print axioms rank_delay_mono
#print axioms rank_bounds
end OrdinalAnalysis.PrivateWork

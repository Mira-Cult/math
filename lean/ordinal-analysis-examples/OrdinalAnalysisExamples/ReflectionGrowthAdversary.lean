import OrdinalAnalysis.ReflectionGrowth

/-! # Generic growth and reflection negative controls

These witnesses concern arbitrary certified rosters, not an independent
ordinal construction. They prevent totality/reflection, eventual growth,
or isolated finite feasibility from being mistaken for the missing
mathematical connection to an intrinsic ordinal grammar.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.ReflectionGrowthAdversary

open Capability

def maxPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (maxPrefix f n) (f (n+1))

theorem leMaxPrefix (f : Nat → Nat) (n i : Nat) (hi : i ≤ n) :
    f i ≤ maxPrefix f n := by
  induction n with
  | zero =>
    have e : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    change f i ≤ max (maxPrefix f n) (f (n+1))
    rcases Nat.eq_or_lt_of_le hi with e|lt
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ lt)) (Nat.le_max_left _ _)

def boundingClock (values : Nat → Nat → Nat) (n : Nat) : Nat :=
  maxPrefix (fun e => maxPrefix (values e) n) n + 1

/-- A completely generic countable-family diagonal clock. All of its
mathematical output functions here are given; realizability and
certified soundness are not inferred. -/
theorem genericDominance (certified : Nat → Prop) (values : Nat → Nat → Nat) :
    Strength.ProvablyTotalDominance certified values (boundingClock values) where
  dominates e _ := by
    refine ⟨e,fun n hn => ?_⟩
    unfold boundingClock
    exact Nat.lt_succ_of_le (Nat.le_trans (leMaxPrefix (values e) n n (Nat.le_refl n))
      (leMaxPrefix (fun j => maxPrefix (values j) n) n e hn))

def CertifiedTotal (certified : Nat → Prop) (runs : Nat → Nat → Nat → Prop) : Prop :=
  ∀ e, certified e → ∀ x, ∃ y, runs e x y

/-- At stage n, require outputs on the entire n by n square of
certified programs and inputs. This avoids a vacuous restriction to
only large program/input pairs. -/
def feasible (certified : Nat → Prop) (runs : Nat → Nat → Nat → Prop)
    (n m : Nat) : Prop :=
  ∀ e x, e ≤ n → x ≤ n → certified e → ∃ y, runs e x y ∧ y < m

def leastClock (certified : Nat → Prop) (runs : Nat → Nat → Nat → Prop)
    (n m : Nat) : Prop :=
  feasible certified runs n m ∧ ∀ k, k < m → ¬ feasible certified runs n k

theorem least_exists {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,hp⟩ := small
      exact ih k hk hp
    · exact ⟨n,hn,fun k hk hp => small ⟨k,hk,hp⟩⟩

theorem leastClockUnique {certified : Nat → Prop} {runs : Nat → Nat → Nat → Prop}
    {n a b : Nat} (ha : leastClock certified runs n a)
    (hb : leastClock certified runs n b) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · exact False.elim (hb.2 _ h ha.1)
  · exact h
  · exact False.elim (ha.2 _ h hb.1)

/-- Exact totality equivalence of the generic finite-output roster
clock with truth of the individually certified totality claims. -/
theorem clockTotalIff (certified : Nat → Prop) (runs : Nat → Nat → Nat → Prop) :
    (∀ n, ∃ m, leastClock certified runs n m) ↔ CertifiedTotal certified runs := by
  classical
  constructor
  · intro total e he x
    obtain ⟨m,hm⟩ := total (max e x)
    obtain ⟨y,hy,_⟩ := hm.1 e x (Nat.le_max_left _ _) (Nat.le_max_right _ _) he
    exact ⟨y,hy⟩
  · intro total n
    let values : Nat → Nat → Nat := fun e x =>
      if h : certified e then Classical.choose (total e h x) else 0
    apply least_exists
    refine ⟨boundingClock values n,?_⟩
    intro e x he hx cert
    refine ⟨values e x,?_,?_⟩
    · simp only [values,dite_eq_left cert]
      exact Classical.choose_spec (total e cert x)
    · unfold boundingClock
      exact Nat.lt_succ_of_le (Nat.le_trans (leMaxPrefix (values e) n x hx)
        (leMaxPrefix (fun j => maxPrefix (values j) n) n e he))

/-- Each actual output is below the least stage clock, not merely a
selected output of a nondeterministic graph. -/
theorem actualDominates {certified : Nat → Prop} {runs : Nat → Nat → Nat → Prop}
    (functional : ∀ e x a b, runs e x a → runs e x b → a=b)
    {e n m v : Nat} (cert : certified e) (he : e≤n)
    (hm : leastClock certified runs n m) (hv : runs e n v) : v<m := by
  obtain ⟨w,hw,lt⟩ := hm.1 e n he (Nat.le_refl n) cert
  rw [functional e n v w hv hw]
  exact lt

/-- The higher reflection control uses a finite first-failure roster
against each real. It is generic even when the roster is just a proof
listing, so the level of reflection does not certify provenance. -/
def allStreamFeasible (certified : Nat → Prop) (edge : Nat → Nat → Nat → Prop) : Prop :=
  ∀ h (stream : Nat → Nat), ∃ q, ∀ e, e≤h → certified e →
    ∃ i, i<q ∧ ¬ edge e (stream (i+1)) (stream i)

def certifiedNoDescent (certified : Nat → Prop) (edge : Nat → Nat → Nat → Prop) : Prop :=
  ∀ e, certified e → ∀ stream : Nat → Nat,
    ∃ i, ¬ edge e (stream (i+1)) (stream i)

theorem allStreamIff (certified : Nat → Prop) (edge : Nat → Nat → Nat → Prop) :
    allStreamFeasible certified edge ↔ certifiedNoDescent certified edge := by
  classical
  constructor
  · intro h e cert stream
    obtain ⟨q,hq⟩ := h e stream
    obtain ⟨i,_,hn⟩ := hq e (Nat.le_refl e) cert
    exact ⟨i,hn⟩
  · intro h n stream
    let failure : Nat → Nat := fun e =>
      if cert : certified e then Classical.choose (h e cert stream) else 0
    refine ⟨maxPrefix failure n + 1,fun e he cert => ?_⟩
    refine ⟨failure e,Nat.lt_succ_of_le (leMaxPrefix failure n e he),?_⟩
    simp only [failure,dite_eq_left cert]
    exact Classical.choose_spec (h e cert stream)

/-- Every finite stage has a witness, yet no compatible family:
retaining a fixed old label is incompatible with the growing bound. -/
def isolatedValid (n m : Nat) : Prop := n ≤ m
def retainLabel (_n a b : Nat) : Prop := a=b

theorem stageFeasible : Strength.StageFeasibility isolatedValid :=
  ⟨fun n => ⟨n,Nat.le_refl n⟩⟩

theorem noCoherence : ¬ Nonempty (Strength.StageCoherence isolatedValid retainLabel) := by
  rintro ⟨H⟩
  have fixed : ∀ n, H.select n = H.select 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (H.coherent n).symm.trans ih
  have bad := H.legal (H.select 0+1)
  change H.select 0+1 ≤ H.select (H.select 0+1) at bad
  rw [fixed (H.select 0+1)] at bad
  omega

/-- Adding arbitrary inert cost to exactly the same valid witness
changes the exact least cost while preserving all-stage feasibility. -/
theorem arbitraryReceiptCost (padding : Nat → Nat) :
    Resource.LeastWitnessCost (fun (_ : Nat) (_c : Unit) => True)
      (fun h _ => padding h) (fun h => some (padding h)) where
  someExact h m := by
    constructor
    · intro he
      have eq := Option.some.inj he
      subst m
      exact ⟨⟨(),trivial,rfl⟩,fun _ _ => Nat.le_refl _⟩
    · rintro ⟨⟨_,_,e⟩,_⟩
      exact congrArg some e
  noneExact _ := by simp

end OrdinalAnalysis.ReflectionGrowthAdversary
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.genericDominance
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.clockTotalIff
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.actualDominates
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.allStreamIff
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.noCoherence
#print axioms OrdinalAnalysis.ReflectionGrowthAdversary.arbitraryReceiptCost

module

public import Krzyz.Main
public import Krzyz.GraphHeight
public import Krzyz.Exclusion
public import Krzyz.Representatives
public import Krzyz.CoeffMoment
public import Krzyz.GraphSlit
public import Krzyz.Profile

/-!
# The selected graph and a reduction to data on one period

This step constructs the extremal atomic measure, the primary
boundary curve and the N intervals with a single pole in each.
The additional parameters concern the moment identities, comparison
with the model and rigidity when comparison is tight.
-/

open Set Complex
@[expose] public section
noncomputable section
namespace Krzyz

variable {N n : ℕ} {f : ℂ → ℂ}
namespace Phase

def Graph.of_circle (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hc : ∀ z, slope a n z = 0 → ‖z‖ = 1) : Graph a n where
  hn := hn
  hN := hN
  circle := hc
  w := verticalHeight hn hN a
  cont := verticalHeight_continuous hn hN a
  per := verticalHeight_periodic hn hN a
  nonneg := verticalHeight_nonneg hn hN a
  regular := verticalHeight_regular hn hN a
  real := verticalHeight_crosses hn hN a
  sign := fun _ => verticalHeight_signs hn hN a
  active := verticalHeight_pos_iff hn hN a

end Phase

/-- The period-level inputs to the deficit and the rigidity argument. -/
structure PeriodData (o : Optimal n N) where
  p : Period N
  moments : p.Moments n ‖coeff n o.f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary o.a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)

def PeriodData.selected {o : Optimal n N} (d : PeriodData o) : Selected n N :=
  ⟨o.f, o.extremal, o.normalized, o.a, o.maximal, d.p, d.moments,
   d.comparison, d.patches, d.matchArcs⟩

def PeriodConstruction (n : ℕ) : Prop :=
  ∀ {N : ℕ}, N ≤ n → ∀ (o : Optimal n N) (g : Phase.Graph o.a n),
    g.Reps → Nonempty (PeriodData o)

theorem phase_of_period (hn : 1 ≤ n) (hp : PeriodConstruction n) : PhaseConstruction n := by
  intro N hN hle hd hmin
  obtain ⟨o⟩ := exists_optimal hn hN hle hd hmin
  let g := Phase.Graph.of_circle o.a hn hN o.circle
  obtain ⟨s⟩ := g.nonempty_reps
  obtain ⟨d⟩ := hp hle o g s
  exact ⟨d.selected⟩

theorem conjecture_of_period
    (attainment : ∀ n : ℕ, 2 ≤ n → Published.Attainment n)
    (representation : ∀ n : ℕ, 2 ≤ n → Published.Representation n)
    (periods : ∀ n : ℕ, 2 ≤ n → PeriodConstruction n) : Conjecture :=
  conjecture_of_phase attainment representation fun n hn =>
    phase_of_period (by omega) (periods n hn)

end Krzyz

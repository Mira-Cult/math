import BeeperPA.Spec
import BeeperPA.Ordinal
import BeeperPA.PATrace
import BeeperPA.PAControls
import BeeperPA.PAOrdinalAnalysis
import BeeperPA.WormEngine

/-!
# Machine-Agnostic Master Engine for PA-Unprovable Beeping Turing Machines

Combines the four standalone Lean `v4.33.1` (`import Init` only) pillars:
1. **`PATrace`**: Exact semantic faithfulness of the uniform Gödel-`β` trace formulas
   `beepAtForm`, `beepsInfinitelyOftenForm`, `seenByForm`, and `beepsInfinitelyManyTimesForm`.
2. **`PAControls`**: Standard-model soundness (`pa_sound`), consistency (`pa_consistent`),
   and positive deductive controls (`pa_derives_trivial_beeper`, `pa_derives_finite_beep`).
3. **`PAOrdinalAnalysis`**: Unconditional Schütte–Buchholz infinitary cut-elimination below `ε₀`
   and Fast-Growing Hierarchy (`Ordinal.E0.F`) witness bounds over `Spec.PA.Derives`.
4. **`WormEngine`**: Parameterized Beklemishev–Kapila padded-worm `< ε₀` battle termination
   and `LEMMA G` Hardy growth (`Worm.SimulatesPaddedWorm` and `Worm.SimulatesWorm`).

Any Turing machine `(M, qBeep)` equipped with `sim : Worm.SimulatesPaddedWorm M qBeep`
(covering `M_51`, `M_50..38`, `M_37..34`, `M_33..30`, and any further variable-padding variant)
automatically satisfies both true infinite beeping and full first-order PA independence of
`beepsInfinitelyOftenForm M qBeep` and `beepsInfinitelyManyTimesForm M qBeep`.
-/

set_option autoImplicit false

namespace BeeperPA

/-! ## 1. Master Theorems for General Padded-Worm Machines (`M_51 .. M_30`) -/

/-- Any machine simulating a padded Beklemishev–Kapila worm beeps infinitely often. -/
theorem padded_worm_beeps_infinitely_often
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    Spec.BeepsInfinitelyOften M qBeep :=
  sim.beepsInfinitelyOften

/-- Any machine simulating a padded Beklemishev–Kapila worm beeps infinitely many times. -/
theorem padded_worm_beeps_infinitely_many_times
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    Spec.BeepsInfinitelyManyTimes M qBeep :=
  sim.beepsInfinitelyManyTimes

/-- The PA sentence `beepsInfinitelyOftenForm M qBeep` is true in the standard model `ℕ`. -/
theorem padded_worm_infinitely_often_sentence_true
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyOftenForm M qBeep) :=
  (beepsInfinitelyOftenForm_exact M qBeep).mpr sim.beepsInfinitelyOften

/-- The PA sentence `beepsInfinitelyManyTimesForm M qBeep` is true in the standard model `ℕ`. -/
theorem padded_worm_infinitely_many_times_sentence_true
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyManyTimesForm M qBeep) :=
  (beepsInfinitelyManyTimesForm_exact M qBeep).mpr sim.beepsInfinitelyManyTimes

/-- **PA Unprovability (`beepsInfinitelyOftenForm`)**:
    First-order Peano Arithmetic cannot prove `M` beeps infinitely often. -/
theorem padded_worm_pa_not_derives_infinitely_often
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M qBeep) := by
  refine pa_unprovable_infinitely_often M qBeep
    (fun t env ht hholds => (beepAtForm_exact M qBeep t env ht).mp hholds)
    (fun α => ?_)
  obtain ⟨b, _, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  have hN1 : 1 ≤ N :=
    Nat.le_trans (by omega : 1 ≤ sim.restartIdx b + 1) (sim.idx_le_tDisp (sim.restartIdx b + 1))
  refine ⟨N, hN1, fun t hNt htF => ?_⟩
  exact hquiet t hNt (Nat.lt_of_le_of_lt htF hF_lt_T)

/-- **PA Unprovability (`beepsInfinitelyManyTimesForm`)**:
    First-order Peano Arithmetic cannot prove `M` enters `qBeep` infinitely many times. -/
theorem padded_worm_pa_not_derives_infinitely_many_times
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M qBeep) := by
  refine pa_unprovable_infinitely_many_times M qBeep
    (fun n t env hn ht hholds => (seenByForm_exact M qBeep n t env hn ht).mp hholds)
    (fun α => ?_)
  obtain ⟨b, hN_le_T, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := Spec.beepCount M qBeep N
  have hn1 : 1 ≤ n :=
    Nat.le_trans (by omega : 1 ≤ b + 1) (sim.beepCount_ge_restarts b)
  have hn_le_N : n ≤ N := Worm.beepCount_le_time M qBeep N
  have hF_le_T : Ordinal.E0.F α n ≤ T :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (e0_F_mono_right hn_le_N) hF_lt_T)
  have hcnt_T : Spec.beepCount M qBeep T = n :=
    Worm.beepCount_eq_of_quiet M qBeep hN_le_T hquiet
  have hcnt_F : Spec.beepCount M qBeep (Ordinal.E0.F α n) ≤ n :=
    Nat.le_trans (beepCount_mono M qBeep hF_le_T) (Nat.le_of_eq hcnt_T)
  exact ⟨n, hn1, hcnt_F⟩

/-- PA also cannot refute `beepsInfinitelyOftenForm M qBeep` (by soundness + true infinite beeping). -/
theorem padded_worm_pa_not_derives_neg_infinitely_often
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M qBeep)) :=
  pa_not_derives_neg_infinitely_often M qBeep sim.beepsInfinitelyOften

/-- PA also cannot refute `beepsInfinitelyManyTimesForm M qBeep` (by soundness + true infinite beeping). -/
theorem padded_worm_pa_not_derives_neg_infinitely_many_times
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M qBeep)) :=
  pa_not_derives_neg_infinitely_many_times M qBeep sim.beepsInfinitelyManyTimes

/-- Full first-order PA independence of `beepsInfinitelyOftenForm M qBeep`. -/
theorem padded_worm_pa_independent_infinitely_often
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M qBeep)) :=
  ⟨padded_worm_pa_not_derives_infinitely_often sim,
   padded_worm_pa_not_derives_neg_infinitely_often sim⟩

/-- Full first-order PA independence of `beepsInfinitelyManyTimesForm M qBeep`. -/
theorem padded_worm_pa_independent_infinitely_many_times
    {M : Spec.Machine} {qBeep : Nat} (sim : Worm.SimulatesPaddedWorm M qBeep) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M qBeep)) :=
  ⟨padded_worm_pa_not_derives_infinitely_many_times sim,
   padded_worm_pa_not_derives_neg_infinitely_many_times sim⟩

/-! ## 2. Corollaries for Unpadded Parametric Worm Machines (`SimulatesWorm`) -/

theorem worm_beeps_infinitely_often
    {M : Spec.Machine} {qBeep base stride restartAdd initSeed : Nat}
    (sim : Worm.SimulatesWorm M qBeep base stride restartAdd initSeed) :
    Spec.BeepsInfinitelyOften M qBeep :=
  padded_worm_beeps_infinitely_often sim.toSimulatesPaddedWorm

theorem worm_beeps_infinitely_many_times
    {M : Spec.Machine} {qBeep base stride restartAdd initSeed : Nat}
    (sim : Worm.SimulatesWorm M qBeep base stride restartAdd initSeed) :
    Spec.BeepsInfinitelyManyTimes M qBeep :=
  padded_worm_beeps_infinitely_many_times sim.toSimulatesPaddedWorm

theorem worm_pa_independent_infinitely_often
    {M : Spec.Machine} {qBeep base stride restartAdd initSeed : Nat}
    (sim : Worm.SimulatesWorm M qBeep base stride restartAdd initSeed) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M qBeep)) :=
  padded_worm_pa_independent_infinitely_often sim.toSimulatesPaddedWorm

theorem worm_pa_independent_infinitely_many_times
    {M : Spec.Machine} {qBeep base stride restartAdd initSeed : Nat}
    (sim : Worm.SimulatesWorm M qBeep base stride restartAdd initSeed) :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M qBeep)) :=
  padded_worm_pa_independent_infinitely_many_times sim.toSimulatesPaddedWorm

/-! ## 3. Engine Axiom Audit -/

#print axioms padded_worm_beeps_infinitely_often
#print axioms padded_worm_beeps_infinitely_many_times
#print axioms padded_worm_pa_not_derives_infinitely_often
#print axioms padded_worm_pa_not_derives_infinitely_many_times
#print axioms padded_worm_pa_independent_infinitely_often
#print axioms padded_worm_pa_independent_infinitely_many_times
#print axioms worm_pa_independent_infinitely_often
#print axioms worm_pa_independent_infinitely_many_times
#print axioms pa_derives_trivial_beeper
#print axioms pa_derives_finite_beep

end BeeperPA

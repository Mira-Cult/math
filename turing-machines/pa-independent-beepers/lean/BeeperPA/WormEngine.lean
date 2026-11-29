import BeeperPA.Spec
import BeeperPA.Worm.Plays

/-!
# Unified Beklemishev–Kapila Worm Engine & Turing Machine Simulation API (`M_51 .. M_30`)

Public entry point (`namespace BeeperPA.Worm`) exposing:
1. All worm process, rank `< ε₀`, Theorem 1 (`worm_battle_terminates`, `worm_beeps_infinitely`),
   normal-form, greedy (`cand_size_greedy`), budgeted-play (`hasPlay_hardy_bound`), and
   `LEMMA G` growth theorems (`paddedBattle_dominates_F`, `battlePhi_dominates_F`,
   `worm_growth_dominates_F`) from `BeeperPA.Worm.*`.
2. **`SimulatesPaddedWorm M qBeep`**: Relational padded-worm TM simulation structure covering
   `M_51`, `M_50..38`, `M_37..34`, `M_33..30`, and future variable-padding machines (with
   single-beep or multi-beep restart bursts and arbitrary startup steps before `tDisp 0`).
3. **`SimulatesWorm M qBeep base stride restartAdd initSeed`**: Unpadded parametric specialization
   for `M_51` (`base = 1, stride = 2, restartAdd = 1, initSeed = 1`), `M_50, M_48`
   (`restartAdd = 2`), `M_44..38` (`base = 1, stride = 1, restartAdd = 1`), and `M_37, M_35`
   (`base = 2, stride = 1, restartAdd = 3, initSeed = 2`), embedded into `SimulatesPaddedWorm`.
4. The four master PA-independence bridge theorems derived from `SimulatesPaddedWorm` (and `SimulatesWorm`):
   - `beepsInfinitelyOften : Spec.BeepsInfinitelyOften M qBeep`
   - `beepsInfinitelyManyTimes : Spec.BeepsInfinitelyManyTimes M qBeep`
   - `count_growth : ∀ α : Ordinal.E0, ∃ n t : Nat, (∀ u, n < Spec.beepCount M qBeep u → t ≤ u) ∧ Ordinal.E0.F α n < t`
   - `quiet_window : ∀ α : Ordinal.E0, ∃ N T : Nat, Ordinal.E0.F α N < T ∧ ∀ t, N ≤ t → t < T → ¬ Spec.BeepAt M qBeep t`
-/

set_option autoImplicit false

namespace BeeperPA.Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Elementary `Spec.beepCount` Monotonicity & Quiet-Interval Lemmas -/

theorem beepCount_step_le (M : Spec.Machine) (qBeep t : Nat) :
    Spec.beepCount M qBeep (t + 1) ≤ Spec.beepCount M qBeep t + 1 := by
  dsimp only [Spec.beepCount]
  split <;> omega

theorem beepCount_le_time (M : Spec.Machine) (qBeep : Nat) :
    (t : Nat) → Spec.beepCount M qBeep t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    have ih := beepCount_le_time M qBeep t
    have hs := beepCount_step_le M qBeep t
    omega

theorem beepCount_mono (M : Spec.Machine) (qBeep : Nat) {a b : Nat} (h : a ≤ b) :
    Spec.beepCount M qBeep a ≤ Spec.beepCount M qBeep b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    dsimp only [Spec.beepCount]
    omega

theorem beepCount_inc_of_beepAt (M : Spec.Machine) (qBeep : Nat) {a b t : Nat}
    (ha : a ≤ t) (hb : t < b) (hbeep : Spec.BeepAt M qBeep t) :
    Spec.beepCount M qBeep a + 1 ≤ Spec.beepCount M qBeep b := by
  have h1 : Spec.beepCount M qBeep a ≤ Spec.beepCount M qBeep t :=
    beepCount_mono M qBeep ha
  have h2 : Spec.beepCount M qBeep (t + 1) = Spec.beepCount M qBeep t + 1 := by
    dsimp only [Spec.beepCount]
    have hbeq : ((Spec.run M (t + 1)).state == some qBeep) = true :=
      beq_iff_eq.mpr hbeep
    rw [hbeq]; rfl
  have h3 : Spec.beepCount M qBeep (t + 1) ≤ Spec.beepCount M qBeep b :=
    beepCount_mono M qBeep hb
  omega

theorem beepCount_eq_of_quiet (M : Spec.Machine) (qBeep : Nat) {a b : Nat}
    (hab : a ≤ b) (hquiet : ∀ t : Nat, a ≤ t → t < b → ¬ Spec.BeepAt M qBeep t) :
    Spec.beepCount M qBeep b = Spec.beepCount M qBeep a := by
  induction hab with
  | refl => rfl
  | @step m ham ih =>
    have ihm := ih (fun t h1 h2 => hquiet t h1 (Nat.lt_succ_of_lt h2))
    have hno : ¬ Spec.BeepAt M qBeep m := hquiet m ham (Nat.lt_succ_self m)
    have hbeq : ((Spec.run M (m + 1)).state == some qBeep) = false :=
      beq_false_of_ne hno
    dsimp only [Spec.beepCount]
    rw [hbeq, ihm]; simp

/-! ## 2. `SimulatesPaddedWorm`: General Relational Padded-Worm TM Simulation -/

/-- General TM-to-padded-worm simulation certificate covering `M_51 .. M_30` and beyond. -/
structure SimulatesPaddedWorm (M : Spec.Machine) (qBeep : Nat) where
  /-- Dispatch timestamps `tDisp 0 < tDisp 1 < ...` along `Spec.run M`. -/
  tDisp : Nat → Nat
  /-- Worm `U j` represented on the tape at dispatch `j`. -/
  U : Nat → Worm
  /-- Initial seed `initSeed ≥ 1` and trailing-zero padding `initPad` at dispatch `0`. -/
  initSeed : Nat
  initPad : Nat
  hInitSeed : 1 ≤ initSeed
  hInitWorm : U 0 = [initSeed] ++ List.replicate initPad 0
  /-- Polynomial dispatch step-count parameters `(C_step, d_step)`. -/
  C_step : Nat
  d_step : Nat
  /-- Strict timestamp progress and polynomial step bound per dispatch. -/
  hStepTime : ∀ j : Nat,
    tDisp j < tDisp (j + 1) ∧
    tDisp (j + 1) - tDisp j ≤ C_step * (wormSize (U j) + 2) ^ d_step
  /-- Positive dispatch (`isAllZero (U j) = false`): zero beeps in `[tDisp j, tDisp (j + 1))`
      and padded candidate transition `U (j + 1) = cand Y m ++ replicate p 0` with `z + 1 ≤ m`. -/
  hPos : ∀ j : Nat, isAllZero (U j) = false →
    (∀ t : Nat, tDisp j ≤ t → t < tDisp (j + 1) → ¬ Spec.BeepAt M qBeep t) ∧
    let (Y, z) := splitTrailingZeros (U j)
    ∃ m p : Nat, z + 1 ≤ m ∧ U (j + 1) = cand Y m ++ List.replicate p 0
  /-- Restart dispatch (`isAllZero (U j) = true`, i.e. `U j = 0^ζ` with `ζ = (U j).length`):
      at least one beep in `[tDisp j, tDisp (j + 1))`, `(U j).length ≤ tDisp j`,
      and `U (j + 1) = [k'] ++ replicate p' 0` with `(U j).length ≤ k'`. -/
  hRestart : ∀ j : Nat, isAllZero (U j) = true →
    (∃ t : Nat, tDisp j ≤ t ∧ t < tDisp (j + 1) ∧ Spec.BeepAt M qBeep t) ∧
    (U j).length ≤ tDisp j ∧
    ∃ k' p' : Nat, (U j).length ≤ k' ∧ U (j + 1) = [k'] ++ List.replicate p' 0

namespace SimulatesPaddedWorm

section
variable {M : Spec.Machine} {qBeep : Nat}

/-- Computable number of positive dispatches from `s` until the next all-zero restart dispatch. -/
def nextRestartDist (sim : SimulatesPaddedWorm M qBeep) (s : Nat) : Nat :=
  if hall : isAllZero (sim.U s) = true then 0
  else
    have hlt : ord (splitTrailingZeros (sim.U (s + 1))).1 < ord (splitTrailingZeros (sim.U s)).1 := by
      simp only [Bool.not_eq_true] at hall
      have hspec := splitTrailingZeros_spec (sim.U s)
      have hst := (sim.hPos s hall).2
      rcases hsp : splitTrailingZeros (sim.U s) with ⟨Y, z⟩
      simp only [hsp] at hspec hst ⊢
      have hstrip : isStripped Y = true := by
        rcases hspec.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
        · rw [hall] at ha; cases ha
        · exact hs
      obtain ⟨m, p, _, heq⟩ := hst
      rw [heq]
      exact ord_stripped_cand_lt hstrip m p
    1 + nextRestartDist sim (s + 1)
termination_by ord (splitTrailingZeros (sim.U s)).1

theorem nextRestartDist_spec (sim : SimulatesPaddedWorm M qBeep) (s : Nat) :
    let D := sim.nextRestartDist s
    IsPaddedBattle (fun i => sim.U (s + i)) D ∧
    ∀ i < D, isAllZero (sim.U (s + i)) = false := by
  by_cases hall : isAllZero (sim.U s) = true
  · have hD : sim.nextRestartDist s = 0 := by rw [nextRestartDist]; simp [hall]
    dsimp only
    rw [hD]
    exact ⟨⟨(fun _ hi => nomatch hi), by simpa using hall⟩, (fun _ hi => nomatch hi)⟩
  · simp only [Bool.not_eq_true] at hall
    have hspec0 := splitTrailingZeros_spec (sim.U s)
    have hst0 := (sim.hPos s hall).2
    rcases hsp0 : splitTrailingZeros (sim.U s) with ⟨Y0, z0⟩
    simp only [hsp0] at hspec0 hst0
    have hstrip0 : isStripped Y0 = true := by
      rcases hspec0.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
      · rw [hall] at ha; cases ha
      · exact hs
    obtain ⟨m0, p0, hm0, heq0⟩ := hst0
    have hlt : ord (splitTrailingZeros (sim.U (s + 1))).1 < ord (splitTrailingZeros (sim.U s)).1 := by
      simp only [hsp0, heq0]
      exact ord_stripped_cand_lt hstrip0 m0 p0
    have hD : sim.nextRestartDist s = 1 + sim.nextRestartDist (s + 1) := by
      rw [nextRestartDist]; simp [hall]
    obtain ⟨⟨ih_step, ih_end⟩, ih_false⟩ := nextRestartDist_spec sim (s + 1)
    dsimp only at ih_step ih_end ⊢
    rw [hD]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, hsp0]
        exact ⟨hstrip0, m0, p0, hm0, heq0⟩
      | succ j =>
        have hj : j < sim.nextRestartDist (s + 1) := by omega
        have hsj : s + (j + 1) = (s + 1) + j := by omega
        have hsj1 : s + (j + 1 + 1) = (s + 1) + (j + 1) := by omega
        have ihj := ih_step j hj
        dsimp only at ihj ⊢
        rw [hsj, hsj1]
        exact ihj
    · have hsend : s + (1 + sim.nextRestartDist (s + 1)) = (s + 1) + sim.nextRestartDist (s + 1) := by omega
      dsimp only
      rw [hsend]; exact ih_end
    · intro i hi
      cases i with
      | zero => simpa using hall
      | succ j =>
        have hsj : s + (j + 1) = (s + 1) + j := by omega
        rw [hsj]
        exact ih_false j (by omega)
termination_by ord (splitTrailingZeros (sim.U s)).1

/-- Dispatch index of the `b`-th restart (`0`-indexed) and start index of battle `b`. -/
def battleStartIdx (sim : SimulatesPaddedWorm M qBeep) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    let start_b := battleStartIdx sim b
    start_b + sim.nextRestartDist start_b + 1

def restartIdx (sim : SimulatesPaddedWorm M qBeep) (b : Nat) : Nat :=
  sim.battleStartIdx b + sim.nextRestartDist (sim.battleStartIdx b)

def battleZeroLen (sim : SimulatesPaddedWorm M qBeep) (b : Nat) : Nat :=
  (sim.U (sim.restartIdx b)).length

theorem battleStartIdx_succ (sim : SimulatesPaddedWorm M qBeep) (b : Nat) :
    sim.battleStartIdx (b + 1) = sim.restartIdx b + 1 := rfl

theorem restartIdx_isAllZero (sim : SimulatesPaddedWorm M qBeep) (b : Nat) :
    isAllZero (sim.U (sim.restartIdx b)) = true :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1.2

theorem battle_isPaddedBattle (sim : SimulatesPaddedWorm M qBeep) (b : Nat) :
    IsPaddedBattle (fun i => sim.U (sim.battleStartIdx b + i))
      (sim.nextRestartDist (sim.battleStartIdx b)) :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1

theorem battle_pos_between (sim : SimulatesPaddedWorm M qBeep) (b : Nat) {j : Nat}
    (hlo : sim.battleStartIdx b ≤ j) (hhi : j < sim.restartIdx b) :
    isAllZero (sim.U j) = false := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  unfold restartIdx at hhi
  exact (sim.nextRestartDist_spec (sim.battleStartIdx b)).2 i (by omega)

theorem tDisp_strictMono (sim : SimulatesPaddedWorm M qBeep) {a b : Nat} (h : a < b) :
    sim.tDisp a < sim.tDisp b := by
  induction h with
  | refl => exact (sim.hStepTime a).1
  | @step m _ ih => exact Nat.lt_trans ih (sim.hStepTime m).1

theorem tDisp_mono (sim : SimulatesPaddedWorm M qBeep) {a b : Nat} (h : a ≤ b) :
    sim.tDisp a ≤ sim.tDisp b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (sim.tDisp_strictMono hlt)

theorem idx_le_tDisp (sim : SimulatesPaddedWorm M qBeep) : (j : Nat) → j ≤ sim.tDisp j
  | 0 => Nat.zero_le _
  | j + 1 => Nat.lt_of_le_of_lt (idx_le_tDisp sim j) (sim.hStepTime j).1

theorem restartIdx_strictMono_step (sim : SimulatesPaddedWorm M qBeep) (b : Nat) :
    sim.restartIdx b < sim.restartIdx (b + 1) := by
  conv => rhs; unfold restartIdx; rw [sim.battleStartIdx_succ b]
  omega

theorem idx_le_restartIdx (sim : SimulatesPaddedWorm M qBeep) : (b : Nat) → b ≤ sim.restartIdx b
  | 0 => Nat.zero_le _
  | b + 1 => Nat.lt_of_le_of_lt (idx_le_restartIdx sim b) (sim.restartIdx_strictMono_step b)

/-- **Deliverable 4(1a)**: Every machine simulating a padded worm beeps infinitely often (`¬ Quasihalts`). -/
theorem beepsInfinitelyOften (sim : SimulatesPaddedWorm M qBeep) :
    Spec.BeepsInfinitelyOften M qBeep := by
  intro N
  let j := sim.restartIdx N
  have hall : isAllZero (sim.U j) = true := sim.restartIdx_isAllZero N
  obtain ⟨t, ht_lo, _, hbeep⟩ := (sim.hRestart j hall).1
  have hN_le_j : N ≤ j := sim.idx_le_restartIdx N
  have hj_le_tDisp : j ≤ sim.tDisp j := sim.idx_le_tDisp j
  exact ⟨t, Nat.le_trans hN_le_j (Nat.le_trans hj_le_tDisp ht_lo), hbeep⟩

theorem beepCount_ge_restarts (sim : SimulatesPaddedWorm M qBeep) : (b : Nat) →
    b + 1 ≤ Spec.beepCount M qBeep (sim.tDisp (sim.restartIdx b + 1))
  | 0 => by
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx 0) (sim.restartIdx_isAllZero 0)).1
    have hinc := beepCount_inc_of_beepAt M qBeep ht_lo ht_hi hbeep
    omega
  | b + 1 => by
    have ih := beepCount_ge_restarts sim b
    have hle_idx : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
      unfold restartIdx
      rw [sim.battleStartIdx_succ b]
      exact Nat.le_add_right _ _
    have hle_t : sim.tDisp (sim.restartIdx b + 1) ≤ sim.tDisp (sim.restartIdx (b + 1)) :=
      sim.tDisp_mono hle_idx
    have hmon := beepCount_mono M qBeep hle_t
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).1
    have hinc := beepCount_inc_of_beepAt M qBeep ht_lo ht_hi hbeep
    omega

/-- **Deliverable 4(1b)**: Every machine simulating a padded worm accumulates arbitrarily many beeps. -/
theorem beepsInfinitelyManyTimes (sim : SimulatesPaddedWorm M qBeep) :
    Spec.BeepsInfinitelyManyTimes M qBeep := by
  intro n
  exact ⟨sim.tDisp (sim.restartIdx n + 1), sim.beepCount_ge_restarts n⟩

/-- No beep occurs during the positive dispatches `[tDisp (battleStartIdx b), tDisp (restartIdx b))` of battle `b`. -/
theorem quiet_across_dispatches (sim : SimulatesPaddedWorm M qBeep) {a b : Nat} (hab : a ≤ b)
    (hpos_range : ∀ j : Nat, a ≤ j → j < b → isAllZero (sim.U j) = false) :
    ∀ t : Nat, sim.tDisp a ≤ t → t < sim.tDisp b → ¬ Spec.BeepAt M qBeep t := by
  induction hab with
  | refl => intro _ hlo hhi; omega
  | @step m ham ih =>
    intro t hlo hhi
    rcases Nat.lt_or_ge t (sim.tDisp m) with hlt_m | hge_m
    · exact ih (fun j h1 h2 => hpos_range j h1 (Nat.lt_succ_of_lt h2)) t hlo hlt_m
    · have hall_m : isAllZero (sim.U m) = false := hpos_range m ham (Nat.lt_succ_self m)
      exact (sim.hPos m hall_m).1 t hge_m hhi

theorem quiet_during_battle (sim : SimulatesPaddedWorm M qBeep) (b : Nat) :
    ∀ t : Nat, sim.tDisp (sim.battleStartIdx b) ≤ t → t < sim.tDisp (sim.restartIdx b) →
      ¬ Spec.BeepAt M qBeep t := by
  apply sim.quiet_across_dispatches (by unfold restartIdx; exact Nat.le_add_right _ _)
  intro j hlo hhi
  exact sim.battle_pos_between b hlo hhi

/-- Growth and size invariants across battles `0 .. b`:
    - `b + 3 ≤ battleZeroLen b` and `battleZeroLen` is strictly increasing,
    - every dispatch `s ≤ restartIdx b` has `wormSize (U s) ≤ battleZeroLen b`,
    - `restartIdx b + 1 ≤ (b + 1) * (battleZeroLen b + 1)`. -/
theorem battle_cumulative_bounds (sim : SimulatesPaddedWorm M qBeep) : (b : Nat) →
    b + 3 ≤ sim.battleZeroLen b ∧
    (∀ s ≤ sim.restartIdx b, wormSize (sim.U s) ≤ sim.battleZeroLen b) ∧
    sim.restartIdx b + 1 ≤ (b + 1) * (sim.battleZeroLen b + 1)
  | 0 => by
    have hb0 := sim.battle_isPaddedBattle 0
    let D0 := sim.nextRestartDist 0
    have hD0_pos : 1 ≤ D0 := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le D0) with h0 | hpos
      · have hall0 : isAllZero (sim.U 0) = true := by
          have h := hb0.2
          dsimp only [battleStartIdx] at h
          dsimp only [D0] at h0
          rw [Nat.zero_add, ← h0] at h
          exact h
        rw [sim.hInitWorm] at hall0
        simp only [List.cons_append, isAllZero, Bool.and_eq_true, beq_iff_eq] at hall0
        have := sim.hInitSeed; omega
      · exact hpos
    have hbounds := hb0.bounds_by_end
    dsimp only [battleStartIdx] at hbounds
    simp only [Nat.zero_add] at hbounds
    have hζ0_eq : (sim.U (sim.nextRestartDist 0)).length = sim.battleZeroLen 0 := by
      unfold battleZeroLen restartIdx
      dsimp only [battleStartIdx]
      simp only [Nat.zero_add]
    rw [hζ0_eq] at hbounds
    have hsz0 : sim.initSeed + 1 ≤ wormSize (sim.U 0) := by
      rw [sim.hInitWorm, wormSize_append, wormSize_singleton, wormSize_replicate_zero]
      omega
    have hseed1 := sim.hInitSeed
    dsimp only [D0] at hD0_pos
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      unfold restartIdx at hs
      dsimp only [battleStartIdx] at hs
      simp only [Nat.zero_add] at hs
      exact hbounds.2 s hs
    · unfold restartIdx
      dsimp only [battleStartIdx]
      simp only [Nat.zero_add, Nat.one_mul]
      omega
  | b + 1 => by
    obtain ⟨ih_ge, ih_sz, ih_cnt⟩ := battle_cumulative_bounds sim b
    obtain ⟨k', p', hk', hU_start⟩ :=
      (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
    have hζb_le_k' : sim.battleZeroLen b ≤ k' := hk'
    have hk'1 : 1 ≤ k' := by omega
    have hb1 := sim.battle_isPaddedBattle (b + 1)
    let Db1 := sim.nextRestartDist (sim.battleStartIdx (b + 1))
    have hDb1_pos : 1 ≤ Db1 := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le Db1) with h0 | hpos
      · have hall1 : isAllZero (sim.U (sim.battleStartIdx (b + 1))) = true := by
          have h := hb1.2
          dsimp only [Db1] at h0
          rwa [← h0, Nat.add_zero] at h
        rw [sim.battleStartIdx_succ b, hU_start] at hall1
        simp only [List.cons_append, isAllZero, Bool.and_eq_true, beq_iff_eq] at hall1
        omega
      · exact hpos
    have hbounds1 := hb1.bounds_by_end
    have hζb1_eq :
        (sim.U (sim.battleStartIdx (b + 1) + sim.nextRestartDist (sim.battleStartIdx (b + 1)))).length =
        sim.battleZeroLen (b + 1) := rfl
    rw [hζb1_eq] at hbounds1
    have hsz_start1 : k' + 1 ≤ wormSize (sim.U (sim.battleStartIdx (b + 1))) := by
      rw [sim.battleStartIdx_succ b, hU_start, wormSize_append, wormSize_singleton, wormSize_replicate_zero]
      omega
    have h1_fst := hbounds1.1
    simp only [Nat.add_zero] at h1_fst
    dsimp only [Db1] at hDb1_pos
    have hζ_grow : sim.battleZeroLen b + 2 ≤ sim.battleZeroLen (b + 1) := by omega
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      rcases Nat.lt_or_ge (sim.restartIdx b) s with hgt_prev | hle_prev
      · have hlo : sim.battleStartIdx (b + 1) ≤ s := by
          rw [sim.battleStartIdx_succ b]; omega
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
        have hi_le : i ≤ sim.nextRestartDist (sim.battleStartIdx (b + 1)) := by
          unfold restartIdx at hs; omega
        exact hbounds1.2 i hi_le
      · exact Nat.le_trans (ih_sz s hle_prev) (by omega)
    · have hcnt1 : sim.restartIdx (b + 1) + 1 =
                   (sim.restartIdx b + 1) + (sim.nextRestartDist (sim.battleStartIdx (b + 1)) + 1) := by
        conv => lhs; arg 1; unfold restartIdx
        conv => lhs; arg 1; arg 1; rw [sim.battleStartIdx_succ b]
        exact Nat.add_assoc _ _ 1
      have hDb1_le : sim.nextRestartDist (sim.battleStartIdx (b + 1)) + 1 ≤ sim.battleZeroLen (b + 1) + 1 := by
        omega
      have hprev_le : (b + 1) * (sim.battleZeroLen b + 1) ≤ (b + 1) * (sim.battleZeroLen (b + 1) + 1) :=
        Nat.mul_le_mul_left (b + 1) (by omega)
      rw [hcnt1, Nat.succ_mul]
      omega

theorem tDisp_bound_by_max_size (sim : SimulatesPaddedWorm M qBeep) {M_sz : Nat} :
    (n : Nat) → (∀ s < n, wormSize (sim.U s) ≤ M_sz) →
    sim.tDisp n ≤ sim.tDisp 0 + n * (sim.C_step * (M_sz + 2) ^ sim.d_step)
  | 0, _ => by simp
  | n + 1, hsz => by
    have ih := tDisp_bound_by_max_size sim n (fun s hs => hsz s (Nat.lt_succ_of_lt hs))
    have hstep := (sim.hStepTime n).2
    have hpow : (wormSize (sim.U n) + 2) ^ sim.d_step ≤ (M_sz + 2) ^ sim.d_step := by
      have hle_n : wormSize (sim.U n) + 2 ≤ M_sz + 2 := Nat.add_le_add_right (hsz n (Nat.lt_succ_self n)) 2
      clear ih hstep hsz
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle_n
    have hmul : sim.C_step * (wormSize (sim.U n) + 2) ^ sim.d_step ≤ sim.C_step * (M_sz + 2) ^ sim.d_step :=
      Nat.mul_le_mul_left sim.C_step hpow
    rw [Nat.succ_mul]
    omega

/-- Core existence of arbitrarily large quiet windows `[N, T)` with `F α N < T`! -/
theorem exists_super_F_quiet_battle (sim : SimulatesPaddedWorm M qBeep) (α : E0) :
    ∃ b : Nat,
      let N := sim.tDisp (sim.restartIdx b + 1)
      let T := sim.tDisp (sim.restartIdx (b + 1))
      N ≤ T ∧ F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ Spec.BeepAt M qBeep t := by
  let C_tot := sim.tDisp 0 + sim.C_step + 1
  let d_tot := sim.d_step + 2
  obtain ⟨K0, hK0⟩ := paddedBattle_dominates_F α C_tot d_tot
  let b := K0
  refine ⟨b, ?_⟩
  dsimp only
  obtain ⟨hb_ge, hb_sz, hb_cnt⟩ := sim.battle_cumulative_bounds b
  obtain ⟨k', p', hk', hU_start⟩ :=
    (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
  have hζb_le_k' : sim.battleZeroLen b ≤ k' := hk'
  have hK0_le_k' : K0 ≤ k' := by dsimp only [b] at hb_ge hζb_le_k'; omega
  -- 1. `N ≤ T` because `restartIdx b + 1 ≤ restartIdx (b + 1)`:
  have hidx_le : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
    unfold restartIdx; rw [sim.battleStartIdx_succ b]; exact Nat.le_add_right _ _
  have hN_le_T : sim.tDisp (sim.restartIdx b + 1) ≤ sim.tDisp (sim.restartIdx (b + 1)) :=
    sim.tDisp_mono hidx_le
  -- 2. Bound `N ≤ C_tot * (k' + 10) ^ d_tot + C_tot`:
  have hN_ub : sim.tDisp (sim.restartIdx b + 1) ≤ C_tot * (k' + 10) ^ d_tot + C_tot := by
    have ht1 := sim.tDisp_bound_by_max_size (M_sz := k') (sim.restartIdx b + 1)
      (fun s hs => Nat.le_trans (hb_sz s (by omega)) hζb_le_k')
    have hcnt_k : sim.restartIdx b + 1 ≤ (k' + 10) * (k' + 10) := by
      have h1 : b + 1 ≤ k' + 10 := by omega
      have h2 : sim.battleZeroLen b + 1 ≤ k' + 10 := by omega
      exact Nat.le_trans hb_cnt (Nat.mul_le_mul h1 h2)
    have hpow_k : (k' + 2) ^ sim.d_step ≤ (k' + 10) ^ sim.d_step := by
      have hle10 : k' + 2 ≤ k' + 10 := by omega
      clear ht1 hcnt_k hK0
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle10
    have hterm_le : (sim.restartIdx b + 1) * (sim.C_step * (k' + 2) ^ sim.d_step) ≤
                    sim.C_step * (k' + 10) ^ d_tot := by
      have hmul1 : (sim.restartIdx b + 1) * (sim.C_step * (k' + 2) ^ sim.d_step) ≤
                   ((k' + 10) * (k' + 10)) * (sim.C_step * (k' + 10) ^ sim.d_step) :=
        Nat.mul_le_mul hcnt_k (Nat.mul_le_mul_left sim.C_step hpow_k)
      have hrew : ((k' + 10) * (k' + 10)) * (sim.C_step * (k' + 10) ^ sim.d_step) =
                  sim.C_step * (k' + 10) ^ d_tot := by
        dsimp only [d_tot]
        rw [Nat.pow_succ, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_comm ((k' + 10) * (k' + 10)) sim.C_step]
        rw [Nat.mul_assoc, Nat.mul_assoc]
        congr 1
        rw [Nat.mul_comm (k' + 10) ((k' + 10) ^ sim.d_step), ← Nat.mul_assoc,
            Nat.mul_comm (k' + 10) ((k' + 10) ^ sim.d_step)]
      rwa [hrew] at hmul1
    have hC_mul : sim.C_step * (k' + 10) ^ d_tot ≤ C_tot * (k' + 10) ^ d_tot :=
      Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    have h0_le : sim.tDisp 0 ≤ C_tot := by dsimp only [C_tot]; omega
    omega
  -- 3. Lower bound `T ≥ battleZeroLen (b + 1) > F α (...) ≥ F α N`:
  have hb_next := sim.battle_isPaddedBattle (b + 1)
  have hW0_next : (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) 0 =
                  [k'] ++ List.replicate p' 0 := by
    simp only [Nat.add_zero, sim.battleStartIdx_succ b, hU_start]
  have hdom : F α (C_tot * (k' + 10) ^ d_tot + C_tot) < sim.battleZeroLen (b + 1) :=
    hK0 k' hK0_le_k' p' (sim.nextRestartDist (sim.battleStartIdx (b + 1)))
      (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) hW0_next hb_next
  have hT_lb : sim.battleZeroLen (b + 1) ≤ sim.tDisp (sim.restartIdx (b + 1)) :=
    (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).2.1
  have hF_lt_T : F α (sim.tDisp (sim.restartIdx b + 1)) < sim.tDisp (sim.restartIdx (b + 1)) :=
    Nat.lt_of_le_of_lt (F_mono α hN_ub) (Nat.lt_of_lt_of_le hdom hT_lb)
  -- 4. Quietness on `[N, T)`:
  refine ⟨hN_le_T, hF_lt_T, ?_⟩
  intro t hlo hhi
  exact sim.quiet_during_battle (b + 1) t (by rwa [sim.battleStartIdx_succ b]) hhi

/-- **Deliverable 4(3) (`quiet_window`)**: For every `α < ε₀`, `M` has a quiet window `[N, T)` with `F α N < T`. -/
theorem quiet_window (sim : SimulatesPaddedWorm M qBeep) (α : E0) :
    ∃ N T : Nat, F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ Spec.BeepAt M qBeep t := by
  obtain ⟨b, _, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  exact ⟨sim.tDisp (sim.restartIdx b + 1), sim.tDisp (sim.restartIdx (b + 1)), hF_lt, hquiet⟩

/-- **Deliverable 4(2) (`count_growth`)**: For every `α < ε₀`, the `(n + 1)`-st beep time `t` exceeds `F α n`. -/
theorem count_growth (sim : SimulatesPaddedWorm M qBeep) (α : E0) :
    ∃ n t : Nat, (∀ u : Nat, n < Spec.beepCount M qBeep u → t ≤ u) ∧ F α n < t := by
  obtain ⟨b, hN_le_T, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := Spec.beepCount M qBeep N
  have hn_le_N : n ≤ N := beepCount_le_time M qBeep N
  have hcnt_T : Spec.beepCount M qBeep T = n :=
    beepCount_eq_of_quiet M qBeep hN_le_T hquiet
  refine ⟨n, T, ?_, Nat.lt_of_le_of_lt (F_mono α hn_le_N) hF_lt⟩
  intro u hgt
  rcases Nat.lt_or_ge u T with hlt_T | hge_T
  · have hmon : Spec.beepCount M qBeep u ≤ Spec.beepCount M qBeep T :=
      beepCount_mono M qBeep (Nat.le_of_lt hlt_T)
    rw [hcnt_T] at hmon
    omega
  · exact hge_T

end

/-- Convenience constructor when dispatch `0` starts on an all-zero worm `0^{z_0}` (e.g. `[]` in `M_51`)
    so dispatch `1` enters `[k_1] ++ 0^{p_1}` with `1 ≤ k_1`. -/
def ofAllZeroBoot {M : Spec.Machine} {qBeep : Nat}
    (tDisp : Nat → Nat) (U : Nat → Worm)
    (k1 p1 : Nat) (hk1 : 1 ≤ k1) (hU1 : U 1 = [k1] ++ List.replicate p1 0)
    (C_step d_step : Nat)
    (hStepTime : ∀ j : Nat,
      tDisp (j + 1) < tDisp (j + 2) ∧
      tDisp (j + 2) - tDisp (j + 1) ≤ C_step * (wormSize (U (j + 1)) + 2) ^ d_step)
    (hPos : ∀ j : Nat, isAllZero (U (j + 1)) = false →
      (∀ t : Nat, tDisp (j + 1) ≤ t → t < tDisp (j + 2) → ¬ Spec.BeepAt M qBeep t) ∧
      let (Y, z) := splitTrailingZeros (U (j + 1))
      ∃ m p : Nat, z + 1 ≤ m ∧ U (j + 2) = cand Y m ++ List.replicate p 0)
    (hRestart : ∀ j : Nat, isAllZero (U (j + 1)) = true →
      (∃ t : Nat, tDisp (j + 1) ≤ t ∧ t < tDisp (j + 2) ∧ Spec.BeepAt M qBeep t) ∧
      (U (j + 1)).length ≤ tDisp (j + 1) ∧
      ∃ k' p' : Nat, (U (j + 1)).length ≤ k' ∧ U (j + 2) = [k'] ++ List.replicate p' 0) :
    SimulatesPaddedWorm M qBeep where
  tDisp := fun j => tDisp (j + 1)
  U := fun j => U (j + 1)
  initSeed := k1
  initPad := p1
  hInitSeed := hk1
  hInitWorm := hU1
  C_step := C_step
  d_step := d_step
  hStepTime := hStepTime
  hPos := hPos
  hRestart := hRestart

end SimulatesPaddedWorm

/-! ## 3. `SimulatesWorm`: Unpadded Deterministic Specialization (`M_51, M_50..38, M_37, M_35`) -/

/-- Exact unpadded deterministic worm simulation certificate for `(base, stride, restartAdd, initSeed)`
    with `1 ≤ base`, `1 ≤ stride`, `1 ≤ restartAdd`, `1 ≤ initSeed`. -/
structure SimulatesWorm (M : Spec.Machine) (qBeep base stride restartAdd initSeed : Nat) where
  hbase : 1 ≤ base
  hstride : 1 ≤ stride
  hrestart : 1 ≤ restartAdd
  hseed : 1 ≤ initSeed
  tDisp : Nat → Nat
  C_step : Nat
  d_step : Nat
  hStepTime : ∀ j : Nat,
    tDisp j < tDisp (j + 1) ∧
    tDisp (j + 1) - tDisp j ≤
      C_step * (wormSize (wormRun base stride restartAdd [initSeed] j) + 2) ^ d_step
  hPosNoBeep : ∀ j : Nat,
    (wormStep base stride restartAdd (wormRun base stride restartAdd [initSeed] j)).1 = false →
    ∀ t : Nat, tDisp j ≤ t → t < tDisp (j + 1) → ¬ Spec.BeepAt M qBeep t
  hRestartBeep : ∀ j : Nat,
    (wormStep base stride restartAdd (wormRun base stride restartAdd [initSeed] j)).1 = true →
    (∃ t : Nat, tDisp j ≤ t ∧ t < tDisp (j + 1) ∧ Spec.BeepAt M qBeep t) ∧
    (wormRun base stride restartAdd [initSeed] j).length ≤ tDisp j

namespace SimulatesWorm

section
variable {M : Spec.Machine} {qBeep base stride restartAdd initSeed : Nat}

/-- Every `SimulatesWorm` instance embeds canonically into `SimulatesPaddedWorm` (`p = 0`). -/
def toSimulatesPaddedWorm (sim : SimulatesWorm M qBeep base stride restartAdd initSeed) :
    SimulatesPaddedWorm M qBeep where
  tDisp := sim.tDisp
  U := wormRun base stride restartAdd [initSeed]
  initSeed := initSeed
  initPad := 0
  hInitSeed := sim.hseed
  hInitWorm := by simp [wormRun]
  C_step := sim.C_step
  d_step := sim.d_step
  hStepTime := sim.hStepTime
  hPos := by
    intro j hall_f
    let Wj := wormRun base stride restartAdd [initSeed] j
    have hspec := splitTrailingZeros_spec Wj
    rcases hsp : splitTrailingZeros Wj with ⟨Y, z⟩
    simp only [hsp] at hspec ⊢
    have hstrip : isStripped Y = true := by
      rcases hspec.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
      · change isAllZero Wj = false at hall_f; rw [hall_f] at ha; cases ha
      · exact hs
    have hemp : Y.isEmpty = false := by
      cases Y with | nil => simp [isStripped] at hstrip | cons _ _ => rfl
    have hstep_f : (wormStep base stride restartAdd Wj).1 = false := by
      simp [wormStep, hsp, hemp]
    refine ⟨sim.hPosNoBeep j hstep_f, stride * z + base, 0, ?_, ?_⟩
    · have := Nat.mul_le_mul_right z sim.hstride
      have := sim.hbase
      omega
    · simp only [List.replicate_zero, List.append_nil]
      change (wormStep base stride restartAdd Wj).2 = _
      simp [wormStep, hsp, hemp]
  hRestart := by
    intro j hall_t
    let Wj := wormRun base stride restartAdd [initSeed] j
    have hrep := (isAllZero_iff_replicate Wj).mp hall_t
    have hsp : splitTrailingZeros Wj = ([], Wj.length) := by
      conv => lhs; rw [hrep]
      exact splitTrailingZeros_allZero Wj.length
    have hstep_t : (wormStep base stride restartAdd Wj).1 = true := by
      simp [wormStep, hsp]
    obtain ⟨hbeep, hlen_t⟩ := sim.hRestartBeep j hstep_t
    refine ⟨hbeep, hlen_t, Wj.length + restartAdd, 0, by dsimp only [Wj]; exact Nat.le_add_right _ _, ?_⟩
    simp only [List.replicate_zero, List.append_nil]
    change (wormStep base stride restartAdd Wj).2 = _
    simp [wormStep, hsp]

theorem beepsInfinitelyOften (sim : SimulatesWorm M qBeep base stride restartAdd initSeed) :
    Spec.BeepsInfinitelyOften M qBeep :=
  sim.toSimulatesPaddedWorm.beepsInfinitelyOften

theorem beepsInfinitelyManyTimes (sim : SimulatesWorm M qBeep base stride restartAdd initSeed) :
    Spec.BeepsInfinitelyManyTimes M qBeep :=
  sim.toSimulatesPaddedWorm.beepsInfinitelyManyTimes

theorem quiet_window (sim : SimulatesWorm M qBeep base stride restartAdd initSeed) (α : E0) :
    ∃ N T : Nat, F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ Spec.BeepAt M qBeep t :=
  sim.toSimulatesPaddedWorm.quiet_window α

theorem count_growth (sim : SimulatesWorm M qBeep base stride restartAdd initSeed) (α : E0) :
    ∃ n t : Nat, (∀ u : Nat, n < Spec.beepCount M qBeep u → t ≤ u) ∧ F α n < t :=
  sim.toSimulatesPaddedWorm.count_growth α

end

end SimulatesWorm

/-! ## 4. Standard Axiom Audit on All Exported Theorems -/

#print axioms wormSize_cand
#print axioms cand_prefix_intact
#print axioms cand_append_one
#print axioms cand_lift_dichotomy
#print axioms drop_two_cand_one_zero
#print axioms ord_cand_lt
#print axioms o_cand_lt
#print axioms worm_battle_terminates
#print axioms worm_beeps_infinitely
#print axioms padded_traj_battle_terminates
#print axioms H_add_normal
#print axioms H_omegaPow_eq_F
#print axioms H_strictMono
#print axioms F_strictMono
#print axioms H_le_of_lt_of_norm_le
#print axioms exists_lt_tau
#print axioms wormNormJ_o_le
#print axioms wormNorm_fund_le
#print axioms wormLtLex_iff_o_lt
#print axioms isNF_cand
#print axioms isNF_wormRun
#print axioms exists_expWorm_gt
#print axioms cand_size_greedy
#print axioms hasPlay_hardy_bound
#print axioms paddedBattle_ge_hardy_tau
#print axioms paddedBattle_dominates_F
#print axioms battlePhi_dominates_F
#print axioms worm_growth_dominates_F
#print axioms SimulatesPaddedWorm.beepsInfinitelyOften
#print axioms SimulatesPaddedWorm.beepsInfinitelyManyTimes
#print axioms SimulatesPaddedWorm.quiet_window
#print axioms SimulatesPaddedWorm.count_growth
#print axioms SimulatesWorm.beepsInfinitelyOften
#print axioms SimulatesWorm.beepsInfinitelyManyTimes
#print axioms SimulatesWorm.quiet_window
#print axioms SimulatesWorm.count_growth

end BeeperPA.Worm

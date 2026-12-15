import BuchholzOrdinals.Ordinal.Growth

/-!
# Parametric Hydra Simulation Domination Engine (`SimulatesBuchholzHydra` → Infinite Beeping & Growth)

Bridges the abstract Turing-machine simulation contract `SimulatesBuchholzHydra M qMark symMark`
with the ordinal final-age calculus `R` (`Growth.lean`) generically for EVERY `[BuchholzLicense]`:
1. `execHydra`: every `T_0` contour `a` from `(t, a, 2 * (x - 1))` (`1 ≤ x`) retires at
   `AtState tRet [] (2 * (R a x - 1))` in `≥ R a x - x` mark-free physical steps.
2. Recurrent round trajectory `(tMark b, tMount b, dRound b)` with exact silence between
   marks, `markedBeepCount ... (tMark b) = b`, `R (seed (dRound b)) 1 ≤ tMark (b + 1)`,
   and super-exponential growth of `dRound b`.
3. Main behavioral & unprovability-bridge endpoints for any `[BuchholzLicense]`:
   - `sim_beeps_infinitely_often`
   - `sim_beeps_infinitely_many_times`
   - `sim_exceeds_cTower_manyTimes`
   - `sim_exceeds_cTower_often`
-/
set_option autoImplicit false

namespace BuchholzOrdinals.Ordinal

open PALogic.Spec
open BuchholzOrdinals

/-! ## 1. Single-Round Mark-Free Operational Execution -/

private theorem execHydra_acc [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    (a : OT) (hacc : Acc T0Rel a) :
    ∀ {t x : Nat}, InT0 a → 1 ≤ x → sim.AtState t a (2 * (x - 1)) →
    ∃ tRet : Nat,
      t + (R a x - x) ≤ tRet ∧
      (∀ s : Nat, t ≤ s → s < tRet → ¬ MarkedBeepAt M qMark symMark s) ∧
      sim.AtState tRet [] (2 * (R a x - 1)) :=
  @Acc.rec OT T0Rel
    (fun a _ => ∀ {t x : Nat}, InT0 a → 1 ≤ x → sim.AtState t a (2 * (x - 1)) →
      ∃ tRet : Nat,
        t + (R a x - x) ≤ tRet ∧
        (∀ s : Nat, t ≤ s → s < tRet → ¬ MarkedBeepAt M qMark symMark s) ∧
        sim.AtState tRet [] (2 * (R a x - 1)))
    (fun a _ ih {t x} ha hx hst => by
      cases hd : otDom a with
      | zero =>
        have ha0 : a = [] := (otDom_eq_zero_iff a).mp hd
        subst ha0
        refine ⟨t, ?_, ?_, ?_⟩
        · rw [R_zero]; omega
        · intro s hs1 hs2; omega
        · rw [R_zero]; exact hst
      | one =>
        have hstep : hydraStep a (2 * (x - 1)) =
            some (stepConstOT a, 2 * (x - 1), false) := by
          simp [hydraStep, hd]
        rcases sim.hWork hst ha hstep with ⟨t', htt', hq1, hst'⟩
        rcases ih (stepConstOT a) (.inl ⟨.inl hd, rfl⟩)
            (InT0_stepConst ha) hx hst' with ⟨tRet, htRet, hq2, hstRet⟩
        rw [R_stepConst (.inl hd)]
        refine ⟨tRet, by omega, ?_, hstRet⟩
        intro s hts hsRet
        by_cases hst_lt : s < t'
        · exact hq1 s hts hst_lt
        · exact hq2 s (by omega) hsRet
      | fan2 =>
        have hstep : hydraStep a (2 * (x - 1)) =
            some (stepConstOT a, 2 * (x - 1), false) := by
          simp [hydraStep, hd]
        rcases sim.hWork hst ha hstep with ⟨t', htt', hq1, hst'⟩
        rcases ih (stepConstOT a) (.inl ⟨.inr hd, rfl⟩)
            (InT0_stepConst ha) hx hst' with ⟨tRet, htRet, hq2, hstRet⟩
        rw [R_stepConst (.inr hd)]
        refine ⟨tRet, by omega, ?_, hstRet⟩
        intro s hts hsRet
        by_cases hst_lt : s < t'
        · exact hq1 s hts hst_lt
        · exact hq2 s (by omega) hsRet
      | omega =>
        have hdiv : (2 * (x - 1)) / 2 = x - 1 := by omega
        have hadd : 2 * (x - 1) + 2 = 2 * ((x + 1) - 1) := by omega
        have hstep : hydraStep a (2 * (x - 1)) =
            some (stepOmegaOT (x - 1) a, 2 * ((x + 1) - 1), true) := by
          simp [hydraStep, hd, hdiv, hadd]
        rcases sim.hWork hst ha hstep with ⟨t', htt', hq1, hst'⟩
        rcases ih (stepOmegaOT (x - 1) a) (.inr ⟨hd, x - 1, rfl⟩)
            (InT0_stepOmega ha hd (x - 1)) (by omega) hst' with ⟨tRet, htRet, hq2, hstRet⟩
        rw [R_stepOmega hd]
        have hge : x + 1 ≤ R (stepOmegaOT (x - 1) a) (x + 1) :=
          R_ge_self_all (stepOmegaOT (x - 1) a) (x + 1)
        refine ⟨tRet, by omega, ?_, hstRet⟩
        intro s hts hsRet
        by_cases hst_lt : s < t'
        · exact hq1 s hts hst_lt
        · exact hq2 s (by omega) hsRet
      | typed u =>
        exact False.elim (InT0_not_typed ha u hd))
    a hacc

theorem execHydra [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    {a : OT} {t x : Nat}
    (ha : InT0 a) (hx : 1 ≤ x) (hst : sim.AtState t a (2 * (x - 1))) :
    ∃ tRet : Nat,
      t + (R a x - x) ≤ tRet ∧
      (∀ s : Nat, t ≤ s → s < tRet → ¬ MarkedBeepAt M qMark symMark s) ∧
      sim.AtState tRet [] (2 * (R a x - 1)) :=
  execHydra_acc sim a (acc_T0Rel a) ha hx hst

/-! ## 2. Recurrent Round Depth `dRound` & Super-Exponential Growth -/

/-- Seed depth `d_b` mounted at the start of battle round `b`. -/
noncomputable def dRound [HydraRule] : Nat → Nat
  | 0 => 1
  | b + 1 => 2 * (R (seed (dRound b)) 1 - 1) + 1

theorem dRound_pos [HydraRule] (b : Nat) : 1 ≤ dRound b := by
  cases b <;> simp [dRound]

theorem seed_eq_cTower_pred {d : Nat} (hd : 1 ≤ d) :
    seed d = cTower (d - 1) := by
  cases d with
  | zero => omega
  | succ r => rfl

theorem dRound_succ_ge_pow [BuchholzLicense] (b : Nat) :
    2 ^ (dRound b) + 1 ≤ dRound (b + 1) := by
  have hd : 1 ≤ dRound b := dRound_pos b
  have hseed : seed (dRound b) = cTower (dRound b - 1) := seed_eq_cTower_pred hd
  have hexp : 1 + 2 ^ (dRound b - 1) ≤ R (seed (dRound b)) 1 := by
    rw [hseed]
    exact R_cTower_exp_lower (dRound b - 1) (Nat.le_refl 1)
  have hpow : 2 * 2 ^ (dRound b - 1) = 2 ^ (dRound b) := by
    cases hdb : dRound b with
    | zero => omega
    | succ m =>
      simp [Nat.pow_succ]
      omega
  dsimp [dRound]
  omega

private theorem two_mul_le_two_pow {d : Nat} (hd : 4 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 3
    · subst h; decide
    · have hn : 4 ≤ n := by omega
      have ihn := ih hn
      rw [Nat.pow_succ]
      omega

theorem dRound_ge_linear [BuchholzLicense] (k : Nat) : 9 * (k + 1) ≤ dRound (k + 2) := by
  induction k with
  | zero =>
    change 9 * 1 ≤ dRound 2
    have h0 : dRound 0 = 1 := rfl
    have h1 : 2 ^ (dRound 0) + 1 ≤ dRound 1 := dRound_succ_ge_pow 0
    rw [h0] at h1
    have h2 : 2 ^ (dRound 1) + 1 ≤ dRound 2 := dRound_succ_ge_pow 1
    have hpow3 : 8 ≤ 2 ^ (dRound 1) := by
      have hd1 : 3 ≤ dRound 1 := h1
      have : 2 ^ 3 ≤ 2 ^ (dRound 1) := Nat.pow_le_pow_right (by decide) hd1
      simpa using this
    omega
  | succ k ih =>
    change 9 * (k + 1 + 1) ≤ dRound (k + 3)
    have hge4 : 4 ≤ dRound (k + 2) := by omega
    have hstep : 2 ^ (dRound (k + 2)) + 1 ≤ dRound (k + 3) := dRound_succ_ge_pow (k + 2)
    have hmul : 2 * dRound (k + 2) ≤ 2 ^ (dRound (k + 2)) := two_mul_le_two_pow hge4
    omega

/-! ## 3. Full Physical Round Sequence (`tMark`, `tMount`) & Exact Mark Counting -/

private def IsNextRound [HydraRule]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    (b tPrevMount tMk tMt : Nat) : Prop :=
  tPrevMount + (R (seed (dRound b)) 1 - 1) ≤ tMk ∧
  tMk < tMt ∧
  MarkedBeepAt M qMark symMark tMk ∧
  (∀ s : Nat, tPrevMount ≤ s → s < tMt → s ≠ tMk → ¬ MarkedBeepAt M qMark symMark s) ∧
  sim.AtState tMt (seed (dRound (b + 1))) 0

private theorem exists_nextRound [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    (b tPrevMount : Nat)
    (hmount : sim.AtState tPrevMount (seed (dRound b)) 0) :
    ∃ p : Nat × Nat, IsNextRound sim b tPrevMount p.1 p.2 := by
  rcases execHydra sim (a := seed (dRound b)) (t := tPrevMount) (x := 1)
      (InT0_seed _) (Nat.le_refl 1) hmount with ⟨tRet, hRet, hqWork, hAtRet⟩
  rcases sim.hRenew hAtRet with ⟨tMk, tMt, hRetMk, hMkMt, hBeep, hqRenew, hNextMount⟩
  refine ⟨(tMk, tMt), Nat.le_trans hRet hRetMk, hMkMt, hBeep, ?_, hNextMount⟩
  intro s hs1 hs2 hne
  by_cases hsRet : s < tRet
  · exact hqWork s hs1 hsRet
  · exact hqRenew s (by omega) hs2 hne

/-- Bundled checkpoint `(tMark b, tMount b)` at round `b`. -/
private noncomputable def roundPair [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    (b : Nat) → { p : Nat × Nat //
      p.1 < p.2 ∧
      MarkedBeepAt M qMark symMark p.1 ∧
      sim.AtState p.2 (seed (dRound b)) 0 }
  | 0 =>
    ⟨(sim.tBootMark, sim.tBootMount), sim.hBootOrder, sim.hBootBeep, sim.hBootMount⟩
  | b0 + 1 =>
    let prev := roundPair sim b0
    let hex := exists_nextRound sim b0 prev.1.2 prev.2.2.2
    let nxt := Classical.choose hex
    let hspec := Classical.choose_spec hex
    ⟨nxt, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2⟩

/-- Physical step of the `(b + 1)`-st marked transition (`b = 0` is `tBootMark`). -/
noncomputable def tMarkRound [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) : Nat :=
  (roundPair sim b).1.1

/-- Physical step mounting `seed (dRound b)` (`b = 0` is `tBootMount`). -/
noncomputable def tMountRound [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) : Nat :=
  (roundPair sim b).1.2

private theorem round_succ_spec [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    IsNextRound sim b (tMountRound sim b)
      (tMarkRound sim (b + 1)) (tMountRound sim (b + 1)) :=
  Classical.choose_spec (exists_nextRound sim b (roundPair sim b).1.2 (roundPair sim b).2.2.2)

theorem tMarkRound_lt_tMountRound [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    tMarkRound sim b < tMountRound sim b :=
  (roundPair sim b).2.1

theorem tMarkRound_beep [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    MarkedBeepAt M qMark symMark (tMarkRound sim b) :=
  (roundPair sim b).2.2.1

theorem tMarkRound_zero [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    tMarkRound sim 0 = sim.tBootMark := rfl

theorem tMountRound_zero [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    tMountRound sim 0 = sim.tBootMount := rfl

theorem tMountRound_step_le_tMarkRound_succ [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    tMountRound sim b + (R (seed (dRound b)) 1 - 1) ≤ tMarkRound sim (b + 1) :=
  (round_succ_spec sim b).1

theorem quiet_round_interval [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat)
    {s : Nat} (hs1 : tMountRound sim b ≤ s) (hs2 : s < tMountRound sim (b + 1))
    (hne : s ≠ tMarkRound sim (b + 1)) :
    ¬ MarkedBeepAt M qMark symMark s :=
  (round_succ_spec sim b).2.2.2.1 s hs1 hs2 hne

theorem quiet_boot_interval [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    {s : Nat} (hs : s < tMountRound sim 0) (hne : s ≠ tMarkRound sim 0) :
    ¬ MarkedBeepAt M qMark symMark s := by
  rw [tMountRound_zero] at hs
  rw [tMarkRound_zero] at hne
  exact sim.hBootQuiet s hs hne

theorem tMarkRound_lt_succ [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    tMarkRound sim b < tMarkRound sim (b + 1) := by
  have h1 := tMarkRound_lt_tMountRound sim b
  have h2 := tMountRound_step_le_tMarkRound_succ sim b
  omega

theorem self_le_tMarkRound [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    b ≤ tMarkRound sim b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    have hlt := tMarkRound_lt_succ sim b
    omega

theorem tMountRound_pos [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    1 ≤ tMountRound sim b := by
  have hlt := tMarkRound_lt_tMountRound sim b
  omega

theorem R_seed_le_tMarkRound_succ [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    R (seed (dRound b)) 1 ≤ tMarkRound sim (b + 1) := by
  have hpos : 1 ≤ tMountRound sim b := tMountRound_pos sim b
  have hstep := tMountRound_step_le_tMarkRound_succ sim b
  have hrpos : 1 ≤ R (seed (dRound b)) 1 := R_ge_self 1 (InT0_seed _)
  omega

theorem no_beep_before_tMarkRound_zero [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark)
    {s : Nat} (hs : s < tMarkRound sim 0) :
    ¬ MarkedBeepAt M qMark symMark s :=
  quiet_boot_interval sim (Nat.lt_trans hs (tMarkRound_lt_tMountRound sim 0)) (by omega)

theorem no_beep_between_tMarkRounds [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat)
    {s : Nat} (hs1 : tMarkRound sim b < s) (hs2 : s < tMarkRound sim (b + 1)) :
    ¬ MarkedBeepAt M qMark symMark s := by
  have hmt : s < tMountRound sim (b + 1) :=
    Nat.lt_trans hs2 (tMarkRound_lt_tMountRound sim (b + 1))
  by_cases hprev : s < tMountRound sim b
  · cases b with
    | zero =>
      exact quiet_boot_interval sim hprev (by omega)
    | succ b0 =>
      have hb0_mt : tMountRound sim b0 ≤ tMarkRound sim (b0 + 1) := by
        have := tMountRound_step_le_tMarkRound_succ sim b0
        omega
      exact quiet_round_interval sim b0 (by omega) hprev (by omega)
  · exact quiet_round_interval sim b (by omega) hmt (by omega)

/-! ## 4. Exact `markedBeepCount` Helpers -/

private theorem markedBeepAt_iff_bool
    {M : Machine} {qMark : Nat} {symMark : Bool} (t : Nat) :
    (((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)) = true ↔
      MarkedBeepAt M qMark symMark t := by
  simp [MarkedBeepAt, Bool.and_eq_true, beq_iff_eq]

private theorem markedBeepCount_succ_of_beep
    {M : Machine} {qMark : Nat} {symMark : Bool} {t : Nat}
    (hb : MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark (t + 1) = markedBeepCount M qMark symMark t + 1 := by
  have htrue : (((run M t).state == some qMark) &&
      ((run M t).tape (run M t).head == symMark)) = true :=
    (markedBeepAt_iff_bool t).mpr hb
  simp [markedBeepCount, htrue]

private theorem markedBeepCount_succ_of_not_beep
    {M : Machine} {qMark : Nat} {symMark : Bool} {t : Nat}
    (hnb : ¬ MarkedBeepAt M qMark symMark t) :
    markedBeepCount M qMark symMark (t + 1) = markedBeepCount M qMark symMark t := by
  have hfalse : (((run M t).state == some qMark) &&
      ((run M t).tape (run M t).head == symMark)) = false := by
    cases h : (((run M t).state == some qMark) &&
        ((run M t).tape (run M t).head == symMark))
    · rfl
    · exact False.elim (hnb ((markedBeepAt_iff_bool t).mp h))
  simp [markedBeepCount, hfalse]

private theorem markedBeepCount_eq_of_quiet
    {M : Machine} {qMark : Nat} {symMark : Bool} {t1 t2 : Nat}
    (hle : t1 ≤ t2)
    (hq : ∀ s : Nat, t1 ≤ s → s < t2 → ¬ MarkedBeepAt M qMark symMark s) :
    markedBeepCount M qMark symMark t2 = markedBeepCount M qMark symMark t1 := by
  induction t2 with
  | zero =>
    have : t1 = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    rfl
  | succ t2 ih =>
    by_cases h : t1 = t2 + 1
    · subst h; rfl
    · have hle' : t1 ≤ t2 := by omega
      rw [markedBeepCount_succ_of_not_beep (hq t2 hle' (Nat.lt_succ_self t2))]
      exact ih hle' (fun s hs1 hs2 => hq s hs1 (Nat.lt_trans hs2 (Nat.lt_succ_self t2)))

private theorem markedBeepCount_mono
    {M : Machine} {qMark : Nat} {symMark : Bool} {t1 t2 : Nat}
    (hle : t1 ≤ t2) :
    markedBeepCount M qMark symMark t1 ≤ markedBeepCount M qMark symMark t2 := by
  induction t2 with
  | zero =>
    have : t1 = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Nat.le_refl _
  | succ t2 ih =>
    by_cases h : t1 = t2 + 1
    · subst h; exact Nat.le_refl _
    · have hle' : t1 ≤ t2 := by omega
      have ih' := ih hle'
      simp only [markedBeepCount]
      split <;> omega

theorem markedBeepCount_at_round [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (b : Nat) :
    markedBeepCount M qMark symMark (tMarkRound sim b) = b ∧
    markedBeepCount M qMark symMark (tMountRound sim b) = b + 1 := by
  induction b with
  | zero =>
    have hc_mk : markedBeepCount M qMark symMark (tMarkRound sim 0) = 0 := by
      rw [markedBeepCount_eq_of_quiet (Nat.zero_le _)
        (fun s _ hs => no_beep_before_tMarkRound_zero sim hs)]
      rfl
    have hc_mk1 : markedBeepCount M qMark symMark (tMarkRound sim 0 + 1) = 1 := by
      rw [markedBeepCount_succ_of_beep (tMarkRound_beep sim 0), hc_mk]
    have hc_mt : markedBeepCount M qMark symMark (tMountRound sim 0) = 1 := by
      rw [markedBeepCount_eq_of_quiet (tMarkRound_lt_tMountRound sim 0)
        (fun s hs1 hs2 => quiet_boot_interval sim hs2 (by omega)), hc_mk1]
    exact ⟨hc_mk, hc_mt⟩
  | succ b ih =>
    have hle1 : tMountRound sim b ≤ tMarkRound sim (b + 1) := by
      have := tMountRound_step_le_tMarkRound_succ sim b
      omega
    have hc_mk : markedBeepCount M qMark symMark (tMarkRound sim (b + 1)) = b + 1 := by
      rw [markedBeepCount_eq_of_quiet hle1
        (fun s hs1 hs2 => quiet_round_interval sim b hs1
          (Nat.lt_trans hs2 (tMarkRound_lt_tMountRound sim (b + 1))) (by omega)), ih.2]
    have hc_mk1 : markedBeepCount M qMark symMark (tMarkRound sim (b + 1) + 1) = b + 2 := by
      rw [markedBeepCount_succ_of_beep (tMarkRound_beep sim (b + 1)), hc_mk]
    have hc_mt : markedBeepCount M qMark symMark (tMountRound sim (b + 1)) = b + 2 := by
      rw [markedBeepCount_eq_of_quiet (tMarkRound_lt_tMountRound sim (b + 1))
        (fun s hs1 hs2 => quiet_round_interval sim b (by omega) hs2 (by omega)), hc_mk1]
    exact ⟨hc_mk, hc_mt⟩

/-! ## 5. Main Behavioral & Proof-Bound Domination Theorems -/

/-- `M` fires `(qMark, symMark)` at arbitrarily large step numbers. -/
theorem sim_beeps_infinitely_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark := by
  intro N
  exact ⟨tMarkRound sim N, self_le_tMarkRound sim N, tMarkRound_beep sim N⟩

/-- `M` accumulates arbitrarily many firings of `(qMark, symMark)`. -/
theorem sim_beeps_infinitely_many_times [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  intro n
  refine ⟨tMountRound sim n, ?_⟩
  rw [(markedBeepCount_at_round sim n).2]
  exact Nat.lt_succ_self n

private theorem iterStepBound_ge_succ [BuchholzLicense] (r K b : Nat) :
    b + 1 ≤ iterStepBound r K b := by
  induction b with
  | zero =>
    dsimp [iterStepBound]
    have h4 : 4 ≤ max K 4 := Nat.le_max_right K 4
    have hge := R_ge_self (max K 4) (InT0_cTower r)
    omega
  | succ b ih =>
    dsimp [iterStepBound]
    have harg : 2 * iterStepBound r K b + 4 ≤ max K (2 * iterStepBound r K b + 4) :=
      Nat.le_max_right _ _
    have hge := R_ge_self (max K (2 * iterStepBound r K b + 4)) (InT0_cTower r)
    omega

/-- No fixed `cTower r` proof bound can bound the witness time of `MarkedBeepsInfinitelyManyTimes`. -/
theorem sim_exceeds_cTower_manyTimes [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (r K : Nat) :
    ¬ (∀ n : Nat, ∃ t : Nat,
        2 * t + 2 < R (cTower r) (max K (2 * n + 2)) ∧
        n < markedBeepCount M qMark symMark t) := by
  intro hall
  let s := max r (K + 2) + 2
  let b := s + 6
  rcases hall (b + 1) with ⟨t, hbound, hcnt⟩
  -- Since `markedBeepCount ... (tMarkRound sim (b + 1)) = b + 1`, we must have `tMarkRound sim (b + 1) < t`
  have ht_gt : tMarkRound sim (b + 1) < t := by
    apply Classical.byContradiction
    intro hle
    have hmono := markedBeepCount_mono (M := M) (qMark := qMark) (symMark := symMark)
      (Nat.le_of_not_lt hle)
    rw [(markedBeepCount_at_round sim (b + 1)).1] at hmono
    omega
  -- Upper bound on `R (cTower r) (max K (2 * (b + 1) + 2))` via `iterStepBound`
  have hb_iter : b + 1 ≤ iterStepBound r K b := iterStepBound_ge_succ r K b
  have harg_le : max K (2 * (b + 1) + 2) ≤ max K (2 * iterStepBound r K b + 4) := by
    apply Nat.max_le.mpr
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
  have harg_pos : 1 ≤ max K (2 * (b + 1) + 2) := by
    have : 2 * (b + 1) + 2 ≤ max K (2 * (b + 1) + 2) := Nat.le_max_right _ _
    omega
  have hr_le : R (cTower r) (max K (2 * (b + 1) + 2)) ≤ iterStepBound r K (b + 1) :=
    R_mono_arg (InT0_cTower r) harg_pos harg_le
  have hiter_lt : iterStepBound r K (b + 1) < R (cTower (s + 3 * (b + 1) + 3)) 1 :=
    iterStepBound_lt_cTower r K (b + 1)
  -- Lower bound on `tMarkRound sim (b + 1)` via `dRound b`
  have hd_lin : 9 * (s + 5) ≤ dRound b := dRound_ge_linear (s + 4)
  have hd_pos : 1 ≤ dRound b := dRound_pos b
  have hidx : s + 3 * (b + 1) + 3 ≤ dRound b - 1 := by
    dsimp [b] at hd_lin ⊢
    omega
  have hct_le : R (cTower (s + 3 * (b + 1) + 3)) 1 ≤ R (seed (dRound b)) 1 := by
    rw [seed_eq_cTower_pred hd_pos]
    exact R_cTower_mono_idx hidx (Nat.le_refl 1)
  have hseed_le : R (seed (dRound b)) 1 ≤ tMarkRound sim (b + 1) :=
    R_seed_le_tMarkRound_succ sim b
  omega

/-- No fixed `cTower r` proof bound can bound the witness time of `MarkedBeepsInfinitelyOften`. -/
theorem sim_exceeds_cTower_often [BuchholzLicense]
    {M : Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesBuchholzHydra M qMark symMark) (r K : Nat) :
    ¬ (∀ N : Nat, ∃ t : Nat,
        N ≤ t ∧
        2 * t + 2 < R (cTower r) (max K (2 * N + 2)) ∧
        MarkedBeepAt M qMark symMark t) := by
  intro hall
  -- Prove by induction on `k` that `2 * tMarkRound sim k + 2 < iterStepBound r K k`
  have hmark_iter : ∀ k : Nat, 2 * tMarkRound sim k + 2 < iterStepBound r K k := by
    intro k
    induction k with
    | zero =>
      rcases hall 0 with ⟨t, _, hbt, hbeep⟩
      change 2 * t + 2 < R (cTower r) (max K 2) at hbt
      have ht0 : tMarkRound sim 0 ≤ t := by
        apply Classical.byContradiction
        intro hlt
        exact no_beep_before_tMarkRound_zero sim (Nat.lt_of_not_ge hlt) hbeep
      have harg_le : max K 2 ≤ max K 4 :=
        Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩
      have harg_pos : 1 ≤ max K 2 :=
        Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_max_right K 2)
      have hr_le : R (cTower r) (max K 2) ≤ iterStepBound r K 0 :=
        R_mono_arg (InT0_cTower r) harg_pos harg_le
      omega
    | succ k ih =>
      rcases hall (tMarkRound sim k + 1) with ⟨t, hNt, hbt, hbeep⟩
      have htk1 : tMarkRound sim (k + 1) ≤ t := by
        apply Classical.byContradiction
        intro hlt
        exact no_beep_between_tMarkRounds sim k (by omega) (Nat.lt_of_not_ge hlt) hbeep
      have harg_le : max K (2 * (tMarkRound sim k + 1) + 2) ≤
          max K (2 * iterStepBound r K k + 4) := by
        apply Nat.max_le.mpr
        exact ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
      have harg_pos : 1 ≤ max K (2 * (tMarkRound sim k + 1) + 2) := by
        have : 2 * (tMarkRound sim k + 1) + 2 ≤ max K (2 * (tMarkRound sim k + 1) + 2) :=
          Nat.le_max_right _ _
        omega
      have hr_le : R (cTower r) (max K (2 * (tMarkRound sim k + 1) + 2)) ≤
          iterStepBound r K (k + 1) :=
        R_mono_arg (InT0_cTower r) harg_pos harg_le
      omega
  let s := max r (K + 2) + 2
  let b := s + 6
  have hupper1 : 2 * tMarkRound sim (b + 1) + 2 < iterStepBound r K (b + 1) :=
    hmark_iter (b + 1)
  have hupper2 : iterStepBound r K (b + 1) < R (cTower (s + 3 * (b + 1) + 3)) 1 :=
    iterStepBound_lt_cTower r K (b + 1)
  have hd_lin : 9 * (s + 5) ≤ dRound b := dRound_ge_linear (s + 4)
  have hd_pos : 1 ≤ dRound b := dRound_pos b
  have hidx : s + 3 * (b + 1) + 3 ≤ dRound b - 1 := by
    dsimp [b] at hd_lin ⊢
    omega
  have hct_le : R (cTower (s + 3 * (b + 1) + 3)) 1 ≤ R (seed (dRound b)) 1 := by
    rw [seed_eq_cTower_pred hd_pos]
    exact R_cTower_mono_idx hidx (Nat.le_refl 1)
  have hseed_le : R (seed (dRound b)) 1 ≤ tMarkRound sim (b + 1) :=
    R_seed_le_tMarkRound_succ sim b
  omega

end BuchholzOrdinals.Ordinal

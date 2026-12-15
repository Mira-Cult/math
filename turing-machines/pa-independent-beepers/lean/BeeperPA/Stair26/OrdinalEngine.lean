import BeeperPA.Stair26.Defs
import BeeperPA.Stair26.SmoothedRank
import BeeperPA.Stair26.SmoothedGreedy
import BeeperPA.Worm.Plays
import BeeperPA.MarkedPA

/-!
# Smoothed-Worm `100L` Hardy Growth and First-Order PA Engine for `Stair26`

Completes the ordinal termination, `100L` limit-marker Hardy growth, and first-order Peano
Arithmetic unprovability / independence engine for `Stair26` (`kapila-stair-transition-beeper-26`):

1. **Staircase Battles (`IsStairBattle`) & Termination (`stair_traj_battle_terminates`)**:
   Every trajectory evolving via `W (i + 1) = cand Y (z + 1)` on non-all-zero worms terminates
   at an all-zero worm in finitely many steps, preserving `InSF` (`InSF_of_stair_steps`).
2. **`100L` Limit-Marker Hardy Growth (`stairBattle_ge_hardy_tau`, `stairBattle_dominates_F`)**:
   Using `100L` limit markers `ω² · δ_i + ω · r` (`0 ≤ r < 100L`) of smoothed norm at most
   `U(L) = 25 * L^2 + 300 * L`, every staircase battle from `stair r` eventually dominates
   `F α (C * (r + 10) ^ d + C)` for every `α < ε₀` and polynomial `(C, d)`.
3. **Marked Staircase Simulation (`SimulatesMarkedStairWorm`) & PA Independence**:
   Proves infinite marked beeping, true Σ₁/Π₂ PA trace semantics, PA unprovability, and full
   first-order PA independence (`¬ Derives φ ∧ ¬ Derives (¬ φ)`) across all three standard
   sentence encodings (`markedBeepsInfinitelyOftenForm`, `markedNotEventuallySilentForm`,
   and `markedBeepsInfinitelyManyTimesForm`).
-/

set_option autoImplicit false

namespace BeeperPA.Stair26

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Staircase Battles (`IsStairBattle`) and `InSF` Preservation -/

/-- A sequence `W 0, ..., W D` is a staircase battle of length `D` if:
    - for every `i < D`, `W i` splits into `(Y, z)` with `Y` stripped and `W (i + 1) = cand Y (z + 1)`;
    - at `i = D`, `isAllZero (W D) = true` and `1 ≤ (W D).length`. -/
def IsStairBattle (W : Nat → Worm) (D : Nat) : Prop :=
  (∀ i < D,
    let (Y, z) := splitTrailingZeros (W i)
    isStripped Y = true ∧ W (i + 1) = cand Y (z + 1)) ∧
  isAllZero (W D) = true ∧ 1 ≤ (W D).length

/-- Every `IsStairBattle` is a special case (`m = z + 1`, `p = 0`) of `Worm.IsPaddedBattle`. -/
theorem IsStairBattle.toPaddedBattle {W : Nat → Worm} {D : Nat}
    (hb : IsStairBattle W D) : IsPaddedBattle W D := by
  refine ⟨?_, hb.2.1⟩
  intro i hi
  have hstep := hb.1 i hi
  rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
  simp only [hsp] at hstep ⊢
  exact ⟨hstep.1, z + 1, 0, Nat.le_refl _, by simp [hstep.2]⟩

/-- Every trajectory taking `cand Y (z + 1)` on non-all-zero worms from a nonempty start
    reaches a nonempty all-zero worm in finitely many steps. -/
theorem stair_traj_battle_terminates (W : Nat → Worm) (hne0 : W 0 ≠ [])
    (hstep : ∀ i : Nat, isAllZero (W i) = false →
      let (Y, z) := splitTrailingZeros (W i)
      W (i + 1) = cand Y (z + 1)) :
    ∃ D : Nat, IsStairBattle W D ∧ ∀ i < D, isAllZero (W i) = false := by
  obtain ⟨D, hend, hpre⟩ := padded_traj_terminates_aux _ W rfl (fun i hi => by
    have h := hstep i hi
    rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
    simp only [hsp] at h ⊢
    exact ⟨z + 1, 0, by simp [h]⟩)
  have hne_all : ∀ i ≤ D, W i ≠ [] := by
    intro i
    induction i with
    | zero => intro _; exact hne0
    | succ j ihj =>
      intro hj1
      have hj_lt : j < D := by omega
      have hall_f := hpre j hj_lt
      have hst := hstep j hall_f
      rcases hsp : splitTrailingZeros (W j) with ⟨Y, z⟩
      simp only [hsp] at hst
      rw [hst]
      have hlen := (cand_prefix_and_length Y (z + 1)).2
      cases h : cand Y (z + 1) with
      | nil => simp [h] at hlen
      | cons _ _ => exact cons_ne_nil_worm _ _
  have hlen_D : 1 ≤ (W D).length := by
    cases h : W D with
    | nil => exact absurd h (hne_all D (Nat.le_refl D))
    | cons _ _ => simp
  refine ⟨D, ⟨?_, hend, hlen_D⟩, hpre⟩
  intro i hi
  have hall_f := hpre i hi
  have hspec := splitTrailingZeros_spec (W i)
  have hst := hstep i hall_f
  rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
  simp only [hsp] at hspec hst ⊢
  have hstrip : isStripped Y = true := by
    rcases hspec.2 with ⟨_, hall', _⟩ | ⟨hs, _⟩
    · rw [hall_f] at hall'; cases hall'
    · exact hs
  exact ⟨hstrip, hst⟩

theorem IsStairBattle.inSF_at {W : Nat → Worm} {D : Nat}
    (hb : IsStairBattle W D) (h0 : InSF (W 0)) :
    ∀ i ≤ D, InSF (W i) := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj1
    have hj_lt : j < D := by omega
    have hstep := hb.1 j hj_lt
    have hSF_j := ih (by omega)
    have hYj_sf : InSF (splitTrailingZeros (W j)).1 := InSF_stripped hSF_j
    rcases hsp : splitTrailingZeros (W j) with ⟨Y, z⟩
    simp only [hsp] at hstep hYj_sf
    rw [hstep.2]
    exact cand_inSF_stripped hYj_sf hstep.1 (z + 1)

/-! ## 2. The `100L` Limit-Marker Hardy Bound (`stairBattle_ge_hardy_tau`, `stairBattle_dominates_F`) -/

/-- Smoothed budget curve `U(L) = 25 * L^2 + 300 * L` (`README.md` line 351). -/
def stairBudget (L : Nat) : Nat :=
  25 * L ^ 2 + 300 * L

/-- Initial staircase size threshold for level `j`: `U(8 * (j + 1)^2 + 1000)`. -/
def stairThreshold (j : Nat) : Nat :=
  stairBudget (8 * (j + 1) ^ 2 + 1000)

/-- Cumulative dispatch index across variable-length groups `100 * (t + 0), ..., 100 * (t + i - 1)`. -/
def cumGroupSteps (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => cumGroupSteps t i + 100 * (t + i)

theorem stairBudget_step {L : Nat} (hL : 7 ≤ L) :
    stairBudget (L + 1) ≤ stairBudget L + 100 * L := by
  unfold stairBudget
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  omega

/-- Single-group transition lemma: `100 * L` positive battle dispatches carry the limit-marker
    bound from `ω² · α + ω · (100L)` down to `ω² · α` while raising true worm budget from
    `stairBudget L` to at least `stairBudget (L + 1)`. -/
theorem stairBattle_group_step {W : Nat → Worm} {D : Nat}
    (hb : IsStairBattle W D)
    {idx L : Nat} {α : E0}
    (hα : α ≠ 0) (hL7 : 7 ≤ L) (hα_norm : wormNorm α ≤ L)
    (hidx_le : idx ≤ D)
    (hSF_idx : InSF (W idx))
    (hsz_idx : stairBudget L ≤ wormSize (W idx))
    (hmark_idx : omegaSqMul α + omegaMul (100 * L) ≤ o (splitTrailingZeros (W idx)).1) :
    idx + 100 * L ≤ D ∧
    InSF (W (idx + 100 * L)) ∧
    stairBudget (L + 1) ≤ wormSize (W (idx + 100 * L)) ∧
    omegaSqMul α ≤ o (splitTrailingZeros (W (idx + 100 * L))).1 := by
  have hpad := hb.toPaddedBattle
  have dinner : ∀ s ≤ 100 * L,
      idx + s ≤ D ∧
      InSF (W (idx + s)) ∧
      stairBudget L + s ≤ wormSize (W (idx + s)) ∧
      omegaSqMul α + omegaMul (100 * L - s) ≤ o (splitTrailingZeros (W (idx + s))).1 := by
    intro s
    induction s with
    | zero =>
      intro _
      simpa using ⟨hidx_le, hSF_idx, hsz_idx, hmark_idx⟩
    | succ s ih =>
      intro hs1_le
      obtain ⟨hs_le_D, hSF_s, hsz_s, hmark_s⟩ := ih (by omega)
      have hs_lt_D : idx + s < D := by
        rcases Nat.lt_or_eq_of_le hs_le_D with hlt | heq
        · exact hlt
        · rw [heq] at hmark_s
          have hrep := (isAllZero_iff_replicate (W D)).mp hb.2.1
          rw [hrep, splitTrailingZeros_allZero, o_nil] at hmark_s
          have hlim_cur := omegaSqMul_add_omegaMul_isLimit hα (100 * L - s)
          have hpos : (0 : E0) < omegaSqMul α + omegaMul (100 * L - s) :=
            pos_of_ne_zero (isLimit_iff.mp hlim_cur).1
          exact absurd (lt_of_lt_of_le hpos hmark_s) (lt_irrefl 0)
      have hstep_s := hb.1 (idx + s) hs_lt_D
      have hspec_s := splitTrailingZeros_spec (W (idx + s))
      have hY_sf : InSF (splitTrailingZeros (W (idx + s))).1 := InSF_stripped hSF_s
      rcases hsp_s : splitTrailingZeros (W (idx + s)) with ⟨Ys, zs⟩
      simp only [hsp_s] at hstep_s hspec_s hY_sf hmark_s
      obtain ⟨hstrip_Ys, hW_next⟩ := hstep_s
      have hidx_next : idx + (s + 1) = idx + s + 1 := by omega
      have hSF_next : InSF (W (idx + (s + 1))) := by
        rw [hidx_next, hW_next]
        exact cand_inSF_stripped hY_sf hstrip_Ys (zs + 1)
      have hsz_next : stairBudget L + (s + 1) ≤ wormSize (W (idx + (s + 1))) := by
        rw [hidx_next]
        have hinc := hpad.wormSize_step_gt hs_lt_D
        omega
      let M_next := omegaSqMul α + omegaMul (100 * L - (s + 1))
      have hM_lt : M_next < o Ys := by
        have hlt_om : omegaMul (100 * L - (s + 1)) < omegaMul (100 * L - s) :=
          omegaMul_strictMono (by omega)
        exact lt_of_lt_of_le (add_lt_add_left hlt_om (omegaSqMul α)) hmark_s
      have hsz_Ws : wormSize (W (idx + s)) = wormSize Ys + zs := by
        conv => lhs; rw [hspec_s.1]
        rw [wormSize_append, wormSize_replicate_zero]
      have hM_budget : smoothNorm M_next ≤ wormSize Ys + (zs + 1) := by
        have hbnd : smoothNorm M_next ≤ stairBudget L :=
          smoothNorm_limit_marker_budget hα hα_norm (by omega)
        omega
      have hgreedy : M_next ≤ o (cand Ys (zs + 1)) :=
        cand_smooth_greedy hY_sf hstrip_Ys (zs + 1) hM_lt hM_budget
      refine ⟨hs_lt_D, hSF_next, hsz_next, ?_⟩
      rw [hidx_next, hW_next]
      let Ynext := (splitTrailingZeros (cand Ys (zs + 1))).1
      let q := (splitTrailingZeros (cand Ys (zs + 1))).2
      have hcand_eq : cand Ys (zs + 1) = Ynext ++ List.replicate q 0 :=
        (splitTrailingZeros_spec (cand Ys (zs + 1))).1
      have ho_cand : o (cand Ys (zs + 1)) = o Ynext + ofNat q := by
        conv => lhs; rw [hcand_eq]
        exact o_append_replicate_zero Ynext q
      rw [ho_cand] at hgreedy
      have hM_lim : M_next.isLimit = true :=
        omegaSqMul_add_omegaMul_isLimit hα (100 * L - (s + 1))
      rcases lt_or_ge (o Ynext) M_next with hbad | hok
      · exact absurd (add_ofNat_lt_of_isLimit hM_lim hbad q) (not_lt_iff_le.mpr hgreedy)
      · exact hok
  obtain ⟨hD_end, hSF_end, hsz_end, hmark_end⟩ := dinner (100 * L) (Nat.le_refl _)
  have hsub0 : 100 * L - 100 * L = 0 := Nat.sub_self _
  rw [hsub0] at hmark_end
  have hbud := stairBudget_step hL7
  exact ⟨hD_end, hSF_end, by omega, by simpa using hmark_end⟩

/-- **`100L` Limit-Marker Theorem (`stairBattle_ge_hardy_tau`)**:
    For every `j : Nat`, if `stairThreshold j ≤ r`, then every staircase battle starting at
    `stair r` terminates with all-zero length strictly exceeding `H (tau (j + 1)) (j + 1)`. -/
theorem stairBattle_ge_hardy_tau {j r D : Nat} {W : Nat → Worm}
    (hr : stairThreshold j ≤ r)
    (hW0 : W 0 = stair r)
    (hb : IsStairBattle W D) :
    H (tau (j + 1)) (j + 1) < (W D).length := by
  let t := 8 * (j + 1) ^ 2 + 1000
  change stairBudget t ≤ r at hr
  have ht7 : 7 ≤ t := by dsimp only [t]; omega
  have hr1 : 1 ≤ r := by
    unfold stairBudget at hr
    have : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (by omega)
    omega
  have hτ_pos : (0 : E0) < tau (j + 1) := omegaPow_pos (tau j)
  have hτ_norm : wormNorm (tau (j + 1)) = j + 1 := wormNorm_tau_succ j
  obtain ⟨T, hT_hardy, hp⟩ :=
    hasPlay_hardy_bound (tau (j + 1)) hτ_pos t (by rw [hτ_norm]; exact Nat.le_refl t)
  rw [hτ_norm] at hT_hardy
  have hj1_le_div : j + 1 ≤ t / (8 * (j + 1)) := by
    apply le_div_of_mul_le (by omega)
    dsimp only [t]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm (j + 1) 8, Nat.mul_assoc]
    exact Nat.le_add_right _ 1000
  have hH_le_T : H (tau (j + 1)) (j + 1) ≤ T := Nat.le_trans (H_mono _ hj1_le_div) hT_hardy
  have ht1_le_T : t + 1 ≤ T := hp.pos_step_of_ne_zero (ne_of_gt hτ_pos)
  let len := T - t
  obtain ⟨δ, hδ0, hδL, hδ_step⟩ := hasPlay_to_seq hp
  have hδ_pos : ∀ i < len, δ i ≠ 0 := by
    intro i hi
    have hlt1 : δ (i + 1) < δ i := (hδ_step i hi).1
    have hleL : δ len ≤ δ (i + 1) := by
      suffices hgen : ∀ a b, a ≤ b → b ≤ len → δ b ≤ δ a from
        hgen (i + 1) len (by omega) (Nat.le_refl len)
      intro a b hab
      induction hab with
      | refl => intro _; exact le_refl _
      | @step c _ ihc =>
        intro hcL
        exact le_trans (le_of_lt (hδ_step c (by omega)).1) (ihc (by omega))
    rw [hδL] at hleL
    exact ne_of_gt (lt_of_le_of_lt hleL hlt1)
  -- Initial rank bound `omegaSqMul (δ 0) + omegaMul (100 * t) ≤ o (splitTrailingZeros (W 0)).1`:
  have hj4_stair : (j + 4) * (j + 5) ≤ r := by
    have hj5_le_t : j + 5 ≤ t := by
      have : j + 1 ≤ (j + 1) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.le_mul_of_pos_right (j + 1) (Nat.succ_pos j)
      dsimp only [t]; omega
    have hmul_t : (j + 4) * (j + 5) ≤ t ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul (by omega) hj5_le_t
    unfold stairBudget at hr
    omega
  have hmark0 : omegaSqMul (δ 0) + omegaMul (100 * t) ≤ o (splitTrailingZeros (W 0)).1 := by
    rw [hδ0, hW0]
    have h1 : omegaSqMul (tau (j + 1)) + omegaMul (100 * t) < omegaSqMul (tau (j + 2)) :=
      omegaSqMul_add_omegaMul_lt (tau_strictMono_step (j + 1)) (100 * t)
    have h2 : omegaSqMul (tau (j + 2)) < tau (j + 4) := omegaSqMul_tau_lt
    have h3 : tau (j + 4) ≤ o (splitTrailingZeros (stair r)).1 :=
      tau_le_o_stripped_stair (k := j + 3) hj4_stair
    exact le_of_lt (lt_of_lt_of_le (lt_trans h1 h2) h3)
  -- Outer induction across all `len` groups:
  have houter : ∀ i ≤ len,
      cumGroupSteps t i ≤ D ∧
      InSF (W (cumGroupSteps t i)) ∧
      stairBudget (t + i) ≤ wormSize (W (cumGroupSteps t i)) ∧
      (i < len →
        omegaSqMul (δ i) + omegaMul (100 * (t + i)) ≤
          o (splitTrailingZeros (W (cumGroupSteps t i))).1) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Nat.zero_le D, ?_, ?_, fun _ => by simpa [cumGroupSteps] using hmark0⟩
      · rw [cumGroupSteps, hW0]; exact stair_inSF r
      · rw [cumGroupSteps, hW0, wormSize_stair hr1]; simpa using hr
    | succ i ihi =>
      intro hi1_le
      have hi_lt : i < len := by omega
      obtain ⟨hidx_le, hSF_i, hsz_i, hmark_i⟩ := ihi (by omega)
      obtain ⟨hD_next, hSF_next, hsz_next, hmark_end⟩ :=
        stairBattle_group_step hb (hδ_pos i hi_lt) (by omega : 7 ≤ t + i)
          (hδ_step i hi_lt).2 hidx_le hSF_i hsz_i (hmark_i hi_lt)
      have hidx_eq : cumGroupSteps t (i + 1) = cumGroupSteps t i + 100 * (t + i) := rfl
      have ht_eq : t + (i + 1) = (t + i) + 1 := by omega
      rw [← hidx_eq] at hD_next hSF_next hsz_next hmark_end
      rw [← ht_eq] at hsz_next
      refine ⟨hD_next, hSF_next, hsz_next, ?_⟩
      intro hi1_lt
      have hlt_δ : δ (i + 1) < δ i := (hδ_step i hi_lt).1
      have hlt_inter : omegaSqMul (δ (i + 1)) + omegaMul (100 * (t + (i + 1))) < omegaSqMul (δ i) :=
        omegaSqMul_add_omegaMul_lt hlt_δ (100 * (t + (i + 1)))
      exact le_of_lt (lt_of_lt_of_le hlt_inter hmark_end)
  obtain ⟨hcum_le_D, _, hsz_final, _⟩ := houter len (Nat.le_refl _)
  have hT_eq : t + len = T := by dsimp only [len]; omega
  rw [hT_eq] at hsz_final
  have hle_end : wormSize (W (cumGroupSteps t len)) ≤ (W D).length :=
    hb.toPaddedBattle.bounds_by_end.2 (cumGroupSteps t len) hcum_le_D
  have hT_lt_bud : T < stairBudget T := by
    unfold stairBudget
    have : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T (by omega)
    omega
  omega

/-! ### Polynomial-Argument Domination over `F α` (`stairBattle_dominates_F`) -/

def pickStairJAux (r : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if stairThreshold (j + 1) ≤ r then j + 1 else pickStairJAux r j

def pickStairJ (r : Nat) : Nat :=
  pickStairJAux r r

theorem stairThreshold_gt_self (r : Nat) : r < stairThreshold (r + 1) := by
  unfold stairThreshold stairBudget
  let t1 := 8 * (r + 2) ^ 2 + 1000
  have ht_gt : r < t1 := by
    have : r + 2 ≤ (r + 2) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_mul_of_pos_right (r + 2) (by omega)
    dsimp only [t1]; omega
  have h300 : r < 300 * t1 := Nat.lt_of_lt_of_le ht_gt (Nat.le_mul_of_pos_left t1 (by decide))
  exact Nat.lt_of_lt_of_le h300 (Nat.le_add_left _ _)

theorem pickStairJAux_spec (r : Nat) (hr : stairThreshold 0 ≤ r) :
    (n : Nat) →
    stairThreshold (pickStairJAux r n) ≤ r ∧
    (r < stairThreshold (n + 1) → r < stairThreshold (pickStairJAux r n + 1)) ∧
    ∀ j ≤ n, stairThreshold j ≤ r → j ≤ pickStairJAux r n
  | 0 => ⟨hr, fun h => h, fun j hj _ => by omega⟩
  | n + 1 => by
    obtain ⟨ih_lo, ih_hi, ih_ge⟩ := pickStairJAux_spec r hr n
    dsimp only [pickStairJAux]
    by_cases h : stairThreshold (n + 1) ≤ r
    · rw [if_pos h]
      exact ⟨h, fun hup => hup, fun j hj _ => hj⟩
    · rw [if_neg h]
      refine ⟨ih_lo, fun _ => ih_hi (by omega), ?_⟩
      intro j hj hjr
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact absurd hjr h
      · exact ih_ge j (by omega) hjr

theorem pickStairJ_spec {r : Nat} (hr : stairThreshold 0 ≤ r) :
    stairThreshold (pickStairJ r) ≤ r ∧
    r < stairThreshold (pickStairJ r + 1) ∧
    (∀ j : Nat, stairThreshold j ≤ r → j ≤ pickStairJ r) := by
  obtain ⟨h1, h2, h3⟩ := pickStairJAux_spec r hr r
  refine ⟨h1, h2 (stairThreshold_gt_self r), ?_⟩
  intro j hjr
  have hj_le_r : j ≤ r := by
    rcases Nat.lt_or_ge r j with hgt | hle
    · have hmono_j : stairThreshold (r + 1) ≤ stairThreshold j := by
        unfold stairThreshold stairBudget
        have hsq1 : (r + 2) ^ 2 ≤ (j + 1) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul (by omega) (by omega)
        have ht_le : 8 * (r + 2) ^ 2 + 1000 ≤ 8 * (j + 1) ^ 2 + 1000 := by omega
        have ht_sq : (8 * (r + 2) ^ 2 + 1000) ^ 2 ≤ (8 * (j + 1) ^ 2 + 1000) ^ 2 :=
          Nat.pow_le_pow_left ht_le 2
        have h25 := Nat.mul_le_mul_left 25 ht_sq
        have h300 := Nat.mul_le_mul_left 300 ht_le
        exact Nat.add_le_add h25 h300
      have := stairThreshold_gt_self r
      omega
    · exact hle
  exact h3 j hj_le_r hjr

private theorem stairThreshold_succ_add_ten_le_pow5 {j : Nat} (hj : 40000 ≤ j + 1) :
    stairThreshold (j + 1) + 10 ≤ (j + 1) ^ 5 := by
  let X := j + 1
  change 40000 ≤ X at hj
  have hX1_sq : (j + 2) ^ 2 ≤ 4 * X ^ 2 := by
    have h2 : j + 2 ≤ 2 * X := by dsimp only [X]; omega
    have hm := Nat.mul_le_mul h2 h2
    have hrew : (2 * X) * (2 * X) = 4 * X ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * X) 2, ← Nat.mul_assoc,
          show 2 * 2 = 4 from rfl, Nat.mul_assoc]
    rwa [hrew, show (j + 2) * (j + 2) = (j + 2) ^ 2 by simp [Nat.pow_succ, Nat.pow_zero]] at hm
  have hX_sq_ge : 1000 ≤ X ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_trans (by decide : 1000 ≤ 40000 * 40000) (Nat.mul_le_mul hj hj)
  let t1 := 8 * (j + 2) ^ 2 + 1000
  have ht1_le : t1 ≤ 33 * X ^ 2 := by
    have h8 := Nat.mul_le_mul_left 8 hX1_sq
    dsimp only [t1]
    omega
  have hX4_eq : X ^ 2 * X ^ 2 = X ^ 4 := by
    rw [← Nat.pow_add]
  have ht1_sq : t1 ^ 2 ≤ 1089 * X ^ 4 := by
    have hm := Nat.mul_le_mul ht1_le ht1_le
    have hrew : (33 * X ^ 2) * (33 * X ^ 2) = 1089 * X ^ 4 := by
      rw [← Nat.mul_assoc, Nat.mul_comm (33 * X ^ 2) 33, ← Nat.mul_assoc,
          show 33 * 33 = 1089 from rfl, Nat.mul_assoc, hX4_eq]
    rw [hrew] at hm
    simpa [Nat.pow_succ, Nat.pow_zero] using hm
  have hX2_le_X4 : X ^ 2 ≤ X ^ 4 := by
    rw [← hX4_eq]
    exact Nat.le_mul_of_pos_right (X ^ 2) (by omega)
  have h1_le_X4 : 1 ≤ X ^ 4 := by omega
  have hbud_le : stairThreshold (j + 1) + 10 ≤ 40000 * X ^ 4 := by
    change 25 * t1 ^ 2 + 300 * t1 + 10 ≤ 40000 * X ^ 4
    have h25 : 25 * t1 ^ 2 ≤ 27225 * X ^ 4 := by
      rw [show 27225 = 25 * 1089 from rfl, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 25 ht1_sq
    have h300 : 300 * t1 ≤ 9900 * X ^ 4 := by
      have h1 := Nat.mul_le_mul_left 300 ht1_le
      rw [← Nat.mul_assoc, show 300 * 33 = 9900 from rfl] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 9900 hX2_le_X4)
    have h10 : 10 ≤ 10 * X ^ 4 := Nat.le_mul_of_pos_right 10 h1_le_X4
    have hsum1 : 25 * t1 ^ 2 + 300 * t1 + 10 ≤ (27225 + 9900 + 10) * X ^ 4 := by
      rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add h25 h300) h10
    exact Nat.le_trans hsum1 (Nat.mul_le_mul_right (X ^ 4) (by decide))
  have hX5_eq : X ^ 5 = X * X ^ 4 := by
    rw [show 5 = 4 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  rw [hX5_eq]
  exact Nat.le_trans hbud_le (Nat.mul_le_mul_right (X ^ 4) hj)

/-- **Master Staircase `F_α` Domination (`stairBattle_dominates_F`)**:
    For every `α : E0` and polynomial `(C, d)`, there exists `R0` such that for all `r ≥ R0`
    and all staircase battles `IsStairBattle W D` starting at `stair r`,
    `F α (C * (r + 10) ^ d + C) < (W D).length`. -/
theorem stairBattle_dominates_F (α : E0) (C d : Nat) :
    ∃ R0 : Nat, ∀ r : Nat, R0 ≤ r → ∀ D : Nat, ∀ W : Nat → Worm,
      W 0 = stair r → IsStairBattle W D →
      F α (C * (r + 10) ^ d + C) < (W D).length := by
  obtain ⟨s0, hs0⟩ := exists_lt_tau (omegaPow α)
  let m := Nat.max s0 4
  have hm4 : 4 ≤ m := Nat.le_max_right s0 4
  have hωα_lt_m : omegaPow α < tau m :=
    lt_of_lt_of_le hs0 (tau_mono (Nat.le_max_left s0 4))
  let C_big := C + norm (omegaPow α) + 2
  let deg := 5 * d + 2
  let J0 := Nat.max m (Nat.max 40000 (Nat.max C_big deg))
  let R0 := Nat.max (stairThreshold 0) (stairThreshold J0)
  refine ⟨R0, ?_⟩
  intro r hr D W hW0 hb
  have hr0 : stairThreshold 0 ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
  have hrJ0 : stairThreshold J0 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
  obtain ⟨hj_lo, hj_hi, hj_ge⟩ := pickStairJ_spec hr0
  let j := pickStairJ r
  change stairThreshold j ≤ r at hj_lo
  change r < stairThreshold (j + 1) at hj_hi
  have hJ0_le_j : J0 ≤ j := hj_ge J0 hrJ0
  have hm_le_j : m ≤ j := Nat.le_trans (Nat.le_max_left m _) hJ0_le_j
  have h40000 : 40000 ≤ j + 1 := by
    have : 40000 ≤ J0 := Nat.le_trans (Nat.le_max_left 40000 _) (Nat.le_max_right m _)
    omega
  have hC_le : C_big ≤ j + 1 := by
    have : C_big ≤ J0 := Nat.le_trans (Nat.le_max_left C_big deg)
      (Nat.le_trans (Nat.le_max_right 40000 _) (Nat.le_max_right m _))
    omega
  have hdeg_le : deg ≤ j + 2 := by
    have : deg ≤ J0 := Nat.le_trans (Nat.le_max_right C_big deg)
      (Nat.le_trans (Nat.le_max_right 40000 _) (Nat.le_max_right m _))
    omega
  have hr10_le_pow5 : r + 10 ≤ (j + 1) ^ 5 :=
    Nat.le_trans (by omega : r + 10 ≤ stairThreshold (j + 1) + 10)
      (stairThreshold_succ_add_ten_le_pow5 h40000)
  let M_arg := C * (r + 10) ^ d + C + norm (omegaPow α) + 1
  have hM_le_pow : M_arg ≤ (j + 1) ^ deg := by
    have hpow_n : ∀ n : Nat, (r + 10) ^ n ≤ ((j + 1) ^ 5) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihn hr10_le_pow5
    have hrd : (r + 10) ^ d ≤ (j + 1) ^ (5 * d) := by
      simpa [Nat.pow_mul] using hpow_n d
    have h1 : C * (r + 10) ^ d ≤ (j + 1) * (j + 1) ^ (5 * d) := by
      have hc1 : C ≤ j + 1 := by dsimp only [C_big] at hC_le; omega
      exact Nat.mul_le_mul hc1 hrd
    have h2 : C + norm (omegaPow α) + 1 ≤ (j + 1) * (j + 1) ^ (5 * d) := by
      have hc2 : C + norm (omegaPow α) + 1 ≤ j + 1 := by dsimp only [C_big] at hC_le; omega
      have hpos : 1 ≤ (j + 1) ^ (5 * d) := Nat.one_le_pow (5 * d) (j + 1) (by omega)
      exact Nat.le_trans hc2 (Nat.le_mul_of_pos_right (j + 1) hpos)
    have hsum : M_arg ≤ 2 * ((j + 1) * (j + 1) ^ (5 * d)) := by
      dsimp only [M_arg]; omega
    have hrew : (j + 1) ^ (5 * d + 2) = (j + 1) * ((j + 1) * (j + 1) ^ (5 * d)) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ (j + 1)]
      congr 1; exact Nat.mul_comm _ _
    dsimp only [deg]
    rw [hrew]
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega : 2 ≤ j + 1))
  have hpow_le_2pow : (j + 1) ^ deg ≤ (j + 1) ^ (2 ^ deg) :=
    Nat.pow_le_pow_right (by omega : 0 < j + 1) (le_two_pow_self deg)
  have hF3_ge : (j + 1) ^ (2 ^ deg) ≤ F (ofNat 3) (j + 1) :=
    F_three_ge_pow (by omega : 2 ≤ j + 1) hdeg_le
  have hHm_ge : F (ofNat 3) (j + 1) ≤ H (tau m) (j + 1) :=
    F_three_le_H_tau hm4 (by omega : 3 ≤ j + 1)
  have hM_le_Hm : M_arg ≤ H (tau m) (j + 1) :=
    Nat.le_trans hM_le_pow (Nat.le_trans hpow_le_2pow (Nat.le_trans hF3_ge hHm_ge))
  have hF_le_Htau : F α (C * (r + 10) ^ d + C) ≤ H (tau (j + 1)) (j + 1) := by
    have hstep1 : F α (C * (r + 10) ^ d + C) ≤ F α M_arg :=
      F_mono α (by dsimp only [M_arg]; omega)
    have hstep2 : F α M_arg ≤ F α (H (tau m) (j + 1)) :=
      F_mono α hM_le_Hm
    rw [← H_omegaPow_eq_F α (H (tau m) (j + 1))] at hstep2
    have hnorm_le : norm (omegaPow α) ≤ H (tau m) (j + 1) := by
      have : norm (omegaPow α) ≤ M_arg := by dsimp only [M_arg]; omega
      omega
    have hstep3 : H (omegaPow α) (H (tau m) (j + 1)) ≤ H (tau m) (H (tau m) (j + 1)) :=
      H_le_of_lt_of_norm_le hωα_lt_m hnorm_le
    have hstep4 : H (tau m) (H (tau m) (j + 1)) ≤ H (tau (j + 1)) (j + 1) :=
      H_tau_double_le (by omega) hm_le_j (by omega)
    exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (Nat.le_trans hstep3 hstep4))
  have hbattle := stairBattle_ge_hardy_tau hj_lo hW0 hb
  omega

/-! ## 3. Marked Staircase Simulation (`SimulatesMarkedStairWorm`) and PA Independence -/

/-- Relational simulation certificate connecting a transition-marked Turing machine
    `(M, qMark, symMark)` to the exact slope-one staircase worm process of `Stair26`. -/
structure SimulatesMarkedStairWorm (M : Spec.Machine) (qMark : Nat) (symMark : Bool) where
  /-- Strictly increasing dispatch timestamps `tDisp 0 < tDisp 1 < ...` along `Spec.run M`. -/
  tDisp : Nat → Nat
  /-- Settled worm `U j` represented on the tape at dispatch `j`. -/
  U : Nat → Worm
  /-- Initial settled worm `U 0 = stair r0` (`1 ≤ r0`; note `stair 1 = [0]`). -/
  hInit : ∃ r0 : Nat, 1 ≤ r0 ∧ U 0 = stair r0
  /-- Polynomial dispatch step-count parameters `(C_step, d_step)`. -/
  C_step : Nat
  d_step : Nat
  /-- Strict timestamp progress and polynomial step bound per dispatch. -/
  hStepTime : ∀ j : Nat,
    tDisp j < tDisp (j + 1) ∧
    tDisp (j + 1) - tDisp j ≤ C_step * (wormSize (U j) + 2) ^ d_step
  /-- Positive dispatch (`isAllZero (U j) = false`): zero marked beeps in `[tDisp j, tDisp (j + 1))`
      and exact candidate transition `U (j + 1) = cand Y (z + 1)`. -/
  hPos : ∀ j : Nat, isAllZero (U j) = false →
    (∀ t : Nat, tDisp j ≤ t → t < tDisp (j + 1) → ¬ MarkedBeepAt M qMark symMark t) ∧
    let (Y, z) := splitTrailingZeros (U j)
    U (j + 1) = cand Y (z + 1)
  /-- Restart dispatch (`isAllZero (U j) = true`): at least one marked beep in
      `[tDisp j, tDisp (j + 1))`, `(U j).length ≤ tDisp j`, and
      `U (j + 1) = stair ((U j).length + 2)`. -/
  hRestart : ∀ j : Nat, isAllZero (U j) = true →
    (∃ t : Nat, tDisp j ≤ t ∧ t < tDisp (j + 1) ∧ MarkedBeepAt M qMark symMark t) ∧
    (U j).length ≤ tDisp j ∧
    U (j + 1) = stair ((U j).length + 2)

namespace SimulatesMarkedStairWorm

section
variable {M : Spec.Machine} {qMark : Nat} {symMark : Bool}

/-- Convenience constructor when `U 0 = [0]` (`[0] = stair 1`). -/
def ofInitZero
    (tDisp : Nat → Nat) (U : Nat → Worm) (hInit0 : U 0 = [0])
    (C_step d_step : Nat)
    (hStepTime : ∀ j : Nat,
      tDisp j < tDisp (j + 1) ∧
      tDisp (j + 1) - tDisp j ≤ C_step * (wormSize (U j) + 2) ^ d_step)
    (hPos : ∀ j : Nat, isAllZero (U j) = false →
      (∀ t : Nat, tDisp j ≤ t → t < tDisp (j + 1) → ¬ MarkedBeepAt M qMark symMark t) ∧
      let (Y, z) := splitTrailingZeros (U j)
      U (j + 1) = cand Y (z + 1))
    (hRestart : ∀ j : Nat, isAllZero (U j) = true →
      (∃ t : Nat, tDisp j ≤ t ∧ t < tDisp (j + 1) ∧ MarkedBeepAt M qMark symMark t) ∧
      (U j).length ≤ tDisp j ∧
      U (j + 1) = stair ((U j).length + 2)) :
    SimulatesMarkedStairWorm M qMark symMark where
  tDisp := tDisp
  U := U
  hInit := ⟨1, Nat.le_refl 1, hInit0.trans stair_one.symm⟩
  C_step := C_step
  d_step := d_step
  hStepTime := hStepTime
  hPos := hPos
  hRestart := hRestart

/-- Every settled dispatch worm `U j` is automatically nonempty (`U j ≠ []`). -/
theorem U_ne_nil (sim : SimulatesMarkedStairWorm M qMark symMark) : (j : Nat) → sim.U j ≠ []
  | 0 => by
    obtain ⟨r0, _, h0⟩ := sim.hInit
    rw [h0]
    exact stair_ne_nil r0
  | j + 1 => by
    by_cases hall : isAllZero (sim.U j) = true
    · rw [(sim.hRestart j hall).2.2]
      exact stair_ne_nil _
    · simp only [Bool.not_eq_true] at hall
      have hst := (sim.hPos j hall).2
      rcases hsp : splitTrailingZeros (sim.U j) with ⟨Y, z⟩
      simp only [hsp] at hst
      rw [hst]
      have hlen := (cand_prefix_and_length Y (z + 1)).2
      cases h : cand Y (z + 1) with
      | nil => simp [h] at hlen
      | cons _ _ => exact cons_ne_nil_worm _ _

theorem U_length_pos (sim : SimulatesMarkedStairWorm M qMark symMark) (j : Nat) :
    1 ≤ (sim.U j).length := by
  cases h : sim.U j with
  | nil => exact absurd h (sim.U_ne_nil j)
  | cons _ _ => simp

/-- Every settled dispatch worm `U j` automatically belongs to `SF` (hence is smooth). -/
theorem U_inSF (sim : SimulatesMarkedStairWorm M qMark symMark) : (j : Nat) → InSF (sim.U j)
  | 0 => by
    obtain ⟨r0, _, h0⟩ := sim.hInit
    rw [h0]
    exact stair_inSF r0
  | j + 1 => by
    by_cases hall : isAllZero (sim.U j) = true
    · rw [(sim.hRestart j hall).2.2]
      exact stair_inSF _
    · simp only [Bool.not_eq_true] at hall
      have hspec := splitTrailingZeros_spec (sim.U j)
      have hst := (sim.hPos j hall).2
      have hY_sf : InSF (splitTrailingZeros (sim.U j)).1 := InSF_stripped (sim.U_inSF j)
      rcases hsp : splitTrailingZeros (sim.U j) with ⟨Y, z⟩
      simp only [hsp] at hspec hst hY_sf
      have hstrip : isStripped Y = true := by
        rcases hspec.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
        · rw [hall] at ha; cases ha
        · exact hs
      rw [hst]
      exact cand_inSF_stripped hY_sf hstrip (z + 1)

def nextRestartDist (sim : SimulatesMarkedStairWorm M qMark symMark) (s : Nat) : Nat :=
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
      have hpad : sim.U (s + 1) = cand Y (z + 1) ++ List.replicate 0 0 := by simp [hst]
      rw [hpad]
      exact ord_stripped_cand_lt hstrip (z + 1) 0
    1 + nextRestartDist sim (s + 1)
termination_by ord (splitTrailingZeros (sim.U s)).1

theorem nextRestartDist_spec (sim : SimulatesMarkedStairWorm M qMark symMark) (s : Nat) :
    let D := sim.nextRestartDist s
    IsStairBattle (fun i => sim.U (s + i)) D ∧
    ∀ i < D, isAllZero (sim.U (s + i)) = false := by
  by_cases hall : isAllZero (sim.U s) = true
  · have hD : sim.nextRestartDist s = 0 := by rw [nextRestartDist]; simp [hall]
    dsimp only
    rw [hD]
    exact ⟨⟨(fun _ hi => nomatch hi), by simpa using hall, by simpa using sim.U_length_pos s⟩,
           (fun _ hi => nomatch hi)⟩
  · simp only [Bool.not_eq_true] at hall
    have hspec0 := splitTrailingZeros_spec (sim.U s)
    have hst0 := (sim.hPos s hall).2
    rcases hsp0 : splitTrailingZeros (sim.U s) with ⟨Y0, z0⟩
    simp only [hsp0] at hspec0 hst0
    have hstrip0 : isStripped Y0 = true := by
      rcases hspec0.2 with ⟨_, ha, _⟩ | ⟨hs, _⟩
      · rw [hall] at ha; cases ha
      · exact hs
    have hlt : ord (splitTrailingZeros (sim.U (s + 1))).1 < ord (splitTrailingZeros (sim.U s)).1 := by
      have hpad : sim.U (s + 1) = cand Y0 (z0 + 1) ++ List.replicate 0 0 := by simp [hst0]
      simp only [hsp0, hpad]
      exact ord_stripped_cand_lt hstrip0 (z0 + 1) 0
    have hD : sim.nextRestartDist s = 1 + sim.nextRestartDist (s + 1) := by
      rw [nextRestartDist]; simp [hall]
    obtain ⟨⟨ih_step, ih_end, ih_len⟩, ih_false⟩ := nextRestartDist_spec sim (s + 1)
    dsimp only at ih_step ih_end ih_len ⊢
    rw [hD]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, hsp0]
        exact ⟨hstrip0, hst0⟩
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
    · have hsend : s + (1 + sim.nextRestartDist (s + 1)) = (s + 1) + sim.nextRestartDist (s + 1) := by omega
      dsimp only
      rw [hsend]; exact ih_len
    · intro i hi
      cases i with
      | zero => simpa using hall
      | succ j =>
        have hsj : s + (j + 1) = (s + 1) + j := by omega
        rw [hsj]
        exact ih_false j (by omega)
termination_by ord (splitTrailingZeros (sim.U s)).1

def battleStartIdx (sim : SimulatesMarkedStairWorm M qMark symMark) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    let start_b := battleStartIdx sim b
    start_b + sim.nextRestartDist start_b + 1

def restartIdx (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) : Nat :=
  sim.battleStartIdx b + sim.nextRestartDist (sim.battleStartIdx b)

def battleZeroLen (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) : Nat :=
  (sim.U (sim.restartIdx b)).length

theorem battleStartIdx_succ (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) :
    sim.battleStartIdx (b + 1) = sim.restartIdx b + 1 := rfl

theorem restartIdx_isAllZero (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) :
    isAllZero (sim.U (sim.restartIdx b)) = true :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1.2.1

theorem battle_isStairBattle (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) :
    IsStairBattle (fun i => sim.U (sim.battleStartIdx b + i))
      (sim.nextRestartDist (sim.battleStartIdx b)) :=
  (sim.nextRestartDist_spec (sim.battleStartIdx b)).1

theorem battle_pos_between (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) {j : Nat}
    (hlo : sim.battleStartIdx b ≤ j) (hhi : j < sim.restartIdx b) :
    isAllZero (sim.U j) = false := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
  unfold restartIdx at hhi
  exact (sim.nextRestartDist_spec (sim.battleStartIdx b)).2 i (by omega)

theorem tDisp_strictMono (sim : SimulatesMarkedStairWorm M qMark symMark) {a b : Nat} (h : a < b) :
    sim.tDisp a < sim.tDisp b := by
  induction h with
  | refl => exact (sim.hStepTime a).1
  | @step m _ ih => exact Nat.lt_trans ih (sim.hStepTime m).1

theorem tDisp_mono (sim : SimulatesMarkedStairWorm M qMark symMark) {a b : Nat} (h : a ≤ b) :
    sim.tDisp a ≤ sim.tDisp b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (sim.tDisp_strictMono hlt)

theorem idx_le_tDisp (sim : SimulatesMarkedStairWorm M qMark symMark) : (j : Nat) → j ≤ sim.tDisp j
  | 0 => Nat.zero_le _
  | j + 1 => Nat.lt_of_le_of_lt (idx_le_tDisp sim j) (sim.hStepTime j).1

theorem restartIdx_strictMono_step (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) :
    sim.restartIdx b < sim.restartIdx (b + 1) := by
  conv => rhs; unfold restartIdx; rw [sim.battleStartIdx_succ b]
  omega

theorem idx_le_restartIdx (sim : SimulatesMarkedStairWorm M qMark symMark) :
    (b : Nat) → b ≤ sim.restartIdx b
  | 0 => Nat.zero_le _
  | b + 1 => Nat.lt_of_le_of_lt (idx_le_restartIdx sim b) (sim.restartIdx_strictMono_step b)

theorem beepsInfinitelyOften (sim : SimulatesMarkedStairWorm M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark := by
  intro N
  let j := sim.restartIdx N
  have hall : isAllZero (sim.U j) = true := sim.restartIdx_isAllZero N
  obtain ⟨t, ht_lo, _, hbeep⟩ := (sim.hRestart j hall).1
  have hN_le_j : N ≤ j := sim.idx_le_restartIdx N
  have hj_le_tDisp : j ≤ sim.tDisp j := sim.idx_le_tDisp j
  exact ⟨t, Nat.le_trans hN_le_j (Nat.le_trans hj_le_tDisp ht_lo), hbeep⟩

theorem markedBeepCount_ge_restarts (sim : SimulatesMarkedStairWorm M qMark symMark) : (b : Nat) →
    b + 1 ≤ markedBeepCount M qMark symMark (sim.tDisp (sim.restartIdx b + 1))
  | 0 => by
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx 0) (sim.restartIdx_isAllZero 0)).1
    have hinc := MarkedPATrace.markedBeepCount_inc_of_beepAt M qMark symMark ht_lo ht_hi hbeep
    omega
  | b + 1 => by
    have ih := markedBeepCount_ge_restarts sim b
    have hle_idx : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
      unfold restartIdx
      rw [sim.battleStartIdx_succ b]
      exact Nat.le_add_right _ _
    have hle_t := sim.tDisp_mono hle_idx
    have hmon := MarkedPATrace.markedBeepCount_mono M qMark symMark hle_t
    obtain ⟨t, ht_lo, ht_hi, hbeep⟩ :=
      (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).1
    have hinc := MarkedPATrace.markedBeepCount_inc_of_beepAt M qMark symMark ht_lo ht_hi hbeep
    omega

theorem beepsInfinitelyManyTimes (sim : SimulatesMarkedStairWorm M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  intro n
  exact ⟨sim.tDisp (sim.restartIdx n + 1), sim.markedBeepCount_ge_restarts n⟩

theorem quiet_across_dispatches (sim : SimulatesMarkedStairWorm M qMark symMark)
    {a b : Nat} (hab : a ≤ b)
    (hpos_range : ∀ j : Nat, a ≤ j → j < b → isAllZero (sim.U j) = false) :
    ∀ t : Nat, sim.tDisp a ≤ t → t < sim.tDisp b → ¬ MarkedBeepAt M qMark symMark t := by
  induction hab with
  | refl => intro _ hlo hhi; omega
  | @step m ham ih =>
    intro t hlo hhi
    rcases Nat.lt_or_ge t (sim.tDisp m) with hlt_m | hge_m
    · exact ih (fun j h1 h2 => hpos_range j h1 (Nat.lt_succ_of_lt h2)) t hlo hlt_m
    · have hall_m : isAllZero (sim.U m) = false := hpos_range m ham (Nat.lt_succ_self m)
      exact (sim.hPos m hall_m).1 t hge_m hhi

theorem quiet_during_battle (sim : SimulatesMarkedStairWorm M qMark symMark) (b : Nat) :
    ∀ t : Nat, sim.tDisp (sim.battleStartIdx b) ≤ t → t < sim.tDisp (sim.restartIdx b) →
      ¬ MarkedBeepAt M qMark symMark t := by
  apply sim.quiet_across_dispatches (by unfold restartIdx; exact Nat.le_add_right _ _)
  intro j hlo hhi
  exact sim.battle_pos_between b hlo hhi

theorem battle_cumulative_bounds (sim : SimulatesMarkedStairWorm M qMark symMark) : (b : Nat) →
    2 * b + 1 ≤ sim.battleZeroLen b ∧
    (∀ s ≤ sim.restartIdx b, wormSize (sim.U s) ≤ sim.battleZeroLen b) ∧
    sim.restartIdx b + 1 ≤ (b + 1) * (sim.battleZeroLen b + 1)
  | 0 => by
    obtain ⟨r0, hr0, hU0⟩ := sim.hInit
    have hb0 := (sim.battle_isStairBattle 0).toPaddedBattle
    have hbounds := hb0.bounds_by_end
    dsimp only [battleStartIdx] at hbounds
    simp only [Nat.zero_add] at hbounds
    have hζ0_eq : (sim.U (sim.nextRestartDist 0)).length = sim.battleZeroLen 0 := by
      unfold battleZeroLen restartIdx
      dsimp only [battleStartIdx]
      simp only [Nat.zero_add]
    rw [hζ0_eq] at hbounds
    have hsz0 : wormSize (sim.U 0) = r0 := by rw [hU0]; exact wormSize_stair hr0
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
    have hU_start := (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
    let r' := sim.battleZeroLen b + 2
    change sim.U (sim.restartIdx b + 1) = stair r' at hU_start
    have hb1 := (sim.battle_isStairBattle (b + 1)).toPaddedBattle
    have hbounds1 := hb1.bounds_by_end
    have hζb1_eq :
        (sim.U (sim.battleStartIdx (b + 1) + sim.nextRestartDist (sim.battleStartIdx (b + 1)))).length =
        sim.battleZeroLen (b + 1) := rfl
    rw [hζb1_eq] at hbounds1
    have hsz_start1 : wormSize (sim.U (sim.battleStartIdx (b + 1))) = r' := by
      rw [sim.battleStartIdx_succ b, hU_start]
      exact wormSize_stair (by dsimp only [r']; omega)
    have h1_fst := hbounds1.1
    simp only [Nat.add_zero, hsz_start1] at h1_fst
    have hζ_grow : sim.battleZeroLen b + 2 ≤ sim.battleZeroLen (b + 1) := by
      dsimp only [r'] at h1_fst; omega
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
        dsimp only [r'] at h1_fst; omega
      have hprev_le : (b + 1) * (sim.battleZeroLen b + 1) ≤ (b + 1) * (sim.battleZeroLen (b + 1) + 1) :=
        Nat.mul_le_mul_left (b + 1) (by omega)
      rw [hcnt1, Nat.succ_mul]
      omega

theorem tDisp_bound_by_max_size (sim : SimulatesMarkedStairWorm M qMark symMark) {M_sz : Nat} :
    (n : Nat) → (∀ s < n, wormSize (sim.U s) ≤ M_sz) →
    sim.tDisp n ≤ sim.tDisp 0 + n * (sim.C_step * (M_sz + 2) ^ sim.d_step)
  | 0, _ => by simp
  | n + 1, hsz => by
    have ih := tDisp_bound_by_max_size sim n (fun s hs => hsz s (Nat.lt_succ_of_lt hs))
    have hstep := (sim.hStepTime n).2
    have hpow : (wormSize (sim.U n) + 2) ^ sim.d_step ≤ (M_sz + 2) ^ sim.d_step := by
      have hle_n : wormSize (sim.U n) + 2 ≤ M_sz + 2 :=
        Nat.add_le_add_right (hsz n (Nat.lt_succ_self n)) 2
      clear ih hstep hsz
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle_n
    have hmul : sim.C_step * (wormSize (sim.U n) + 2) ^ sim.d_step ≤
                sim.C_step * (M_sz + 2) ^ sim.d_step :=
      Nat.mul_le_mul_left sim.C_step hpow
    rw [Nat.succ_mul]
    omega

theorem exists_super_F_quiet_battle (sim : SimulatesMarkedStairWorm M qMark symMark) (α : E0) :
    ∃ b : Nat,
      let N := sim.tDisp (sim.restartIdx b + 1)
      let T := sim.tDisp (sim.restartIdx (b + 1))
      N ≤ T ∧ F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ MarkedBeepAt M qMark symMark t := by
  let C_tot := sim.tDisp 0 + sim.C_step + 1
  let d_tot := sim.d_step + 2
  obtain ⟨R0, hR0⟩ := stairBattle_dominates_F α C_tot d_tot
  let b := R0
  refine ⟨b, ?_⟩
  dsimp only
  obtain ⟨hb_ge, hb_sz, hb_cnt⟩ := sim.battle_cumulative_bounds b
  have hU_start := (sim.hRestart (sim.restartIdx b) (sim.restartIdx_isAllZero b)).2.2
  let r' := sim.battleZeroLen b + 2
  change sim.U (sim.restartIdx b + 1) = stair r' at hU_start
  have hR0_le_r' : R0 ≤ r' := by dsimp only [b, r'] at hb_ge ⊢; omega
  have hidx_le : sim.restartIdx b + 1 ≤ sim.restartIdx (b + 1) := by
    unfold restartIdx; rw [sim.battleStartIdx_succ b]; exact Nat.le_add_right _ _
  have hN_le_T := sim.tDisp_mono hidx_le
  have hN_ub : sim.tDisp (sim.restartIdx b + 1) ≤ C_tot * (r' + 10) ^ d_tot + C_tot := by
    have ht1 := sim.tDisp_bound_by_max_size (M_sz := r') (sim.restartIdx b + 1)
      (fun s hs => Nat.le_trans (hb_sz s (by omega)) (by dsimp only [r']; omega))
    have hcnt_r : sim.restartIdx b + 1 ≤ (r' + 10) * (r' + 10) := by
      have h1 : b + 1 ≤ r' + 10 := by dsimp only [r']; omega
      have h2 : sim.battleZeroLen b + 1 ≤ r' + 10 := by dsimp only [r']; omega
      exact Nat.le_trans hb_cnt (Nat.mul_le_mul h1 h2)
    have hpow_r : (r' + 2) ^ sim.d_step ≤ (r' + 10) ^ sim.d_step := by
      have hle10 : r' + 2 ≤ r' + 10 := by omega
      clear ht1 hcnt_r hR0
      induction sim.d_step with
      | zero => simp
      | succ d' ihd => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihd hle10
    have hterm_le : (sim.restartIdx b + 1) * (sim.C_step * (r' + 2) ^ sim.d_step) ≤
                    sim.C_step * (r' + 10) ^ d_tot := by
      have hmul1 : (sim.restartIdx b + 1) * (sim.C_step * (r' + 2) ^ sim.d_step) ≤
                   ((r' + 10) * (r' + 10)) * (sim.C_step * (r' + 10) ^ sim.d_step) :=
        Nat.mul_le_mul hcnt_r (Nat.mul_le_mul_left sim.C_step hpow_r)
      have hrew : ((r' + 10) * (r' + 10)) * (sim.C_step * (r' + 10) ^ sim.d_step) =
                  sim.C_step * (r' + 10) ^ d_tot := by
        dsimp only [d_tot]
        rw [Nat.pow_succ, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_comm ((r' + 10) * (r' + 10)) sim.C_step]
        rw [Nat.mul_assoc, Nat.mul_assoc]
        congr 1
        rw [Nat.mul_comm (r' + 10) ((r' + 10) ^ sim.d_step), ← Nat.mul_assoc,
            Nat.mul_comm (r' + 10) ((r' + 10) ^ sim.d_step)]
      rwa [hrew] at hmul1
    have hC_mul : sim.C_step * (r' + 10) ^ d_tot ≤ C_tot * (r' + 10) ^ d_tot :=
      Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    have h0_le : sim.tDisp 0 ≤ C_tot := by dsimp only [C_tot]; omega
    omega
  have hb_next := sim.battle_isStairBattle (b + 1)
  have hW0_next : (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) 0 = stair r' := by
    simp only [Nat.add_zero, sim.battleStartIdx_succ b, hU_start]
  have hdom : F α (C_tot * (r' + 10) ^ d_tot + C_tot) < sim.battleZeroLen (b + 1) :=
    hR0 r' hR0_le_r' (sim.nextRestartDist (sim.battleStartIdx (b + 1)))
      (fun i => sim.U (sim.battleStartIdx (b + 1) + i)) hW0_next hb_next
  have hT_lb : sim.battleZeroLen (b + 1) ≤ sim.tDisp (sim.restartIdx (b + 1)) :=
    (sim.hRestart (sim.restartIdx (b + 1)) (sim.restartIdx_isAllZero (b + 1))).2.1
  have hF_lt_T : F α (sim.tDisp (sim.restartIdx b + 1)) < sim.tDisp (sim.restartIdx (b + 1)) :=
    Nat.lt_of_le_of_lt (F_mono α hN_ub) (Nat.lt_of_lt_of_le hdom hT_lb)
  refine ⟨hN_le_T, hF_lt_T, ?_⟩
  intro t hlo hhi
  exact sim.quiet_during_battle (b + 1) t (by rwa [sim.battleStartIdx_succ b]) hhi

theorem quiet_window (sim : SimulatesMarkedStairWorm M qMark symMark) (α : E0) :
    ∃ N T : Nat, F α N < T ∧ ∀ t : Nat, N ≤ t → t < T → ¬ MarkedBeepAt M qMark symMark t := by
  obtain ⟨b, _, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  exact ⟨sim.tDisp (sim.restartIdx b + 1), sim.tDisp (sim.restartIdx (b + 1)), hF_lt, hquiet⟩

theorem count_growth (sim : SimulatesMarkedStairWorm M qMark symMark) (α : E0) :
    ∃ n t : Nat, (∀ u : Nat, n < markedBeepCount M qMark symMark u → t ≤ u) ∧ F α n < t := by
  obtain ⟨b, hN_le_T, hF_lt, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := markedBeepCount M qMark symMark N
  have hn_le_N : n ≤ N := MarkedPATrace.markedBeepCount_le_time M qMark symMark N
  have hcnt_T : markedBeepCount M qMark symMark T = n :=
    MarkedPATrace.markedBeepCount_eq_of_quiet M qMark symMark hN_le_T hquiet
  refine ⟨n, T, ?_, Nat.lt_of_le_of_lt (F_mono α hn_le_N) hF_lt⟩
  intro u hgt
  rcases Nat.lt_or_ge u T with hlt_T | hge_T
  · have hmon := MarkedPATrace.markedBeepCount_mono M qMark symMark (Nat.le_of_lt hlt_T)
    rw [hcnt_T] at hmon
    omega
  · exact hge_T

end

end SimulatesMarkedStairWorm

/-! ## 4. Master PA Unprovability & Independence Theorems for `SimulatesMarkedStairWorm` -/

theorem marked_stair_worm_beeps_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    MarkedBeepsInfinitelyOften M qMark symMark :=
  sim.beepsInfinitelyOften

theorem marked_stair_worm_beeps_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    MarkedBeepsInfinitelyManyTimes M qMark symMark :=
  sim.beepsInfinitelyManyTimes

theorem marked_stair_worm_infinitely_often_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M qMark symMark) :=
  (markedBeepsInfinitelyOftenForm_exact M qMark symMark).mpr sim.beepsInfinitelyOften

theorem marked_stair_worm_notEventuallySilent_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedNotEventuallySilentForm M qMark symMark) :=
  (markedNotEventuallySilentForm_exact M qMark symMark).mpr sim.beepsInfinitelyOften

theorem marked_stair_worm_infinitely_many_times_sentence_true
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    Spec.PA.SentenceTrue (markedBeepsInfinitelyManyTimesForm M qMark symMark) :=
  (markedBeepsInfinitelyManyTimesForm_exact M qMark symMark).mpr sim.beepsInfinitelyManyTimes

theorem marked_stair_worm_pa_not_derives_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) := by
  refine pa_unprovable_marked_infinitely_often M qMark symMark (fun α => ?_)
  obtain ⟨b, _, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  have hN1 : 1 ≤ N :=
    Nat.le_trans (by omega : 1 ≤ sim.restartIdx b + 1) (sim.idx_le_tDisp (sim.restartIdx b + 1))
  refine ⟨N, hN1, fun t hNt htF => ?_⟩
  exact hquiet t hNt (Nat.lt_of_le_of_lt htF hF_lt_T)

theorem marked_stair_worm_pa_not_derives_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark) :=
  fun hDer => marked_stair_worm_pa_not_derives_infinitely_often sim
    (pa_derives_marked_infinitely_often_of_notEventuallySilent hDer)

theorem marked_stair_worm_pa_not_derives_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) := by
  refine pa_unprovable_marked_infinitely_many_times M qMark symMark (fun α => ?_)
  obtain ⟨b, hN_le_T, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := markedBeepCount M qMark symMark N
  have hn1 : 1 ≤ n :=
    Nat.le_trans (by omega : 1 ≤ b + 1) (sim.markedBeepCount_ge_restarts b)
  have hn_le_N : n ≤ N := MarkedPATrace.markedBeepCount_le_time M qMark symMark N
  have hF_le_T : Ordinal.E0.F α n ≤ T :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (e0_F_mono_right hn_le_N) hF_lt_T)
  have hcnt_T : markedBeepCount M qMark symMark T = n :=
    MarkedPATrace.markedBeepCount_eq_of_quiet M qMark symMark hN_le_T hquiet
  have hcnt_F : markedBeepCount M qMark symMark (Ordinal.E0.F α n) ≤ n :=
    Nat.le_trans (MarkedPATrace.markedBeepCount_mono M qMark symMark hF_le_T) (Nat.le_of_eq hcnt_T)
  exact ⟨n, hn1, hcnt_F⟩

theorem marked_stair_worm_pa_not_derives_neg_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M qMark symMark)) :=
  pa_not_derives_neg_marked_infinitely_often M qMark symMark sim.beepsInfinitelyOften

theorem marked_stair_worm_pa_not_derives_neg_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M qMark symMark)) :=
  pa_not_derives_neg_markedNotEventuallySilent M qMark symMark sim.beepsInfinitelyOften

theorem marked_stair_worm_pa_not_derives_neg_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M qMark symMark)) :=
  pa_not_derives_neg_marked_infinitely_many_times M qMark symMark sim.beepsInfinitelyManyTimes

/-- Full first-order PA independence of `markedBeepsInfinitelyOftenForm M qMark symMark`. -/
theorem marked_stair_worm_pa_independent_infinitely_often
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M qMark symMark)) :=
  ⟨marked_stair_worm_pa_not_derives_infinitely_often sim,
   marked_stair_worm_pa_not_derives_neg_infinitely_often sim⟩

/-- Full first-order PA independence of `markedNotEventuallySilentForm M qMark symMark`. -/
theorem marked_stair_worm_pa_independent_notEventuallySilent
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M qMark symMark)) :=
  ⟨marked_stair_worm_pa_not_derives_notEventuallySilent sim,
   marked_stair_worm_pa_not_derives_neg_notEventuallySilent sim⟩

/-- Full first-order PA independence of `markedBeepsInfinitelyManyTimesForm M qMark symMark`. -/
theorem marked_stair_worm_pa_independent_infinitely_many_times
    {M : Spec.Machine} {qMark : Nat} {symMark : Bool}
    (sim : SimulatesMarkedStairWorm M qMark symMark) :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M qMark symMark) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M qMark symMark)) :=
  ⟨marked_stair_worm_pa_not_derives_infinitely_many_times sim,
   marked_stair_worm_pa_not_derives_neg_infinitely_many_times sim⟩

/-! ## 5. Kernel Verification Audit -/

#print axioms smoothNorm_le_wormNorm_sq
#print axioms smoothNorm_add_omegaMul
#print axioms smoothNorm_omegaSqMul_add_omegaMul_le
#print axioms smoothNorm_limit_marker_budget
#print axioms o_smoothFrom_zero
#print axioms not_double_rise_of_isNF
#print axioms wormLtLex_smoothFrom_iff_o_lt
#print axioms wormLeLex_smoothFrom_iff_o_le
#print axioms wormLtLex_inSF_iff_o_lt
#print axioms wormLeLex_inSF_iff_o_le
#print axioms InSF_prefix
#print axioms InSF_snoc_le
#print axioms stair_inSF
#print axioms tau_le_o_stripped_stair
#print axioms expWorm_inSF
#print axioms cand_inSF_stripped
#print axioms cand_inSF
#print axioms cand_smooth_greedy
#print axioms stair_traj_battle_terminates
#print axioms stairBattle_ge_hardy_tau
#print axioms stairBattle_dominates_F
#print axioms SimulatesMarkedStairWorm.U_ne_nil
#print axioms SimulatesMarkedStairWorm.U_inSF
#print axioms SimulatesMarkedStairWorm.beepsInfinitelyOften
#print axioms SimulatesMarkedStairWorm.beepsInfinitelyManyTimes
#print axioms SimulatesMarkedStairWorm.exists_super_F_quiet_battle
#print axioms SimulatesMarkedStairWorm.quiet_window
#print axioms SimulatesMarkedStairWorm.count_growth
#print axioms marked_stair_worm_beeps_infinitely_often
#print axioms marked_stair_worm_beeps_infinitely_many_times
#print axioms marked_stair_worm_infinitely_often_sentence_true
#print axioms marked_stair_worm_notEventuallySilent_sentence_true
#print axioms marked_stair_worm_infinitely_many_times_sentence_true
#print axioms marked_stair_worm_pa_not_derives_infinitely_often
#print axioms marked_stair_worm_pa_not_derives_notEventuallySilent
#print axioms marked_stair_worm_pa_not_derives_infinitely_many_times
#print axioms marked_stair_worm_pa_not_derives_neg_infinitely_often
#print axioms marked_stair_worm_pa_not_derives_neg_notEventuallySilent
#print axioms marked_stair_worm_pa_not_derives_neg_infinitely_many_times
#print axioms marked_stair_worm_pa_independent_infinitely_often
#print axioms marked_stair_worm_pa_independent_notEventuallySilent
#print axioms marked_stair_worm_pa_independent_infinitely_many_times

end BeeperPA.Stair26

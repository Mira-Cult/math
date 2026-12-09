import BeeperPA.Worm.Greedy

/-!
# Budgeted Plays (Without König's Lemma), Theorem 6.19, and `LEMMA G` Growth (`M_51 .. M_30`)

Formalizes §§6.6–6.9 of Kapila (`hexagon:2611.00281v1`) and the `5L` limit-marker growth
argument (`kapila-derived-beeper-50/proof.md`), generalized to arbitrary relational
padded battles (`IsPaddedBattle`) so it covers `M_51` down to `M_30` and beyond:
- Inductive `HasPlay : E0 → Nat → Nat → Prop` (no `max`, no König's lemma, no rationals/reals)
- Conversion `hasPlay_to_seq`
- Lemmas 6.17(a)–(e) and Lemmas 6.18(a)–(c)
- **Theorem 6.19 (`hasPlay_hardy_bound`)**: for `0 < α` and `8 * (wormNorm α)^2 + 1000 ≤ t`,
  `∃ T, H α (t / (8 * wormNorm α)) ≤ T ∧ HasPlay α t T`
- Relational padded battles `IsPaddedBattle`, termination `padded_traj_battle_terminates`,
  monotone size bounds `IsPaddedBattle.wormSize_le_end`, and the **`5L` Limit-Marker Theorem**
  (`paddedBattle_ge_hardy_tau`, `paddedBattle_dominates_F`)
- Specialization to deterministic `wormRun base stride restartAdd` (`battlePhi_dominates_F`,
  `beepZeroLen_strictMono`, and **Master Growth Theorem `worm_growth_dominates_F`**).
-/

set_option autoImplicit false

namespace BeeperPA.Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Budgeted Plays (`HasPlay`) and Lemma 6.17(a)–(e) -/

/-- `HasPlay α t T` holds when there is a valid budgeted ordinal descent from `α` starting at
    time `t` and reaching `0` at end-time `T` (§6.6, Definition 6.13, König-free). -/
inductive HasPlay : E0 → Nat → Nat → Prop where
  | done (t : Nat) : HasPlay 0 t t
  | step {α β : E0} {t T : Nat} :
      wormNorm α ≤ t → β < α → HasPlay β (t + 1) T → HasPlay α t T

theorem HasPlay.time_le {α : E0} {t T : Nat} (h : HasPlay α t T) : t ≤ T := by
  induction h with
  | done t => exact Nat.le_refl t
  | step _ _ _ ih => exact Nat.le_trans (Nat.le_succ _) ih

theorem HasPlay.pos_step_of_ne_zero {α : E0} {t T : Nat} (hα : α ≠ 0) (h : HasPlay α t T) :
    t + 1 ≤ T := by
  cases h with
  | done => exact absurd rfl hα
  | step _ _ hrest => exact hrest.time_le

theorem HasPlay.norm_le {α : E0} {t T : Nat} (h : HasPlay α t T) : wormNorm α ≤ t := by
  cases h with
  | done t => simp
  | step hn _ _ => exact hn

/-- Convert any inductive `HasPlay α t T` witness into an explicit play sequence `δ_0 > ... > δ_L = 0`
    of length `L = T - t`. -/
theorem hasPlay_to_seq {α : E0} {t T : Nat} (hp : HasPlay α t T) :
    ∃ δ : Nat → E0,
      δ 0 = α ∧
      δ (T - t) = 0 ∧
      ∀ i < T - t, δ (i + 1) < δ i ∧ wormNorm (δ i) ≤ t + i := by
  induction hp with
  | done t =>
    refine ⟨fun _ => 0, rfl, by simp, ?_⟩
    intro i hi; rw [Nat.sub_self] at hi; nomatch hi
  | @step α β t T hnorm hlt hrest ih =>
    have ht1 : t + 1 ≤ T := hrest.time_le
    obtain ⟨δ', h0', hL', hstep'⟩ := ih
    let δ : Nat → E0
      | 0 => α
      | j + 1 => δ' j
    have hsub : T - t = (T - (t + 1)) + 1 := by omega
    refine ⟨δ, rfl, ?_, ?_⟩
    · rw [hsub]; exact hL'
    · intro i hi
      cases i with
      | zero =>
        refine ⟨?_, by simpa using hnorm⟩
        dsimp only [δ]; rw [h0']; exact hlt
      | succ j =>
        have hj : j < T - (t + 1) := by omega
        obtain ⟨hlt_j, hn_j⟩ := hstep' j hj
        exact ⟨hlt_j, by dsimp only [δ]; omega⟩

/-- Lemma 6.17(b): Shifting start time forward by `d` shifts end time by `d`. -/
theorem HasPlay.shift_time {α : E0} {t T : Nat} (d : Nat) (h : HasPlay α t T) :
    HasPlay α (t + d) (T + d) := by
  induction h with
  | done t => exact .done (t + d)
  | @step α β t T hn hlt _ ih =>
    have hstep_eq : t + 1 + d = (t + d) + 1 := by omega
    rw [hstep_eq] at ih
    exact .step (by omega) hlt ih

/-- Lemma 6.17(c) (Tail): `HasPlay γ (t + K) T → HasPlay (γ + ofNat K) t T` when `∥γ + K∥ ≤ t`. -/
theorem HasPlay.tail_ofNat (γ : E0) : (K t T : Nat) →
    wormNorm (γ + ofNat K) ≤ t → HasPlay γ (t + K) T → HasPlay (γ + ofNat K) t T
  | 0, t, T, _, hp => by simpa [ofNat] using hp
  | K + 1, t, T, hn, hp => by
    rw [wormNorm_add_ofNat] at hn
    have hlt : γ + ofNat K < γ + ofNat (K + 1) := by
      change γ + ofNat K < γ + (ofNat K + 1)
      rw [← add_assoc]
      exact lt_add_of_pos_right _ (omegaPow_pos 0)
    have hn_next : wormNorm (γ + ofNat K) ≤ t + 1 := by
      rw [wormNorm_add_ofNat]; omega
    have htime : (t + 1) + K = t + (K + 1) := by omega
    have ih := HasPlay.tail_ofNat γ K (t + 1) T hn_next (by rwa [htime])
    exact .step (by rw [wormNorm_add_ofNat]; omega) hlt ih

/-- Lemma 6.17(d) (Finite): For `m ≤ t`, `HasPlay (ofNat m) t (t + m)`. -/
theorem HasPlay.ofNat_play {m t : Nat} (hm : m ≤ t) : HasPlay (ofNat m) t (t + m) := by
  have h := HasPlay.tail_ofNat 0 m t (t + m) (by simp; exact hm) (.done (t + m))
  simpa using h

theorem rawAppend_isCNF_of_le_right : (u v1 v2 : RawE0) →
    RawE0.isCNF v1 = true → RawE0.isCNF (rawAppend u v2) = true →
    RawE0.ltb v2 v1 = false →
    RawE0.isCNF (rawAppend u v1) = true
  | .zero, v1, _, hv1, _, _ => hv1
  | u, .zero, v2, _, hu2, _ => by
    rw [rawAppend_zero]
    exact (rawAppend_isCNF_parts u v2 hu2).1
  | .cons eu .zero, .cons ev1 rv1, .cons ev2 rv2, hv1, hu2, hle => by
    have hu_cnf : RawE0.isCNF eu = true := (rawAppend_isCNF_parts (.cons eu .zero) _ hu2).1
    dsimp only [rawAppend] at hu2 ⊢
    change (!RawE0.ltb eu ev2 && RawE0.isCNF eu && RawE0.isCNF (.cons ev2 rv2)) = true at hu2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu2
    have hev_le : RawE0.ltb ev2 ev1 = false := by
      dsimp only [RawE0.ltb] at hle
      by_cases heq : ev2 = ev1
      · subst heq; exact RawE0.ltb_irrefl _
      · rw [beq_false_of_ne heq] at hle
        exact hle
    have heu_ev1 : RawE0.ltb eu ev1 = false := by
      cases hbad : RawE0.ltb eu ev1 with
      | false => rfl
      | true =>
        by_cases heq : ev1 = ev2
        · subst heq; rw [hu2.1.1] at hbad; cases hbad
        · have h12 : RawE0.ltb ev1 ev2 = true := by
            cases h : RawE0.ltb ev1 ev2 with
            | true => rfl
            | false => exact absurd (RawE0.ltb_total ev2 ev1 hev_le h) (Ne.symm heq)
          have := RawE0.ltb_trans _ _ _ hbad h12
          rw [hu2.1.1] at this; cases this
    change (!RawE0.ltb eu ev1 && RawE0.isCNF eu && RawE0.isCNF (.cons ev1 rv1)) = true
    simp [heu_ev1, hu_cnf, hv1]
  | .cons _ _, .cons _ _, .zero, _, _, hle => nomatch hle
  | .cons eu1 (.cons eu2 ru), v1, v2, hv1, hu2, hle => by
    dsimp only [rawAppend] at hu2
    simp only [RawE0.isCNF, Bool.and_eq_true] at hu2
    have ih := rawAppend_isCNF_of_le_right (.cons eu2 ru) v1 v2 hv1 hu2.2 hle
    dsimp only [rawAppend]
    simp only [RawE0.isCNF, Bool.and_eq_true]
    exact ⟨hu2.1, ih⟩

theorem isNormalAdd_of_le_right {ρ ξ ζ : E0} (hnorm : IsNormalAdd ρ ζ) (hle : ξ ≤ ζ) :
    IsNormalAdd ρ ξ :=
  rawAppend_isCNF_of_le_right ρ.val ξ.val ζ.val ξ.property hnorm hle

/-- Lemma 6.17(e) (Sum): Composing a play on normal suffix `ζ` with a play on limit prefix `ρ`. -/
theorem HasPlay.sum_limit_aux {ρ ζ : E0} (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) :
    ∀ {ξ : E0} {t_ξ T_ζ T_end : Nat},
      ξ ≤ ζ →
      HasPlay ξ t_ξ T_ζ →
      HasPlay ρ (T_ζ + wormNorm ρ + 1) T_end →
      HasPlay (ρ + ξ) (t_ξ + wormNorm ρ + 1) T_end := by
  intro ξ t_ξ T_ζ T_end hξ_le hp_ξ hp_ρ
  induction hp_ξ with
  | done t0 =>
    simpa using hp_ρ
  | @step α β t0 T0 hn_α hlt _ ih =>
    have hnorm_α : IsNormalAdd ρ α := isNormalAdd_of_le_right hnorm hξ_le
    have hn_sum : wormNorm (ρ + α) ≤ t0 + wormNorm ρ + 1 := by
      have := wormNorm_normalAdd_le hρ hnorm_α
      omega
    have hlt_sum : ρ + β < ρ + α := add_lt_add_left hlt ρ
    have ih_step := ih (le_trans (le_of_lt hlt) hξ_le) hp_ρ
    have htime : t0 + 1 + wormNorm ρ + 1 = (t0 + wormNorm ρ + 1) + 1 := by omega
    rw [htime] at ih_step
    exact .step hn_sum hlt_sum ih_step

theorem HasPlay.sum_limit {ρ ζ : E0} {t T_ζ T_end : Nat}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) (hζ : omega ≤ ζ)
    (ht : wormNorm (ρ + ζ) ≤ t)
    (hp_ζ : HasPlay ζ (t - (wormNorm ρ + 1)) T_ζ)
    (hp_ρ : HasPlay ρ (T_ζ + wormNorm ρ + 1) T_end) :
    HasPlay (ρ + ζ) t T_end := by
  have hsum_norm := wormNorm_normalAdd_inf hρ hnorm hζ
  have hle_t : wormNorm ρ + 1 ≤ t := by omega
  have heq_t : (t - (wormNorm ρ + 1)) + wormNorm ρ + 1 = t := by omega
  rw [← heq_t]
  exact HasPlay.sum_limit_aux hρ hnorm (le_refl ζ) hp_ζ hp_ρ

/-! ## 2. Lemma 6.18(a)–(c) (Finite Exponents `ω`, `ω · k`, `ω²`) -/

/-- Lemma 6.18(a1): `E(ω, t) ≥ 2t + 2` for `2 ≤ t`. -/
theorem hasPlay_omega {t : Nat} (ht : 2 ≤ t) :
    ∃ T : Nat, 2 * t + 2 ≤ T ∧ HasPlay omega t T := by
  refine ⟨2 * t + 2, Nat.le_refl _, ?_⟩
  apply HasPlay.step (β := ofNat (t + 1)) (by simp; exact ht) (ofNat_lt_omega (t + 1))
  have heq : 2 * t + 2 = (t + 1) + (t + 1) := by omega
  rw [heq]
  exact HasPlay.ofNat_play (Nat.le_refl (t + 1))

/-- Lemma 6.18(a2): `E(ρ + ω, t) ≥ E(ρ, 2t + 2 - ∥ρ∥)` for normal `ρ + ω` with `∥ρ∥ + 3 ≤ t`. -/
theorem hasPlay_add_omega {ρ : E0} {t T : Nat}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ omega)
    (ht : wormNorm ρ + 3 ≤ t)
    (hp : HasPlay ρ (2 * t + 2 - wormNorm ρ) T) :
    HasPlay (ρ + omega) t T := by
  have hn_sum : wormNorm (ρ + omega) = wormNorm ρ + 3 := by
    simpa [omegaMul_one] using wormNorm_add_omegaMul hρ 1 hnorm
  let K := t + 1 - wormNorm ρ
  have hlt : ρ + ofNat K < ρ + omega := add_lt_add_left (ofNat_lt_omega K) ρ
  apply HasPlay.step (by omega) hlt
  apply HasPlay.tail_ofNat ρ K (t + 1) T
  · rw [wormNorm_add_ofNat]; omega
  · have htime : (t + 1) + K = 2 * t + 2 - wormNorm ρ := by omega
    rwa [htime]

/-- Lemma 6.18(b1): `E(ρ + ω · k, t) ≥ E(ρ, ∥ρ∥ + 2^k (σ + 8) - 8)`. -/
theorem hasPlay_add_omegaMul {ρ : E0} (hρ : ρ.isLimit = true) :
    (k : Nat) → (hnorm : IsNormalAdd ρ (omegaMul k)) →
    ∀ {t T : Nat}, wormNorm ρ + 3 * k ≤ t →
      HasPlay ρ (wormNorm ρ + 2 ^ k * (t - (wormNorm ρ + 3 * k) + 8) - 8) T →
      HasPlay (ρ + omegaMul k) t T
  | 0, _, t, T, ht, hp => by
    have heq : wormNorm ρ + 2 ^ 0 * (t - (wormNorm ρ + 3 * 0) + 8) - 8 = t := by
      simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
      omega
    rw [heq] at hp
    simpa using hp
  | k + 1, hnorm, t, T, ht, hp => by
    let ρ' := ρ + omegaMul k
    have hnorm_k : IsNormalAdd ρ (omegaMul k) := by
      change RawE0.isCNF (rawAppend ρ.val (repeatOmega (1 : E0).val k)) = true
      have hcnf : RawE0.isCNF (rawAppend ρ.val (repeatOmega (1 : E0).val (k + 1))) = true := hnorm
      rw [← rawAppend_repeatOmega_one (1 : E0).val k, ← rawAppend_assoc] at hcnf
      exact (rawAppend_isCNF_parts _ _ hcnf).1
    have hnorm_om : IsNormalAdd ρ' omega := by
      change RawE0.isCNF (rawAppend (ρ + omegaMul k).val (.cons (1 : E0).val .zero)) = true
      rw [normalAdd_val hnorm_k, rawAppend_assoc]
      change RawE0.isCNF (rawAppend ρ.val (rawAppend (repeatOmega (1 : E0).val k) (.cons (1 : E0).val .zero))) = true
      rw [rawAppend_repeatOmega_one (1 : E0).val k]
      exact hnorm
    have hρ'_lim : ρ'.isLimit = true := by
      cases k with
      | zero => simpa [ρ'] using hρ
      | succ m =>
        obtain ⟨hne, hns⟩ := isLimit_iff.mp (omegaMul_isLimit (Nat.succ_pos m))
        exact isLimit_iff.mpr ⟨add_ne_zero_of_right hne, by rw [isSucc_normalAdd hnorm_k hne, hns]⟩
    have hm_ρ' : wormNorm ρ' = wormNorm ρ + 3 * k := wormNorm_add_omegaMul hρ k hnorm_k
    have hsum_eq : ρ + omegaMul (k + 1) = ρ' + omega := by
      rw [omegaMul_succ, ← add_assoc]
    rw [hsum_eq]
    apply hasPlay_add_omega hρ'_lim hnorm_om (by omega)
    let t' := 2 * t + 2 - wormNorm ρ'
    apply hasPlay_add_omegaMul hρ k hnorm_k (t := t') (by omega)
    have htime_eq :
        wormNorm ρ + 2 ^ k * (t' - (wormNorm ρ + 3 * k) + 8) - 8 =
        wormNorm ρ + 2 ^ (k + 1) * (t - (wormNorm ρ + 3 * (k + 1)) + 8) - 8 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hslack : t' - (wormNorm ρ + 3 * k) + 8 = 2 * (t - (wormNorm ρ + 3 * (k + 1)) + 8) := by
        dsimp only [t']; omega
      rw [hslack, hpow, ← Nat.mul_assoc (2 ^ k) 2, Nat.mul_comm (2 ^ k) 2]
    rwa [htime_eq]

/-- Lemma 6.18(b2): `E(ω · k, t) ≥ 2^k (σ + 8) - 10` for `1 ≤ k` and `3k - 1 ≤ t`. -/
theorem hasPlay_omegaMul {k t : Nat} (hk : 1 ≤ k) (ht : 3 * k - 1 ≤ t) :
    ∃ T : Nat, 2 ^ k * (t - (3 * k - 1) + 8) - 10 ≤ T ∧ HasPlay (omegaMul k) t T := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hgt1
  · obtain ⟨T, hT, hp⟩ := hasPlay_omega (by omega : 2 ≤ t)
    refine ⟨T, ?_, by simpa [omegaMul_one] using hp⟩
    simp only [Nat.pow_one]; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt1
    -- `k = 2 + m = (m + 1) + 1`, write `omegaMul (m + 2) = omega + omegaMul (m + 1)`:
    have hk_eq : 2 + m = m + 2 := by omega
    rw [hk_eq] at ht ⊢
    let σ := t - (3 * (m + 2) - 1)
    let t_ω := 2 + 2 ^ (m + 1) * (σ + 8) - 8
    have hpow_ge : 2 ≤ 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      have := Nat.one_le_pow m 2 (by decide)
      omega
    have ht_ω_ge : 2 ≤ t_ω := by
      have : 16 ≤ 2 ^ (m + 1) * (σ + 8) := Nat.le_trans (by decide : 16 ≤ 2 * 8)
        (Nat.mul_le_mul hpow_ge (by omega))
      dsimp only [t_ω]; omega
    obtain ⟨T, hT, hp_ω⟩ := hasPlay_omega ht_ω_ge
    have hnorm_om : IsNormalAdd omega (omegaMul (m + 1)) :=
      (repeatOmega_normalAdd 1 (m + 1)).1
    have hsum_om : omega + omegaMul (m + 1) = omegaMul (m + 2) :=
      (repeatOmega_normalAdd 1 (m + 1)).2
    refine ⟨T, ?_, ?_⟩
    · have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have : 16 ≤ 2 ^ (m + 1) * (σ + 8) := Nat.le_trans (by decide : 16 ≤ 2 * 8)
        (Nat.mul_le_mul hpow_ge (by omega))
      rw [hpow2, Nat.mul_assoc]
      dsimp only [t_ω, σ] at hT ⊢
      omega
    · rw [← hsum_om]
      apply hasPlay_add_omegaMul omega_isLimit (m + 1) hnorm_om (by rw [wormNorm_omega]; omega)
      have harg_eq : wormNorm omega + 2 ^ (m + 1) * (t - (wormNorm omega + 3 * (m + 1)) + 8) - 8 = t_ω := by
        rw [wormNorm_omega]; dsimp only [t_ω, σ]; congr 2; congr 1; omega
      rwa [harg_eq]

/-- Lemma 6.18(c1): `E(ω², t) ≥ 2^((t + 2) / 6) * (t + 2)` for `4 ≤ t`. -/
theorem hasPlay_omegaSq {t : Nat} (ht : 4 ≤ t) :
    ∃ T : Nat, 2 ^ ((t + 2) / 6) * (t + 2) ≤ T ∧ HasPlay (omegaPow (ofNat 2)) t T := by
  let k := (t + 2) / 6
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hk_mul : 6 * k ≤ t + 2 := by dsimp only [k]; omega
  let K := t + 2 - 3 * k
  let β := omegaMul k + ofNat K
  have hβ_lt : β < omegaPow (ofNat 2) := by
    apply add_lt_omegaPow (omegaMul_lt_omegaSq k)
    exact lt_trans (ofNat_lt_omega K) (omegaPow_strictMono (ofNat_strictMono (by decide : 1 < 2)))
  have hβ_norm : wormNorm β = t + 1 := by
    unfold β
    rw [wormNorm_add_ofNat, wormNorm_omegaMul hk1]
    dsimp only [K]; omega
  obtain ⟨T, hT, hp_om⟩ := hasPlay_omegaMul (k := k) (t := (t + 1) + K) hk1 (by omega)
  refine ⟨T, ?_, ?_⟩
  · have hslack : (t + 1) + K - (3 * k - 1) = 2 * K := by dsimp only [K]; omega
    rw [hslack] at hT
    have h2K : t + 2 ≤ 2 * K := by dsimp only [K]; omega
    have hpow_ge2 : 2 ≤ 2 ^ k := by
      obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le hk1
      rw [hkm, Nat.add_comm 1 m, Nat.pow_succ]
      have := Nat.one_le_pow m 2 (by decide)
      omega
    have hmul1 : 2 ^ k * (t + 2 + 8) ≤ 2 ^ k * (2 * K + 8) :=
      Nat.mul_le_mul_left (2 ^ k) (by omega)
    have hmul2 : 16 ≤ 2 ^ k * 8 := Nat.mul_le_mul_right 8 hpow_ge2
    rw [Nat.mul_add] at hmul1
    change 2 ^ k * (t + 2) ≤ T
    omega
  · apply HasPlay.step (by simp; omega) hβ_lt
    exact HasPlay.tail_ofNat (omegaMul k) K (t + 1) T (by rw [hβ_norm]; exact Nat.le_refl _) hp_om

/-- Lemma 6.18(c2): Passing through `ω²` after `ρ` reaches `t_next ≥ ∥ρ∥ + 2^((σ + 6) / 6) * (σ + 6)`. -/
theorem hasPlay_add_omegaSq {ρ : E0} {t : Nat}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ (omegaPow (ofNat 2)))
    (ht : wormNorm ρ + 5 ≤ t) :
    let σ := t - (wormNorm ρ + 5)
    ∃ t_next : Nat,
      wormNorm ρ + 2 ^ ((σ + 6) / 6) * (σ + 6) ≤ t_next ∧
      ∀ T : Nat, HasPlay ρ t_next T → HasPlay (ρ + omegaPow (ofNat 2)) t T := by
  intro σ
  let k := (σ + 6) / 6
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hk_mul : 6 * k ≤ σ + 6 := by dsimp only [k]; omega
  let K := σ + 6 - 3 * k
  have hnorm_omk : IsNormalAdd ρ (omegaMul k) :=
    isNormalAdd_of_le_right hnorm (le_of_lt (omegaMul_lt_omegaSq k))
  let t1 := (t + 1) + K
  let t_next := wormNorm ρ + 2 ^ k * (t1 - (wormNorm ρ + 3 * k) + 8) - 8
  refine ⟨t_next, ?_, ?_⟩
  · have hslack : t1 - (wormNorm ρ + 3 * k) = 2 * K := by
      dsimp only [t1, K, σ]; omega
    have h2K : σ + 6 ≤ 2 * K := by dsimp only [K]; omega
    have hpow_ge2 : 2 ≤ 2 ^ k := by
      obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le hk1
      rw [hkm, Nat.add_comm 1 m, Nat.pow_succ]
      have := Nat.one_le_pow m 2 (by decide)
      omega
    change wormNorm ρ + 2 ^ k * (σ + 6) ≤ t_next
    dsimp only [t_next]
    rw [hslack]
    have hmul1 : 2 ^ k * (σ + 6 + 8) ≤ 2 ^ k * (2 * K + 8) :=
      Nat.mul_le_mul_left (2 ^ k) (by omega)
    have hmul2 : 16 ≤ 2 ^ k * 8 := Nat.mul_le_mul_right 8 hpow_ge2
    rw [Nat.mul_add] at hmul1
    omega
  · intro T hp_ρ
    let β := (ρ + omegaMul k) + ofNat K
    have hβ_lt : β < ρ + omegaPow (ofNat 2) := by
      unfold β
      rw [add_assoc]
      apply add_lt_add_left _ ρ
      apply add_lt_omegaPow (omegaMul_lt_omegaSq k)
      exact lt_trans (ofNat_lt_omega K) (omegaPow_strictMono (ofNat_strictMono (by decide : 1 < 2)))
    have hβ_norm : wormNorm β = t + 1 := by
      unfold β
      rw [wormNorm_add_ofNat, wormNorm_add_omegaMul hρ k hnorm_omk]
      dsimp only [K, σ]; omega
    apply HasPlay.step (by rw [wormNorm_add_omegaSq hρ hnorm]; exact ht) hβ_lt
    apply HasPlay.tail_ofNat (ρ + omegaMul k) K (t + 1) T (by rw [hβ_norm]; exact Nat.le_refl _)
    exact hasPlay_add_omegaMul hρ k hnorm_omk (t := t1) (by dsimp only [t1, K, σ]; omega) hp_ρ

/-! ## 3. Theorem 6.19: Hardy Bound for Plays (`hasPlay_hardy_bound`) -/

theorem le_div_of_mul_le {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  have hdiv := Nat.div_add_mod c b
  have hmod := Nat.mod_lt c hb
  rcases Nat.lt_or_ge (c / b) a with hgt | hle
  · have hge : c / b + 1 ≤ a := hgt
    have hmul : b * (c / b + 1) ≤ b * a := Nat.mul_le_mul_left b hge
    rw [Nat.mul_comm b a] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · exact hle

theorem prefix_zero_or_isLimit_of_normal_omegaPow {ρ δ : E0}
    (hδ : δ ≠ 0) (hnorm : IsNormalAdd ρ (omegaPow δ)) :
    ρ = 0 ∨ ρ.isLimit = true := by
  rcases trichotomy_succ_limit ρ with rfl | hs | ⟨_, _, hl⟩
  · exact .inl rfl
  · exfalso
    have h1 : ρ = fund ρ 0 + 1 := (fund_zero_add_one_of_isSucc hs).symm
    have hcnf : RawE0.isCNF (rawAppend ρ.val (.cons δ.val .zero)) = true := hnorm
    rw [h1, normalAdd_val (isNormalAdd_one (fund ρ 0)), rawAppend_assoc] at hcnf
    have hpart := (rawAppend_isCNF_parts _ _ hcnf).2
    change RawE0.isCNF (.cons .zero (.cons δ.val .zero)) = true at hpart
    cases hv : δ.val with
    | zero => exact hδ (Subtype.ext hv)
    | cons _ _ => rw [hv] at hpart; simp [RawE0.isCNF, RawE0.ltb] at hpart
  · exact .inr hl

theorem wormNorm_ge_three_of_normal_omegaSq {ρ : E0} (hρ_ne : ρ ≠ 0)
    (hnorm : IsNormalAdd ρ (omegaPow (ofNat 2))) : 3 ≤ wormNorm ρ := by
  cases hv : ρ.val with
  | zero => exact absurd (Subtype.ext hv) hρ_ne
  | cons e r =>
    have he_cnf : RawE0.isCNF e = true := (isCNF_tail (by rw [← hv]; exact ρ.property)).1
    let γ : E0 := ⟨e, he_cnf⟩
    -- First exponent `γ` of `ρ` satisfies `ofNat 2 ≤ γ` because `rawAppend (.cons e r) (.cons 2 .zero)` is CNF!
    have h2_le_γ : ofNat 2 ≤ γ := by
      change RawE0.ltb e (ofNat 2).val = false
      have hcnf : RawE0.isCNF (rawAppend (.cons e r) (.cons (ofNat 2).val .zero)) = true := by
        rw [← hv]; exact hnorm
      clear hρ_ne hnorm hv he_cnf γ
      induction r generalizing e with
      | zero =>
        dsimp only [rawAppend] at hcnf
        change (!RawE0.ltb e (ofNat 2).val && _ && _) = true at hcnf
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcnf
        exact hcnf.1.1
      | cons e2 r2 _ ihr =>
        dsimp only [rawAppend] at hcnf
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hcnf
        have ih2 := ihr e2 hcnf.2
        cases hbad : RawE0.ltb e (ofNat 2).val with
        | false => exact rfl
        | true =>
          by_cases heq : e2 = e
          · subst heq; rw [ih2] at hbad; cases hbad
          · have h2e : RawE0.ltb e2 e = true := by
              cases h : RawE0.ltb e2 e with
              | true => rfl
              | false => exact absurd (RawE0.ltb_total e e2 hcnf.1.1 h) (Ne.symm heq)
            have := RawE0.ltb_trans _ _ _ h2e hbad
            rw [ih2] at this; cases this
    have hγ_ne : γ ≠ 0 := ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) h2_le_γ)
    cases hγv : γ.val with
    | zero => exact absurd (Subtype.ext hγv) hγ_ne
    | cons ee er =>
      have he_eq : e = .cons ee er := hγv
      -- `wormNorm ρ ≥ wormSize (incrWorm (canonWorm γ))`!
      have hhead_le : wormSize (incrWorm (canonWorm γ)) ≤ wormNorm ρ := by
        unfold wormNorm canonWorm
        rw [hv, he_eq, hγv]
        cases r with
        | zero => exact Nat.le_refl _
        | cons er1 rr1 =>
          cases er1 with
          | zero => dsimp only [rawCanonWorm]; rw [wormSize_append]; omega
          | cons _ _ => dsimp only [rawCanonWorm]; rw [wormSize_append, wormSize_append]; omega
      -- Now show `3 ≤ wormSize (incrWorm (canonWorm γ))`:
      have hcan_ne : canonWorm γ ≠ [] := rawCanonWorm_ne_nil γ.val (fun hc => hγ_ne (Subtype.ext hc))
      cases hW : canonWorm γ with
      | nil => exact absurd hW hcan_ne
      | cons x xs =>
        cases xs with
        | nil =>
          -- `canonWorm γ = [x]`, so `γ = o [x] = tau (x + 1)`. If `x = 0`, `γ = 1 < 2`, contradiction!
          have hx_pos : 1 ≤ x := by
            rcases Nat.eq_or_lt_of_le (Nat.zero_le x) with hx_eq | hx_lt
            · have hγ1 : γ = 1 := by
                rw [← o_canonWorm γ, hW, ← hx_eq, o_singleton 0]; rfl
              rw [hγ1] at h2_le_γ
              exact absurd (ofNat_strictMono (by decide : 1 < 2)) (not_lt_iff_le.mpr h2_le_γ)
            · exact hx_lt
          rw [hW] at hhead_le
          simp only [incrWorm_cons, incrWorm_nil, wormSize_singleton] at hhead_le
          omega
        | cons y ys =>
          rw [hW] at hhead_le
          simp only [incrWorm_cons, wormSize_cons] at hhead_le
          omega

theorem exponent_dichotomy_three {δ : E0} (hδ : δ ≠ 0) :
    δ = 1 ∨ δ = ofNat 2 ∨ ofNat 3 ≤ δ := by
  rcases lt_or_ge δ (ofNat 3) with hlt3 | hge3
  · have hlt_om : δ < omega := lt_trans hlt3 (ofNat_lt_omega 3)
    obtain ⟨m, rfl⟩ := lt_omega_eq_ofNat hlt_om
    have hm_ne : m ≠ 0 := fun hc => by subst hc; exact hδ rfl
    have hm_lt3 : m < 3 := by
      rcases Nat.lt_or_ge m 3 with hlt | hge
      · exact hlt
      · exact absurd hlt3 (not_lt_iff_le.mpr (ofNat_mono hge))
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr hge3)

theorem rawAppend_repeatOmega_omegaSq_isCNF {e : E0} (he : ofNat 2 ≤ e) :
    (u : RawE0) → (k : Nat) →
    RawE0.isCNF (rawAppend u (repeatOmega e.val (k + 1))) = true →
    RawE0.isCNF (rawAppend (rawAppend u (repeatOmega e.val (k + 1))) (.cons (ofNat 2).val .zero)) = true := by
  intro u k hcnf
  rw [rawAppend_assoc]
  have hrep_app : ∀ m, rawAppend (repeatOmega e.val (m + 1)) (.cons (ofNat 2).val .zero) =
      .cons e.val (rawAppend (repeatOmega e.val m) (.cons (ofNat 2).val .zero)) := fun _ => rfl
  -- Prove `RawE0.isCNF (rawAppend (repeatOmega e.val (k + 1)) (.cons 2 .zero)) = true`, then lift via `rawAppend_isCNF_of_le_right`!
  have hrep2_cnf : ∀ m, RawE0.isCNF (rawAppend (repeatOmega e.val (m + 1)) (.cons (ofNat 2).val .zero)) = true := by
    intro m; induction m with
    | zero =>
      dsimp only [repeatOmega, rawAppend]
      change (!RawE0.ltb e.val (ofNat 2).val && RawE0.isCNF e.val && RawE0.isCNF (.cons (ofNat 2).val .zero)) = true
      have hle_raw : RawE0.ltb e.val (ofNat 2).val = false := he
      have h2_cnf : RawE0.isCNF (.cons (ofNat 2).val .zero) = true := (omegaPow (ofNat 2)).property
      simp [hle_raw, e.property, h2_cnf]
    | succ m ihm =>
      change (!RawE0.ltb e.val e.val && RawE0.isCNF e.val &&
              RawE0.isCNF (rawAppend (repeatOmega e.val (m + 1)) (.cons (ofNat 2).val .zero))) = true
      simp [RawE0.ltb_irrefl, e.property, ihm]
  clear hrep_app
  induction u with
  | zero => exact hrep2_cnf k
  | cons eu ru _ ih_ru =>
    cases ru with
    | zero =>
      have h2k : RawE0.isCNF (.cons e.val (rawAppend (repeatOmega e.val k) (.cons (ofNat 2).val .zero))) = true :=
        hrep2_cnf k
      dsimp only [rawAppend] at hcnf ⊢
      change (!RawE0.ltb eu e.val && RawE0.isCNF eu && _) = true at hcnf
      simp only [Bool.and_eq_true] at hcnf
      change (!RawE0.ltb eu e.val && RawE0.isCNF eu && _) = true
      simp [hcnf.1, h2k]
    | cons eu2 ru2 =>
      dsimp only [rawAppend] at hcnf ⊢
      simp only [RawE0.isCNF, Bool.and_eq_true] at hcnf ⊢
      exact ⟨hcnf.1, ih_ru hcnf.2⟩

/-- Helper for Case 3c: when `ofNat 3 ≤ δ` and `1 ≤ y`, `λ' := fund (ρ + omegaPow δ) y` is a limit
    ordinal such that `λ' + ω²` is normal and `λ' + ω² < ρ + omegaPow δ`. -/
theorem case3c_step_props {ρ δ : E0} {y : Nat}
    (hnorm : IsNormalAdd ρ (omegaPow δ)) (hδ3 : ofNat 3 ≤ δ) (hy1 : 1 ≤ y) :
    let lam' := fund (ρ + omegaPow δ) y
    lam'.isLimit = true ∧
    IsNormalAdd lam' (omegaPow (ofNat 2)) ∧
    lam' + omegaPow (ofNat 2) < ρ + omegaPow δ := by
  have hδ_ne : δ ≠ 0 := ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 3)) hδ3)
  obtain ⟨hf_eq, hf_norm⟩ := fund_normalAdd hnorm (omegaPow_ne_zero δ) y
  dsimp only
  rw [hf_eq]
  rcases trichotomy_succ_limit δ with rfl | hs_δ | ⟨_, _, hl_δ⟩
  · exact absurd rfl hδ_ne
  · let e := fund δ 0
    have hδ_eq : δ = e + 1 := (fund_zero_add_one_of_isSucc hs_δ).symm
    have h2_le_e : ofNat 2 ≤ e := by
      rcases lt_or_ge e (ofNat 2) with hlt | hge
      · have : e + 1 ≤ ofNat 2 := succ_le_of_lt hlt
        rw [← hδ_eq] at this
        exact absurd (ofNat_strictMono (by decide : 2 < 3)) (not_lt_iff_le.mpr (le_trans hδ3 this))
      · exact hge
    have he_ne : e ≠ 0 := ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) h2_le_e)
    rw [fund_omegaPow_of_isSucc hs_δ y] at hf_norm ⊢
    have hrep_lim : (repeatOmegaE0 e (y + 1)).isLimit = true := by
      have h_ns : ∀ m, isSuccRaw (repeatOmega e.val (m + 1)) = false := by
        intro m; induction m with
        | zero => cases hv : e.val with | zero => exact absurd (Subtype.ext hv) he_ne | cons _ _ => rfl
        | succ m ihm => change isSuccRaw (.cons e.val (.cons e.val _)) = false; rw [isSuccRaw_cons_cons]; exact ihm
      exact isLimit_iff.mpr ⟨(fun hc => nomatch congrArg Subtype.val hc), h_ns y⟩
    obtain ⟨hrep_ne, hrep_ns⟩ := isLimit_iff.mp hrep_lim
    refine ⟨?_, ?_, ?_⟩
    · exact isLimit_iff.mpr ⟨add_ne_zero_of_right hrep_ne, by rw [isSucc_normalAdd hf_norm hrep_ne, hrep_ns]⟩
    · change RawE0.isCNF (rawAppend (ρ + repeatOmegaE0 e (y + 1)).val (.cons (ofNat 2).val .zero)) = true
      rw [normalAdd_val hf_norm]
      exact rawAppend_repeatOmega_omegaSq_isCNF h2_le_e ρ.val y hf_norm
    · rw [add_assoc]
      apply add_lt_add_left _ ρ
      apply add_lt_omegaPow
      · rw [← fund_omegaPow_of_isSucc hs_δ y]
        exact fund_lt (omegaPow_ne_zero δ) y
      · apply omegaPow_strictMono
        exact lt_of_le_of_lt h2_le_e (by rw [hδ_eq]; exact lt_add_of_pos_right e (omegaPow_pos 0))
  · let e := fund δ y
    have hom_le_δ : omega ≤ δ := by
      obtain ⟨hne_d, hns_d⟩ := isLimit_iff.mp hl_δ
      rcases lt_or_ge δ omega with hlt_om | hge_om
      · obtain ⟨m, hm_eq⟩ := lt_omega_eq_ofNat hlt_om
        cases m with
        | zero => exact absurd hm_eq hne_d
        | succ m' =>
          have hs_m : (ofNat (m' + 1)).isSucc = true := isSucc_add_one (ofNat m')
          rw [← hm_eq] at hs_m; rw [hs_m] at hns_d; cases hns_d
      · exact hge_om
    have hy_lt_δ : ofNat y < δ := lt_of_lt_of_le (ofNat_lt_omega y) hom_le_δ
    have hy_lt_e : ofNat y < e :=
      gap_lemma δ hl_δ hy_lt_δ (by rw [norm_ofNat]; exact Nat.le_refl y)
    have h2_le_e : ofNat 2 ≤ e :=
      le_trans (ofNat_mono (by omega : 2 ≤ y + 1)) (succ_le_of_lt hy_lt_e)
    have he_ne : e ≠ 0 := ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) h2_le_e)
    rw [fund_omegaPow_of_isLimit hl_δ y] at hf_norm ⊢
    obtain ⟨hom_ne, hom_ns⟩ := isLimit_iff.mp (isLimit_omegaPow_of_ne_zero he_ne)
    refine ⟨?_, ?_, ?_⟩
    · exact isLimit_iff.mpr ⟨add_ne_zero_of_right hom_ne, by rw [isSucc_normalAdd hf_norm hom_ne, hom_ns]⟩
    · change RawE0.isCNF (rawAppend (ρ + omegaPow e).val (.cons (ofNat 2).val .zero)) = true
      rw [normalAdd_val hf_norm]
      exact rawAppend_repeatOmega_omegaSq_isCNF h2_le_e ρ.val 0 hf_norm
    · rw [add_assoc]
      apply add_lt_add_left _ ρ
      apply add_lt_omegaPow
      · exact omegaPow_strictMono (fund_lt (isLimit_iff.mp hl_δ).1 y)
      · exact omegaPow_strictMono (lt_of_le_of_lt h2_le_e (fund_lt (isLimit_iff.mp hl_δ).1 y))

/-- **Theorem 6.19 (`hasPlay_hardy_bound`)**: For every `α > 0` and `8 * ∥α∥^2 + 1000 ≤ t`,
    there exists a play from `(α, t)` ending at time `T ≥ H α (t / (8 * ∥α∥))`. -/
theorem hasPlay_hardy_bound (α : E0) (hα : 0 < α) :
    ∀ (t : Nat), 8 * (wormNorm α) ^ 2 + 1000 ≤ t →
    ∃ T : Nat, H α (t / (8 * wormNorm α)) ≤ T ∧ HasPlay α t T := by
  intro t ht
  let n := wormNorm α
  change 8 * n ^ 2 + 1000 ≤ t at ht
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hn1 : 1 ≤ n := wormNorm_pos_of_ne_zero hα_ne
  have hn_sq : n * n = n ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
  have h8nn : 8 * n * n ≤ t := by rw [Nat.mul_assoc, hn_sq]; omega
  let y := t / (8 * n)
  change ∃ T : Nat, H α y ≤ T ∧ HasPlay α t T
  have hn_le_y : n ≤ y := le_div_of_mul_le (by omega) (by rw [Nat.mul_comm n (8 * n)]; exact h8nn)
  have hy1 : 1 ≤ y := Nat.le_trans hn1 hn_le_y
  have hy_mul : y * (8 * n) ≤ t := Nat.div_mul_le_self t (8 * n)
  have h8n_le_t : 8 * n ≤ t := by
    have : 8 * n * 1 ≤ 8 * n * n := Nat.mul_le_mul_left (8 * n) hn1
    omega
  rcases trichotomy_succ_limit α with rfl | hs_α | ⟨_, _, hl_α⟩
  · exact absurd hα (lt_irrefl 0)
  · -- Successor `α = γ + 1` (`γ = fund α 0`):
    let γ := fund α 0
    have hα_eq : α = γ + 1 := (fund_zero_add_one_of_isSucc hs_α).symm
    rcases lt_or_ge γ omega with hγ_fin | hγ_inf
    · -- Case 1: `α` is finite (`α = ofNat m`, `m = n`)!
      obtain ⟨k, hk_eq⟩ := lt_omega_eq_ofNat hγ_fin
      have hα_fin : α = ofNat (k + 1) := by rw [hα_eq, hk_eq]; rfl
      have hn_eq : n = k + 1 := by dsimp only [n]; rw [hα_fin, wormNorm_ofNat]
      refine ⟨t + (k + 1), ?_, ?_⟩
      · rw [hα_fin, H_ofNat]
        have hy_le_t : y ≤ t := Nat.div_le_self t (8 * n)
        omega
      · rw [hα_fin]
        exact HasPlay.ofNat_play (by omega)
    · -- Case 2: `α = γ + 1` with `omega ≤ γ`:
      have hγ_pos : 0 < γ := lt_of_lt_of_le (omegaPow_pos 1) hγ_inf
      have hγ_lt : γ < α := by rw [hα_eq]; exact lt_add_of_pos_right γ (omegaPow_pos 0)
      let m := wormNorm γ
      have hm1 : 1 ≤ m := wormNorm_pos_of_ne_zero (ne_of_gt hγ_pos)
      have hn_m : n = m + 1 := by
        dsimp only [n, m]
        rw [hα_eq, show (1 : E0) = ofNat 1 from rfl, wormNorm_add_ofNat]
      have ht1_bound : 8 * m ^ 2 + 1000 ≤ t + 1 := by
        have hm_sq : m ^ 2 ≤ n ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul (by omega) (by omega)
        omega
      obtain ⟨T, hT, hp_γ⟩ := hasPlay_hardy_bound γ hγ_pos (t + 1) ht1_bound
      change H γ ((t + 1) / (8 * m)) ≤ T at hT
      have hy1_le : y + 1 ≤ (t + 1) / (8 * m) := by
        apply le_div_of_mul_le (by omega)
        have h1 : (y + 1) * (8 * m) = y * (8 * m) + 8 * m := Nat.succ_mul y (8 * m)
        have h2 : y * (8 * (m + 1)) = y * (8 * m) + 8 * y := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm y 8]
        have hm_lt_y : m < y := by omega
        rw [hn_m] at hy_mul
        omega
      refine ⟨T, ?_, .step (by change n ≤ t; omega) hγ_lt hp_γ⟩
      rw [hα_eq, H_add_one]
      exact Nat.le_trans (H_mono γ hy1_le) hT
  · -- Case 3: Limit `α = ρ + omegaPow δ` (`δ ≠ 0`):
    obtain ⟨ρ, δ, hδ_ne, hnorm, hα_eq⟩ := splitLast_limit hl_α
    have hρ_cases := prefix_zero_or_isLimit_of_normal_omegaPow hδ_ne hnorm
    rcases exponent_dichotomy_three hδ_ne with rfl | hδ2 | hδ3
    · -- Case 3a: `δ = 1` (`omegaPow 1 = omega`):
      have hom_eq : omegaPow 1 = omega := rfl
      rw [hom_eq] at hα_eq hnorm
      rcases hρ_cases with rfl | hρ_lim
      · rw [zero_add] at hα_eq
        obtain ⟨T, hT, hp⟩ := hasPlay_omega (by omega : 2 ≤ t)
        refine ⟨T, ?_, by rwa [hα_eq]⟩
        rw [hα_eq, H_omega_eq]
        have hy_le_t : y ≤ t := Nat.div_le_self t (8 * n)
        omega
      · have hρ_pos : 0 < ρ := pos_of_ne_zero (isLimit_iff.mp hρ_lim).1
        have hρ_lt : ρ < α := by rw [hα_eq]; exact lt_add_of_pos_right ρ (omegaPow_pos 1)
        let m := wormNorm ρ
        have hm1 : 1 ≤ m := wormNorm_pos_of_ne_zero (ne_of_gt hρ_pos)
        have hn_m : n = m + 3 := by
          dsimp only [n, m]
          rw [hα_eq]
          simpa [omegaMul_one] using wormNorm_add_omegaMul hρ_lim 1 hnorm
        let t' := 2 * t + 2 - m
        have ht'_bound : 8 * m ^ 2 + 1000 ≤ t' := by
          have hm_sq : m ^ 2 ≤ n ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            exact Nat.mul_le_mul (by omega) (by omega)
          dsimp only [t']; omega
        obtain ⟨T, hT, hp_ρ⟩ := hasPlay_hardy_bound ρ hρ_pos t' ht'_bound
        change H ρ (t' / (8 * m)) ≤ T at hT
        have h2y1_le : 2 * y + 1 ≤ t' / (8 * m) := by
          apply le_div_of_mul_le (by omega)
          have h1 : (2 * y + 1) * (8 * m) = 2 * (y * (8 * m)) + 8 * m := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          have h2 : y * (8 * (m + 3)) = y * (8 * m) + 24 * y := by
            rw [show 8 * (m + 3) = 8 * m + 24 by omega, Nat.mul_add, Nat.mul_comm y 24]
          rw [hn_m, h2] at hy_mul
          dsimp only [t']; omega
        refine ⟨T, ?_, by rw [hα_eq]; exact hasPlay_add_omega hρ_lim hnorm (by change m + 3 ≤ t; omega) hp_ρ⟩
        rw [hα_eq, H_add_normal ρ omega hnorm y, H_omega_eq]
        exact Nat.le_trans (H_mono ρ h2y1_le) hT
    · -- Case 3b: `δ = ofNat 2` (`omegaPow (ofNat 2)`):
      rw [hδ2] at hα_eq hnorm
      rcases hρ_cases with rfl | hρ_lim
      · rw [zero_add] at hα_eq
        have hn4 : n = 4 := by dsimp only [n]; rw [hα_eq, wormNorm_omegaSq]
        obtain ⟨T, hT, hp⟩ := hasPlay_omegaSq (by omega : 4 ≤ t)
        refine ⟨T, ?_, by rwa [hα_eq]⟩
        have hy1_le_k : y + 1 ≤ (t + 2) / 6 := by
          dsimp only [y]; rw [hn4]; omega
        have hpow_le : 2 ^ (y + 1) ≤ 2 ^ ((t + 2) / 6) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hy1_le_k
        have hy1_le_t2 : y + 1 ≤ t + 2 := by
          have := Nat.div_le_self t (8 * n); omega
        have hmul_le : 2 ^ (y + 1) * (y + 1) ≤ 2 ^ ((t + 2) / 6) * (t + 2) :=
          Nat.mul_le_mul hpow_le hy1_le_t2
        have hH_succ := H_omegaSq_succ y
        rw [hα_eq]
        omega
      · have hρ_ne : ρ ≠ 0 := (isLimit_iff.mp hρ_lim).1
        have hρ_pos : 0 < ρ := pos_of_ne_zero hρ_ne
        have hρ_lt : ρ < α := by rw [hα_eq]; exact lt_add_of_pos_right ρ (omegaPow_pos _)
        let m := wormNorm ρ
        have hm3 : 3 ≤ m := wormNorm_ge_three_of_normal_omegaSq hρ_ne hnorm
        have hn_m : n = m + 5 := by
          dsimp only [n, m]; rw [hα_eq, wormNorm_add_omegaSq hρ_lim hnorm]
        have hn8 : 8 ≤ n := by omega
        have h64y : 64 * y ≤ t := by
          have : 64 * y ≤ (8 * n) * y := Nat.mul_le_mul_right y (by omega)
          rw [Nat.mul_comm (8 * n) y] at this
          omega
        obtain ⟨t_next, ht_next, hstep_sq⟩ :=
          hasPlay_add_omegaSq (t := t) hρ_lim hnorm (by change m + 5 ≤ t; omega)
        let σ := t - (m + 5)
        let k := (σ + 6) / 6
        change m + 2 ^ k * (σ + 6) ≤ t_next at ht_next
        let d := t / 8
        have hd16 : 16 ≤ d := by dsimp only [d]; omega
        have hk_ge : (y + 1) + d ≤ k := by
          apply le_div_of_mul_le (by decide : 0 < 6)
          dsimp only [σ, d]; omega
        have hpow_split : 2 ^ (y + 1) * (128 * (d + 1) ^ 2) ≤ 2 ^ k := by
          have h1 : 2 ^ ((y + 1) + d) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
          rw [Nat.pow_add] at h1
          exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ (y + 1)) (pow2_ge_128_sq d hd16)) h1
        have h2k_le : 2 ^ k ≤ t_next := by
          have : 2 ^ k * 1 ≤ 2 ^ k * (σ + 6) := Nat.mul_le_mul_left (2 ^ k) (by omega)
          omega
        have hm_le_d : m ≤ d := by dsimp only [d]; omega
        have hy1_le_d1 : y + 1 ≤ d + 1 := by dsimp only [d]; omega
        have ht_next_bound : 8 * m ^ 2 + 1000 ≤ t_next := by
          have hm_sq : 8 * m ^ 2 + 1000 ≤ 128 * (d + 1) ^ 2 := by
            have hms : m ^ 2 ≤ (d + 1) ^ 2 := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              exact Nat.mul_le_mul (by omega) (by omega)
            have hd_sq : 16 * 16 ≤ (d + 1) ^ 2 := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              exact Nat.mul_le_mul (by omega) (by omega)
            omega
          have h1_pow : 1 ≤ 2 ^ (y + 1) := Nat.one_le_pow (y + 1) 2 (by decide)
          have : 1 * (128 * (d + 1) ^ 2) ≤ 2 ^ (y + 1) * (128 * (d + 1) ^ 2) :=
            Nat.mul_le_mul_right _ h1_pow
          omega
        obtain ⟨T, hT, hp_ρ⟩ := hasPlay_hardy_bound ρ hρ_pos t_next ht_next_bound
        change H ρ (t_next / (8 * m)) ≤ T at hT
        have hF2_le : F (ofNat 2) y ≤ t_next / (8 * m) := by
          apply le_div_of_mul_le (by omega)
          have hF2 := F_two_succ y
          have hF2_ub : F (ofNat 2) y ≤ 2 ^ (y + 1) * (d + 1) := by
            have := Nat.mul_le_mul_left (2 ^ (y + 1)) hy1_le_d1
            omega
          have h8m_ub : 8 * m ≤ 8 * (d + 1) := by omega
          have hprod : F (ofNat 2) y * (8 * m) ≤ (2 ^ (y + 1) * (d + 1)) * (8 * (d + 1)) :=
            Nat.mul_le_mul hF2_ub h8m_ub
          have hd2 : (d + 1) ^ 2 = (d + 1) * (d + 1) := by simp [Nat.pow_succ, Nat.pow_zero]
          have hrew : (2 ^ (y + 1) * (d + 1)) * (8 * (d + 1)) = 2 ^ (y + 1) * (8 * (d + 1) ^ 2) := by
            rw [hd2, Nat.mul_assoc (2 ^ (y + 1)), ← Nat.mul_assoc (d + 1) 8 (d + 1),
                Nat.mul_comm (d + 1) 8, Nat.mul_assoc 8]
          rw [hrew] at hprod
          have h8_128 : 2 ^ (y + 1) * (8 * (d + 1) ^ 2) ≤ 2 ^ (y + 1) * (128 * (d + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 128))
          omega
        refine ⟨T, ?_, by rw [hα_eq]; exact hstep_sq T hp_ρ⟩
        rw [hα_eq, H_add_normal ρ (omegaPow (ofNat 2)) hnorm y, H_omegaPow_eq_F]
        exact Nat.le_trans (H_mono ρ hF2_le) hT
    · -- Case 3c: `ofNat 3 ≤ δ`:
      obtain ⟨hlam'_lim, hlam'_norm2, hβ_lt_sum⟩ := case3c_step_props hnorm hδ3 hy1
      let lam' := fund α y
      have hlam'_eq : lam' = fund (ρ + omegaPow δ) y := by dsimp only [lam']; rw [hα_eq]
      rw [← hlam'_eq] at hlam'_lim hlam'_norm2 hβ_lt_sum
      rw [← hα_eq] at hβ_lt_sum
      have hlam'_pos : 0 < lam' := pos_of_ne_zero (isLimit_iff.mp hlam'_lim).1
      have hlam'_lt : lam' < α := fund_lt hα_ne y
      let m' := wormNorm lam'
      have hm'1 : 1 ≤ m' := wormNorm_pos_of_ne_zero (ne_of_gt hlam'_pos)
      have h4m'_le_t : 4 * m' ≤ t := by
        have hfund_norm : m' ≤ (y + 1) * n := wormNorm_fund_le hl_α y
        have hyn : 8 * (y * n) ≤ t := by
          have : y * (8 * n) = 8 * (y * n) := by rw [← Nat.mul_assoc, Nat.mul_comm y 8, Nat.mul_assoc]
          omega
        rw [Nat.add_mul, Nat.one_mul] at hfund_norm
        omega
      let t_ζ := (t + 1) - (m' + 1)
      have ht_ζ_eq : t_ζ = t - m' := by dsimp only [t_ζ]; omega
      obtain ⟨T_ζ, hT_ζ, hp_ζ⟩ := hasPlay_omegaSq (t := t_ζ) (by omega)
      let T_1 := T_ζ + m' + 1
      let k := (t_ζ + 2) / 6
      change 2 ^ k * (t_ζ + 2) ≤ T_ζ at hT_ζ
      let d := t / 8
      have hd16 : 16 ≤ d := by dsimp only [d]; omega
      have hd_le_k : d ≤ k := by
        apply le_div_of_mul_le (by decide : 0 < 6)
        dsimp only [d]; omega
      have h128_le_T1 : 128 * (d + 1) ^ 2 ≤ T_1 := by
        have h1 : 128 * (d + 1) ^ 2 ≤ 2 ^ d := pow2_ge_128_sq d hd16
        have h2 : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hd_le_k
        have h3 : 2 ^ k * 1 ≤ 2 ^ k * (t_ζ + 2) := Nat.mul_le_mul_left (2 ^ k) (by omega)
        dsimp only [T_1]; omega
      have hm'_le_2d1 : m' ≤ 2 * (d + 1) := by dsimp only [d]; omega
      have hy_le_d1 : y ≤ d + 1 := by
        have : y ≤ t / 8 := by
          dsimp only [y]
          have h1 : t / (8 * n) * (8 * 1) ≤ t / (8 * n) * (8 * n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 hn1)
          have h2 := Nat.div_mul_le_self t (8 * n)
          omega
        dsimp only [d]; omega
      have hT1_bound : 8 * m' ^ 2 + 1000 ≤ T_1 := by
        have hm'_sq : m' ^ 2 ≤ 4 * (d + 1) ^ 2 := by
          have : m' * m' ≤ (2 * (d + 1)) * (2 * (d + 1)) := Nat.mul_le_mul hm'_le_2d1 hm'_le_2d1
          have hrew : (2 * (d + 1)) * (2 * (d + 1)) = 4 * (d + 1) ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [← Nat.mul_assoc, Nat.mul_comm (2 * (d + 1)) 2, ← Nat.mul_assoc,
                show 2 * 2 = 4 from rfl, Nat.mul_assoc]
          rw [hrew] at this
          simpa [Nat.pow_succ, Nat.pow_zero] using this
        have hd_sq : 16 * 16 ≤ (d + 1) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul (by omega) (by omega)
        omega
      obtain ⟨T_end, hT_end, hp_lam'⟩ := hasPlay_hardy_bound lam' hlam'_pos T_1 hT1_bound
      change H lam' (T_1 / (8 * m')) ≤ T_end at hT_end
      have hy_le_T1 : y ≤ T_1 / (8 * m') := by
        apply le_div_of_mul_le (by omega)
        have hprod : y * (8 * m') ≤ (d + 1) * (16 * (d + 1)) :=
          Nat.mul_le_mul hy_le_d1 (by omega)
        have hrew : (d + 1) * (16 * (d + 1)) = 16 * (d + 1) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) 16, Nat.mul_assoc]
        rw [hrew] at hprod
        omega
      refine ⟨T_end, ?_, ?_⟩
      · rw [H_of_isLimit hl_α y]
        exact Nat.le_trans (H_mono lam' hy_le_T1) hT_end
      · apply HasPlay.step (by change n ≤ t; omega) hβ_lt_sum
        have hom_sq : omega ≤ omegaPow (ofNat 2) :=
          omegaPow_le_iff.mpr (ofNat_mono (by decide : 1 ≤ 2))
        have hβ_norm : wormNorm (lam' + omegaPow (ofNat 2)) ≤ t + 1 := by
          rw [wormNorm_add_omegaSq hlam'_lim hlam'_norm2]
          change m' + 5 ≤ t + 1; omega
        exact HasPlay.sum_limit hlam'_lim hlam'_norm2 hom_sq hβ_norm hp_ζ hp_lam'
termination_by α

/-! ## 4. Relational Padded Battles (`IsPaddedBattle`) & the `5L` Limit-Marker Theorem -/

/-- A finite sequence `W 0, ..., W D` is a valid padded battle of length `D` if:
    - for every `i < D`, `W i` splits into `(Y, z)` with `Y` stripped, and
      `W (i + 1) = cand Y m ++ replicate p 0` for some `m ≥ z + 1` and `p : Nat`;
    - at `i = D`, `isAllZero (W D) = true`. -/
def IsPaddedBattle (W : Nat → Worm) (D : Nat) : Prop :=
  (∀ i < D,
    let (Y, z) := splitTrailingZeros (W i)
    isStripped Y = true ∧
    ∃ m p : Nat, z + 1 ≤ m ∧ W (i + 1) = cand Y m ++ List.replicate p 0) ∧
  isAllZero (W D) = true

/-- Every infinite trajectory taking padded candidate steps on non-all-zero worms reaches
    an all-zero worm in finitely many steps (generalized Theorem 1 for `M_51 .. M_30`). -/
theorem padded_traj_terminates_aux : (α : E0) → ∀ (W : Nat → Worm),
    ord (splitTrailingZeros (W 0)).1 = α →
    (∀ i : Nat, isAllZero (W i) = false →
      let (Y, _z) := splitTrailingZeros (W i)
      ∃ m p : Nat, W (i + 1) = cand Y m ++ List.replicate p 0) →
    ∃ D : Nat, isAllZero (W D) = true ∧ ∀ i < D, isAllZero (W i) = false := by
  intro α
  refine WellFounded.induction wf_lt α (C := fun α => ∀ (W : Nat → Worm),
    ord (splitTrailingZeros (W 0)).1 = α →
    (∀ i : Nat, isAllZero (W i) = false →
      let (Y, _z) := splitTrailingZeros (W i)
      ∃ m p : Nat, W (i + 1) = cand Y m ++ List.replicate p 0) →
    ∃ D : Nat, isAllZero (W D) = true ∧ ∀ i < D, isAllZero (W i) = false) ?_
  intro α ih W hα hstep
  by_cases hall0 : isAllZero (W 0) = true
  · exact ⟨0, hall0, fun _ hi => nomatch hi⟩
  · simp only [Bool.not_eq_true] at hall0
    have hspec0 := splitTrailingZeros_spec (W 0)
    rcases hsp0 : splitTrailingZeros (W 0) with ⟨Y0, z0⟩
    simp only [hsp0] at hspec0 hα
    have hstrip0 : isStripped Y0 = true := by
      rcases hspec0.2 with ⟨_, hall', _⟩ | ⟨hs, _⟩
      · rw [hall0] at hall'; cases hall'
      · exact hs
    have hstep0 := hstep 0 hall0
    simp only [hsp0] at hstep0
    obtain ⟨m0, p0, hW1⟩ := hstep0
    have hlt_ord : ord (splitTrailingZeros (W 1)).1 < α := by
      rw [← hα, hW1]
      exact ord_stripped_cand_lt hstrip0 m0 p0
    obtain ⟨D', hD'_end, hD'_pre⟩ :=
      ih _ hlt_ord (fun j => W (j + 1)) rfl (fun j hj => hstep (j + 1) hj)
    refine ⟨D' + 1, hD'_end, ?_⟩
    intro i hi
    cases i with
    | zero => exact hall0
    | succ j => exact hD'_pre j (Nat.lt_of_succ_lt_succ hi)

theorem padded_traj_battle_terminates (W : Nat → Worm)
    (hstep : ∀ i : Nat, isAllZero (W i) = false →
      let (Y, z) := splitTrailingZeros (W i)
      ∃ m p : Nat, z + 1 ≤ m ∧ W (i + 1) = cand Y m ++ List.replicate p 0) :
    ∃ D : Nat, IsPaddedBattle W D := by
  obtain ⟨D, hend, hpre⟩ := padded_traj_terminates_aux _ W rfl (fun i hi => by
    have h := hstep i hi
    rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
    simp only [hsp] at h ⊢
    obtain ⟨m, p, _, heq⟩ := h
    exact ⟨m, p, heq⟩)
  refine ⟨D, ?_, hend⟩
  intro i hi
  have hall_f : isAllZero (W i) = false := hpre i hi
  have hspec := splitTrailingZeros_spec (W i)
  have hst := hstep i hall_f
  rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
  simp only [hsp] at hspec hst ⊢
  have hstrip : isStripped Y = true := by
    rcases hspec.2 with ⟨_, hall', _⟩ | ⟨hs, _⟩
    · rw [hall_f] at hall'; cases hall'
    · exact hs
  exact ⟨hstrip, hst⟩

/-- In any padded battle, `wormSize` grows by `≥ 1` at every step, bounding `D` and all intermediate sizes by `(W D).length`. -/
theorem IsPaddedBattle.wormSize_step_gt {W : Nat → Worm} {D i : Nat}
    (hb : IsPaddedBattle W D) (hi : i < D) :
    wormSize (W i) + 1 ≤ wormSize (W (i + 1)) := by
  have hspec := splitTrailingZeros_spec (W i)
  have hstep := hb.1 i hi
  rcases hsp : splitTrailingZeros (W i) with ⟨Y, z⟩
  simp only [hsp] at hspec hstep
  obtain ⟨hstrip, m, p, hm, hW1⟩ := hstep
  have hsz0 : wormSize (W i) = wormSize Y + z := by
    conv => lhs; rw [hspec.1]
    rw [wormSize_append, wormSize_replicate_zero]
  rw [hW1, wormSize_append, wormSize_cand hstrip m, wormSize_replicate_zero, hsz0]
  omega

theorem IsPaddedBattle.wormSize_mono_dist {W : Nat → Worm} {D : Nat}
    (hb : IsPaddedBattle W D) :
    ∀ {a b : Nat}, a ≤ b → b ≤ D → wormSize (W a) + (b - a) ≤ wormSize (W b) := by
  intro a b hab hbD
  induction hab with
  | refl => simp
  | @step c hac ih =>
    have hc_lt : c < D := by omega
    have h1 := ih (by omega)
    have h2 := hb.wormSize_step_gt hc_lt
    change wormSize (W a) + (c + 1 - a) ≤ wormSize (W (c + 1))
    omega

theorem IsPaddedBattle.end_wormSize {W : Nat → Worm} {D : Nat}
    (hb : IsPaddedBattle W D) : wormSize (W D) = (W D).length := by
  have hrep := (isAllZero_iff_replicate (W D)).mp hb.2
  conv => lhs; rw [hrep]
  exact wormSize_replicate_zero (W D).length

theorem IsPaddedBattle.bounds_by_end {W : Nat → Worm} {D : Nat}
    (hb : IsPaddedBattle W D) :
    wormSize (W 0) + D ≤ (W D).length ∧ ∀ i ≤ D, wormSize (W i) ≤ (W D).length := by
  refine ⟨?_, ?_⟩
  · have h := hb.wormSize_mono_dist (Nat.zero_le D) (Nat.le_refl D)
    rw [hb.end_wormSize, Nat.sub_zero] at h
    exact h
  · intro i hi
    have h := hb.wormSize_mono_dist hi (Nat.le_refl D)
    rw [hb.end_wormSize] at h
    omega

/-! ### The `5L` Limit-Marker Lower Bound on `IsPaddedBattle` -/

theorem omegaSqMul_tau_lt {s : Nat} :
    omegaSqMul (tau (s + 2)) < tau (s + 4) := by
  -- `tau (s + 2) = omegaPow (tau (s + 1))`, so `omegaSqMul (tau (s + 2)) = omegaPow (ofNat 2 + tau (s + 1))`!
  have hval : omegaSqMul (tau (s + 2)) = omegaPow (ofNat 2 + tau (s + 1)) := by
    apply Subtype.ext
    rfl
  rw [hval, tau_succ (s + 3)]
  apply omegaPow_strictMono
  rw [tau_succ (s + 2)]
  apply add_lt_omegaPow
  · exact lt_of_lt_of_le (ofNat_lt_omega 2) (tau_mono (by omega : 2 ≤ s + 3))
  · exact tau_strictMono (by omega : s + 1 < s + 3)

/-- **`5L` Limit-Marker Theorem (`paddedBattle_ge_hardy_tau`)**:
    For any `j : Nat`, if `40 * (j + 1)^2 + 5012 ≤ k`, then EVERY padded battle starting at
    `[k] ++ replicate p0 0` terminates with zero-run length `ζ > 5 * H (tau (j + 1)) (j + 1)`. -/
theorem paddedBattle_ge_hardy_tau {j k p0 D : Nat} {W : Nat → Worm}
    (hk : 40 * (j + 1) ^ 2 + 5012 ≤ k)
    (hW0 : W 0 = [k] ++ List.replicate p0 0)
    (hb : IsPaddedBattle W D) :
    5 * H (tau (j + 1)) (j + 1) < (W D).length := by
  let t := 8 * (j + 1) ^ 2 + 1000
  have h5t : 5 * t + 12 ≤ k := by
    have heq : 5 * t + 12 = 40 * (j + 1) ^ 2 + 5012 := by
      dsimp only [t]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    rwa [heq]
  have hτ_pos : 0 < tau (j + 1) := omegaPow_pos (tau j)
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
  let L := T - t
  have hL_pos : 1 ≤ L := by omega
  obtain ⟨δ, hδ0, hδL, hδ_step⟩ := hasPlay_to_seq hp
  --Strictly decreasing δ for `a < b ≤ L`:
  have hδ_pos : ∀ i < L, δ i ≠ 0 := by
    intro i hi
    have hlt_end : ∀ d : Nat, i + d ≤ L → δ (i + d) ≤ δ i := by
      intro d; induction d with
      | zero => intro _; exact le_refl _
      | succ d ihd =>
        intro hle
        exact le_trans (le_of_lt (hδ_step (i + d) (by omega)).1) (ihd (by omega))
    have hlt1 : δ (i + 1) < δ i := (hδ_step i hi).1
    have hleL : δ L ≤ δ (i + 1) := by
      have := hlt_end (L - (i + 1)) (by omega)
      have heq_idx : i + 1 + (L - (i + 1)) = L := by omega
      -- Wait: apply `hlt_end` from `i + 1`!
      clear hlt_end
      suffices hgen : ∀ a b, a ≤ b → b ≤ L → δ b ≤ δ a from hgen (i + 1) L (by omega) (Nat.le_refl L)
      intro a b hab
      induction hab with
      | refl => intro _; exact le_refl _
      | @step c _ ihc =>
        intro hcL
        exact le_trans (le_of_lt (hδ_step c (by omega)).1) (ihc (by omega))
    rw [hδL] at hleL
    exact ne_of_gt (lt_of_le_of_lt hleL hlt1)
  let marker (m : Nat) : E0 := omegaSqMul (δ (m / 5)) + omegaMul (4 - m % 5)
  have hmarker_lim : ∀ m < 5 * L, (marker m).isLimit = true := by
    intro m hm
    exact omegaSqMul_add_omegaMul_isLimit (hδ_pos (m / 5) (by omega)) _
  have hmarker_norm : ∀ m < 5 * L, wormNorm (marker m) ≤ (5 * t + 12) + m := by
    intro m hm
    have hi : m / 5 < L := by omega
    have h1 := wormNorm_omegaSqMul_add_omegaMul_le (hδ_pos (m / 5) hi) (s := 4 - m % 5) (by omega)
    have h2 := (hδ_step (m / 5) hi).2
    dsimp only [marker]
    omega
  have hmarker_dec : ∀ m, m + 1 < 5 * L → marker (m + 1) < marker m := by
    intro m hm1
    dsimp only [marker]
    by_cases hr4 : m % 5 = 4
    · have hq : (m + 1) / 5 = m / 5 + 1 := by omega
      have hr : (m + 1) % 5 = 0 := by omega
      rw [hq, hr]
      have hlt_δ : δ (m / 5 + 1) < δ (m / 5) := (hδ_step (m / 5) (by omega)).1
      exact lt_of_lt_of_le (omegaSqMul_add_omegaMul_lt hlt_δ 4) (le_add_right _ _)
    · have hq : (m + 1) / 5 = m / 5 := by omega
      have hr_lt : 4 - (m + 1) % 5 < 4 - m % 5 := by omega
      rw [hq]
      exact add_lt_add_left (omegaMul_strictMono hr_lt) _
  -- Initial marker bound `marker 0 < o [k]`:
  have hmarker0_lt : marker 0 < o [k] := by
    dsimp only [marker]
    have h0div : 0 / 5 = 0 := rfl
    have h0mod : 4 - 0 % 5 = 4 := rfl
    rw [h0div, h0mod, hδ0, o_singleton k]
    have h1 : omegaSqMul (tau (j + 1)) + omegaMul 4 < omegaSqMul (tau (j + 2)) :=
      omegaSqMul_add_omegaMul_lt (tau_strictMono_step (j + 1)) 4
    have h2 : omegaSqMul (tau (j + 2)) < tau (j + 4) := omegaSqMul_tau_lt
    have h3 : tau (j + 4) ≤ tau (k + 1) := by
      apply tau_mono
      have : j + 1 ≤ (j + 1) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.le_mul_of_pos_right (j + 1) (Nat.succ_pos j)
      omega
    exact lt_of_lt_of_le (lt_trans h1 h2) h3
  -- Main battle induction up to `5 * L`:
  have hinv : ∀ m ≤ 5 * L,
      m ≤ D ∧ isNF (W m) = true ∧ (k + 1) + m ≤ wormSize (W m) ∧
      (m < 5 * L → marker m < o (splitTrailingZeros (W m)).1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hstrip_k : isStripped [k] = true := by
        rw [isStripped_iff]; exact ⟨cons_ne_nil_worm k [], by simp; omega⟩
      refine ⟨Nat.zero_le D, ?_, ?_, ?_⟩
      · rw [hW0]; exact isNF_append_replicate_zero (isNF_singleton k) p0
      · rw [hW0, wormSize_append, wormSize_singleton, wormSize_replicate_zero]; omega
      · intro _
        rw [hW0, splitTrailingZeros_stripped hstrip_k]
        exact hmarker0_lt
    | succ m ihm =>
      intro hm1_le
      have hm_lt : m < 5 * L := by omega
      obtain ⟨hm_le_D, hnf_m, hsz_m, hmark_m⟩ := ihm (by omega)
      have hlt_o_m : marker m < o (splitTrailingZeros (W m)).1 := hmark_m hm_lt
      have hm_lt_D : m < D := by
        rcases Nat.lt_or_eq_of_le hm_le_D with hlt | rfl
        · exact hlt
        · have hrep := (isAllZero_iff_replicate (W m)).mp hb.2
          rw [hrep, splitTrailingZeros_allZero, o_nil] at hlt_o_m
          have hpos : 0 < marker m := pos_of_ne_zero (isLimit_iff.mp (hmarker_lim m hm_lt)).1
          exact absurd (lt_trans hpos hlt_o_m) (lt_irrefl 0)
      have hstep_m := hb.1 m hm_lt_D
      have hspec_m := splitTrailingZeros_spec (W m)
      rcases hsp_m : splitTrailingZeros (W m) with ⟨Ym, zm⟩
      simp only [hsp_m] at hstep_m hspec_m hlt_o_m
      obtain ⟨hstrip_Ym, mc, pc, hmc, hWm1⟩ := hstep_m
      have hYm_nf : isNF Ym = true := by
        have := isNF_stripped hnf_m; rwa [hsp_m] at this
      have hnf_m1 : isNF (W (m + 1)) = true := by
        rw [hWm1]; exact isNF_append_replicate_zero (isNF_cand hYm_nf hstrip_Ym mc) pc
      have hsz_m1 : (k + 1) + (m + 1) ≤ wormSize (W (m + 1)) := by
        have := hb.wormSize_step_gt hm_lt_D; omega
      refine ⟨hm_lt_D, hnf_m1, hsz_m1, ?_⟩
      intro hm1_lt
      -- Apply Proposition 6.12 (`cand_size_greedy`)!
      have hsz_Wm : wormSize (W m) = wormSize Ym + zm := by
        conv => lhs; rw [hspec_m.1]
        rw [wormSize_append, wormSize_replicate_zero]
      have hnorm_budget : wormNorm (marker m) ≤ wormSize Ym + mc := by
        have hn := hmarker_norm m hm_lt
        omega
      have hgreedy : marker m ≤ o (cand Ym mc) :=
        cand_size_greedy hYm_nf hstrip_Ym mc hlt_o_m hnorm_budget
      rw [hWm1, splitTrailingZeros_append_replicate]
      dsimp only
      let Ynext := (splitTrailingZeros (cand Ym mc)).1
      let q := (splitTrailingZeros (cand Ym mc)).2
      have hcand_eq : cand Ym mc = Ynext ++ List.replicate q 0 :=
        (splitTrailingZeros_spec (cand Ym mc)).1
      have ho_cand : o (cand Ym mc) = o Ynext + ofNat q := by
        conv => lhs; rw [hcand_eq]
        exact o_append_replicate_zero Ynext q
      rw [ho_cand] at hgreedy
      have hmark_le_Ynext : marker m ≤ o Ynext := by
        rcases lt_or_ge (o Ynext) (marker m) with hbad | hok
        · have := add_ofNat_lt_of_isLimit (hmarker_lim m hm_lt) hbad q
          exact absurd this (not_lt_iff_le.mpr hgreedy)
        · exact hok
      exact lt_of_lt_of_le (hmarker_dec m hm1_lt) hmark_le_Ynext
  obtain ⟨h5L_le_D, _, hsz_5L, _⟩ := hinv (5 * L) (Nat.le_refl _)
  have h5L_le_end : wormSize (W (5 * L)) ≤ (W D).length := hb.bounds_by_end.2 (5 * L) h5L_le_D
  have hT_eq : t + L = T := by dsimp only [L]; omega
  omega

/-! ## 5. Polynomial-Argument Domination over `F α` (`paddedBattle_dominates_F` & `LEMMA G`) -/

def pickJAux (k : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if 40 * (j + 2) ^ 2 + 5012 ≤ k then j + 1 else pickJAux k j

def pickJ (k : Nat) : Nat := pickJAux k k

theorem pickJAux_spec (k : Nat) (hk : 5052 ≤ k) :
    (n : Nat) →
    40 * (pickJAux k n + 1) ^ 2 + 5012 ≤ k ∧
    (40 * (n + 2) ^ 2 + 5012 > k → k < 40 * (pickJAux k n + 2) ^ 2 + 5012) ∧
    ∀ j ≤ n, 40 * (j + 1) ^ 2 + 5012 ≤ k → j ≤ pickJAux k n
  | 0 => ⟨by dsimp only [pickJAux]; exact hk, fun h => h, fun j hj _ => by omega⟩
  | n + 1 => by
    obtain ⟨ih_lo, ih_hi, ih_ge⟩ := pickJAux_spec k hk n
    dsimp only [pickJAux]
    by_cases h : 40 * (n + 2) ^ 2 + 5012 ≤ k
    · rw [if_pos h]
      exact ⟨h, fun hup => hup, fun j hj _ => hj⟩
    · rw [if_neg h]
      refine ⟨ih_lo, fun _ => ih_hi (by omega), ?_⟩
      intro j hj hjk
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact absurd hjk h
      · exact ih_ge j (by omega) hjk

theorem pickJ_spec {k : Nat} (hk : 5052 ≤ k) :
    40 * (pickJ k + 1) ^ 2 + 5012 ≤ k ∧
    k < 40 * (pickJ k + 2) ^ 2 + 5012 ∧
    (∀ j : Nat, 40 * (j + 1) ^ 2 + 5012 ≤ k → j ≤ pickJ k) := by
  have htop : k < 40 * (k + 2) ^ 2 + 5012 := by
    have hk2 : k + 2 ≤ (k + 2) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_mul_of_pos_right (k + 2) (by omega)
    have h1 : k < 40 * (k + 2) := by omega
    have h2 : 40 * (k + 2) ≤ 40 * (k + 2) ^ 2 := Nat.mul_le_mul_left 40 hk2
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right _ 5012))
  obtain ⟨h1, h2, h3⟩ := pickJAux_spec k hk k
  refine ⟨h1, h2 htop, ?_⟩
  intro j hjk
  have hj_le_k : j ≤ k := by
    have : j + 1 ≤ (j + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_mul_of_pos_right (j + 1) (Nat.succ_pos j)
    omega
  exact h3 j hj_le_k hjk

theorem H_tau_double_le {m j : Nat} (hm1 : 1 ≤ m) (hmj : m ≤ j) (_hj1 : 1 ≤ j) :
    H (tau m) (H (tau m) (j + 1)) ≤ H (tau (j + 1)) (j + 1) := by
  obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le hm1
  have hm_eq : 1 + m0 = m0 + 1 := by omega
  rw [hm_eq] at hmj ⊢
  have hnorm_sum : IsNormalAdd (tau (m0 + 1)) (tau (m0 + 1)) :=
    repeatOmega_isCNF (tau m0).val (tau m0).property 2
  have hlt_tau : tau (m0 + 1) + tau (m0 + 1) < tau (j + 1) := by
    have hlt_next : tau (m0 + 1) + tau (m0 + 1) < tau (m0 + 2) := by
      rw [tau_succ (m0 + 1)]
      exact add_lt_omegaPow (tau_strictMono_step (m0 + 1)) (tau_strictMono_step (m0 + 1))
    exact lt_of_lt_of_le hlt_next (tau_mono (by omega : m0 + 2 ≤ j + 1))
  have hnorm_two : norm (tau (m0 + 1) + tau (m0 + 1)) ≤ 2 := by
    change rawNorm (tau (m0 + 1) + tau (m0 + 1)).val ≤ 2
    rw [normalAdd_val hnorm_sum]
    change rawNorm (.cons (tau m0).val (.cons (tau m0).val .zero)) ≤ 2
    rw [rawNorm.eq_2]
    have hc : countRun (tau m0).val (.cons (tau m0).val .zero) = (1, .zero) := by
      simp [countRun]
    rw [hc, rawNorm_zero]
    have hnt : rawNorm (tau m0).val ≤ 1 := norm_tau m0
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 2, Nat.le_trans hnt (by decide)⟩, Nat.zero_le 2⟩
  rw [← H_add_normal _ _ hnorm_sum]
  exact H_le_of_lt_of_norm_le hlt_tau (by omega : norm (tau (m0 + 1) + tau (m0 + 1)) ≤ j + 1)

theorem F_three_le_H_tau {m x : Nat} (hm4 : 4 ≤ m) (hx3 : 3 ≤ x) :
    F (ofNat 3) x ≤ H (tau m) x := by
  have hlt : omegaPow (ofNat 3) < tau m := by
    have h1 : omegaPow (ofNat 3) < tau 3 := by
      rw [tau_succ 2]
      exact omegaPow_strictMono (ofNat_lt_omega 3)
    exact lt_of_lt_of_le h1 (tau_mono (by omega : 3 ≤ m))
  have hnorm3 : norm (omegaPow (ofNat 3)) ≤ 3 := by
    change rawNorm (.cons (ofNat 3).val .zero) ≤ 3
    rw [rawNorm.eq_2]
    have hc : countRun (ofNat 3).val .zero = (0, .zero) := rfl
    rw [hc, rawNorm_zero]
    have hn3 : rawNorm (ofNat 3).val = 3 := norm_ofNat 3
    rw [hn3]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by decide, Nat.le_refl 3⟩, Nat.zero_le 3⟩
  rw [← H_omegaPow_eq_F]
  exact H_le_of_lt_of_norm_le hlt (Nat.le_trans hnorm3 hx3)

theorem le_two_pow_self : (r : Nat) → r ≤ 2 ^ r
  | 0 => by decide
  | r + 1 => by
    have ih := le_two_pow_self r
    have hpos := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ]
    omega

/-- **Master Single-Battle `F_α` Domination (`paddedBattle_dominates_F`)**:
    For every `α : E0` and polynomial `(C, d)`, there exists `K0` such that for all `k ≥ K0`,
    all `p0 : Nat`, and all padded battles `IsPaddedBattle W D` starting at `[k] ++ replicate p0 0`,
    `F α (C * (k + 10) ^ d + C) < (W D).length`. -/
theorem paddedBattle_dominates_F (α : E0) (C d : Nat) :
    ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → ∀ p0 D : Nat, ∀ W : Nat → Worm,
      W 0 = [k] ++ List.replicate p0 0 → IsPaddedBattle W D →
      F α (C * (k + 10) ^ d + C) < (W D).length := by
  obtain ⟨s0, hs0⟩ := exists_lt_tau (omegaPow α)
  let m := Nat.max s0 4
  have hm4 : 4 ≤ m := Nat.le_max_right s0 4
  have hωα_lt_m : omegaPow α < tau m :=
    lt_of_lt_of_le hs0 (tau_mono (Nat.le_max_left s0 4))
  let C_big := C + norm (omegaPow α) + 2
  let r := 3 * d + 2
  let J0 := Nat.max m (Nat.max 256 (Nat.max C_big r))
  let K0 := 40 * (J0 + 1) ^ 2 + 5052
  refine ⟨K0, ?_⟩
  intro k hk p0 D W hW0 hb
  have hk_5052 : 5052 ≤ k := by dsimp only [K0] at hk; omega
  obtain ⟨hj_lo, hj_hi, hj_ge⟩ := pickJ_spec hk_5052
  let j := pickJ k
  change 40 * (j + 1) ^ 2 + 5012 ≤ k at hj_lo
  change k < 40 * (j + 2) ^ 2 + 5012 at hj_hi
  have hJ0_le_j : J0 ≤ j := hj_ge J0 (by dsimp only [K0] at hk; omega)
  have hm_le_j : m ≤ j := Nat.le_trans (Nat.le_max_left m _) hJ0_le_j
  have h256 : 256 ≤ j + 1 := by
    have : 256 ≤ J0 := Nat.le_trans (Nat.le_max_left 256 _) (Nat.le_max_right m _)
    omega
  have hC_le : C_big ≤ j + 1 := by
    have : C_big ≤ J0 := Nat.le_trans (Nat.le_max_left C_big r)
      (Nat.le_trans (Nat.le_max_right 256 _) (Nat.le_max_right m _))
    omega
  have hr_le : r ≤ j + 2 := by
    have : r ≤ J0 := Nat.le_trans (Nat.le_max_right C_big r)
      (Nat.le_trans (Nat.le_max_right 256 _) (Nat.le_max_right m _))
    omega
  -- Show `k + 10 ≤ (j + 1) ^ 3`:
  have hk10_le_cube : k + 10 ≤ (j + 1) ^ 3 := by
    have hj2_sq : (j + 2) ^ 2 ≤ 4 * (j + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      omega
    have hj1_sq_ge : 256 * 256 ≤ (j + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul h256 h256
    have h256_sq : k + 10 ≤ 256 * (j + 1) ^ 2 := by
      have h1 : 40 * (j + 2) ^ 2 ≤ 160 * (j + 1) ^ 2 := by
        have := Nat.mul_le_mul_left 40 hj2_sq
        rwa [← Nat.mul_assoc] at this
      have h2 : 5022 ≤ 96 * (j + 1) ^ 2 :=
        Nat.le_trans (by decide : 5022 ≤ 96 * (256 * 256)) (Nat.mul_le_mul_left 96 hj1_sq_ge)
      have h3 : k + 10 ≤ 40 * (j + 2) ^ 2 + 5022 := by
        have := Nat.add_le_add_right (Nat.le_of_lt hj_hi) 10
        rwa [Nat.add_assoc] at this
      have h4 : 160 * (j + 1) ^ 2 + 96 * (j + 1) ^ 2 = 256 * (j + 1) ^ 2 := by
        rw [← Nat.add_mul]
      rw [← h4]
      exact Nat.le_trans h3 (Nat.add_le_add h1 h2)
    have hcube : (j + 1) ^ 3 = (j + 1) * (j + 1) ^ 2 := by
      rw [show 3 = 2 + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
    rw [hcube]
    exact Nat.le_trans h256_sq (Nat.mul_le_mul_right ((j + 1) ^ 2) h256)
  -- Bound `M_arg := C * (k + 10) ^ d + C + norm (omegaPow α) + 1 ≤ (j + 1) ^ r`:
  let M_arg := C * (k + 10) ^ d + C + norm (omegaPow α) + 1
  have hM_le_pow : M_arg ≤ (j + 1) ^ r := by
    have hpow_n : ∀ n : Nat, (k + 10) ^ n ≤ ((j + 1) ^ 3) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n' ihn => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihn hk10_le_cube
    have hkd : (k + 10) ^ d ≤ (j + 1) ^ (3 * d) := by
      simpa [Nat.pow_mul] using hpow_n d
    have h1 : C * (k + 10) ^ d ≤ (j + 1) * (j + 1) ^ (3 * d) := by
      have hc1 : C ≤ j + 1 := by dsimp only [C_big] at hC_le; omega
      exact Nat.mul_le_mul hc1 hkd
    have h2 : C + norm (omegaPow α) + 1 ≤ (j + 1) * (j + 1) ^ (3 * d) := by
      have hc2 : C + norm (omegaPow α) + 1 ≤ j + 1 := by dsimp only [C_big] at hC_le; omega
      have hpos : 1 ≤ (j + 1) ^ (3 * d) := Nat.one_le_pow (3 * d) (j + 1) (by omega)
      exact Nat.le_trans hc2 (Nat.le_mul_of_pos_right (j + 1) hpos)
    have hsum : M_arg ≤ 2 * ((j + 1) * (j + 1) ^ (3 * d)) := by
      dsimp only [M_arg]; omega
    have hrew : (j + 1) ^ (3 * d + 2) = (j + 1) * ((j + 1) * (j + 1) ^ (3 * d)) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ (j + 1)]
      congr 1; exact Nat.mul_comm _ _
    dsimp only [r]
    rw [hrew]
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by omega : 2 ≤ j + 1))
  have hpow_le_2pow : (j + 1) ^ r ≤ (j + 1) ^ (2 ^ r) :=
    Nat.pow_le_pow_right (by omega : 0 < j + 1) (le_two_pow_self r)
  have hF3_ge : (j + 1) ^ (2 ^ r) ≤ F (ofNat 3) (j + 1) :=
    F_three_ge_pow (by omega : 2 ≤ j + 1) hr_le
  have hHm_ge : F (ofNat 3) (j + 1) ≤ H (tau m) (j + 1) :=
    F_three_le_H_tau hm4 (by omega : 3 ≤ j + 1)
  have hM_le_Hm : M_arg ≤ H (tau m) (j + 1) :=
    Nat.le_trans hM_le_pow (Nat.le_trans hpow_le_2pow (Nat.le_trans hF3_ge hHm_ge))
  have hF_le_Htau : F α (C * (k + 10) ^ d + C) ≤ H (tau (j + 1)) (j + 1) := by
    have hstep1 : F α (C * (k + 10) ^ d + C) ≤ F α M_arg :=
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
  have hbattle := paddedBattle_ge_hardy_tau hj_lo hW0 hb
  omega

/-! ### Specialization to Deterministic `wormRun` (`battlePhi_dominates_F` & `worm_growth_dominates_F`) -/

theorem wormRun_isPaddedBattle {base stride : Nat} (restartAdd : Nat)
    (hbase : 1 ≤ base) (hstride : 1 ≤ stride) (X : Worm) :
    IsPaddedBattle (wormRun base stride restartAdd X) (battleLen base stride X) ∧
    (wormRun base stride restartAdd X (battleLen base stride X)).length = battlePhi base stride X := by
  have hspec := battleLen_and_Phi_spec base stride restartAdd X
  dsimp only at hspec
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    have hpre := hspec.1 i hi
    let Wi := wormRun base stride restartAdd X i
    have hsp_spec := splitTrailingZeros_spec Wi
    rcases hsp : splitTrailingZeros Wi with ⟨Y, z⟩
    simp only [hsp] at hsp_spec ⊢
    have hstrip : isStripped Y = true := by
      rcases hsp_spec.2 with ⟨_, hall, _⟩ | ⟨hs, _⟩
      · rw [hpre.2] at hall; cases hall
      · exact hs
    have hemp : Y.isEmpty = false := by
      cases Y with
      | nil => simp [isStripped] at hstrip
      | cons _ _ => rfl
    refine ⟨hstrip, stride * z + base, 0, ?_, ?_⟩
    · have := Nat.mul_le_mul_right z hstride; omega
    · simp only [List.replicate_zero, List.append_nil]
      change (wormStep base stride restartAdd Wi).2 = _
      simp [wormStep, hsp, hemp]
  · rw [hspec.2.1, isAllZero_iff_replicate, List.length_replicate]
  · rw [hspec.2.1, List.length_replicate]

/-- Corollary (Deterministic `LEMMA G`): `battlePhi base stride [k]` dominates every `F α` at polynomial arguments. -/
theorem battlePhi_dominates_F {base stride : Nat} (hbase : 1 ≤ base) (hstride : 1 ≤ stride)
    (α : E0) (C d : Nat) :
    ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k →
      F α (C * (k + 10) ^ d + C) < battlePhi base stride [k] := by
  obtain ⟨K0, hK0⟩ := paddedBattle_dominates_F α C d
  refine ⟨K0, ?_⟩
  intro k hk
  obtain ⟨hb, hlen⟩ := wormRun_isPaddedBattle 1 hbase hstride [k]
  rw [← hlen]
  exact hK0 k hk 0 (battleLen base stride [k]) (wormRun base stride 1 [k]) (by simp [wormRun]) hb

theorem beepZeroLen_succ_eq {base stride restartAdd : Nat} (X0 : Worm) (b : Nat) :
    beepZeroLen base stride restartAdd X0 (b + 1) =
    battlePhi base stride [beepZeroLen base stride restartAdd X0 b + restartAdd] := by
  have hspec_b := beepStepIdx_spec base stride restartAdd X0 b
  let sb := beepStepIdx base stride restartAdd X0 b
  let ζb := beepZeroLen base stride restartAdd X0 b
  have hrun_sb1 : wormRun base stride restartAdd X0 (sb + 1) = [ζb + restartAdd] := hspec_b.2.2.1
  let L := battleLen base stride [ζb + restartAdd]
  have hsb_next : beepStepIdx base stride restartAdd X0 (b + 1) = sb + 1 + L := by
    simp [beepStepIdx, sb, hrun_sb1, L]
  unfold beepZeroLen
  rw [hsb_next, ← wormRun_add base stride restartAdd X0 (sb + 1) L, hrun_sb1]
  have hphi := (battleLen_and_Phi_spec base stride restartAdd [ζb + restartAdd]).2.1
  rw [hphi, List.length_replicate]
  rfl

/-- Strict monotonicity of beep zero-run lengths `ζ_b < ζ_{b+1}` when `1 ≤ base, 1 ≤ stride, 1 ≤ restartAdd`. -/
theorem beepZeroLen_strictMono_step {base stride restartAdd : Nat}
    (hbase : 1 ≤ base) (hstride : 1 ≤ stride) (hrestart : 1 ≤ restartAdd)
    (X0 : Worm) (b : Nat) :
    beepZeroLen base stride restartAdd X0 b < beepZeroLen base stride restartAdd X0 (b + 1) := by
  rw [beepZeroLen_succ_eq]
  let k := beepZeroLen base stride restartAdd X0 b + restartAdd
  obtain ⟨hb, hlen⟩ := wormRun_isPaddedBattle restartAdd hbase hstride [k]
  have hsz := hb.bounds_by_end.1
  rw [hlen] at hsz
  simp only [wormRun, wormSize_singleton] at hsz
  dsimp only [k] at hsz
  omega

theorem beepZeroLen_ge_idx {base stride restartAdd : Nat}
    (hbase : 1 ≤ base) (hstride : 1 ≤ stride) (hrestart : 1 ≤ restartAdd)
    (X0 : Worm) : (b : Nat) → b ≤ beepZeroLen base stride restartAdd X0 b
  | 0 => Nat.zero_le _
  | b + 1 =>
    Nat.lt_of_le_of_lt (beepZeroLen_ge_idx hbase hstride hrestart X0 b)
      (beepZeroLen_strictMono_step hbase hstride hrestart X0 b)

/-- **Master Worm Growth Theorem (`worm_growth_dominates_F`)**:
    For any `1 ≤ base`, `1 ≤ stride`, `1 ≤ restartAdd`, starting worm `X0`, ordinal `α < ε₀`,
    and polynomial `(C, d)`, all sufficiently late beeps satisfy
    `F α (C * (ζ_b + b + 10) ^ d + C) < ζ_{b + 1}`. -/
theorem worm_growth_dominates_F {base stride restartAdd : Nat}
    (hbase : 1 ≤ base) (hstride : 1 ≤ stride) (hrestart : 1 ≤ restartAdd)
    (X0 : Worm) (α : E0) (C d : Nat) :
    ∃ B0 : Nat, ∀ b : Nat, B0 ≤ b →
      F α (C * (beepZeroLen base stride restartAdd X0 b + b + 10) ^ d + C) <
      beepZeroLen base stride restartAdd X0 (b + 1) := by
  -- Notice `ζ_b + b + 10 ≤ 2 * (k + 10)` where `k = ζ_b + restartAdd ≥ ζ_b + 1`!
  let C' := C * 2 ^ d + C
  obtain ⟨K0, hK0⟩ := battlePhi_dominates_F hbase hstride α C' d
  refine ⟨K0, ?_⟩
  intro b hb
  let ζb := beepZeroLen base stride restartAdd X0 b
  let k := ζb + restartAdd
  have hb_le_ζb : b ≤ ζb := beepZeroLen_ge_idx hbase hstride hrestart X0 b
  have hk_ge_K0 : K0 ≤ k := by dsimp only [k]; omega
  have harg_le : C * (ζb + b + 10) ^ d + C ≤ C' * (k + 10) ^ d + C' := by
    have hbase_le : ζb + b + 10 ≤ 2 * (k + 10) := by dsimp only [k]; omega
    have hpow_le : (ζb + b + 10) ^ d ≤ (2 * (k + 10)) ^ d := by
      clear hK0 hb_le_ζb hk_ge_K0
      induction d with
      | zero => simp
      | succ d' ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hbase_le
    have hmul_pow : ∀ x n : Nat, (2 * x) ^ n = 2 ^ n * x ^ n := by
      intro x n; induction n with
      | zero => simp
      | succ n' ihn =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ihn]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        congr 1
        rw [Nat.mul_assoc, Nat.mul_comm (x ^ n') 2, ← Nat.mul_assoc]
    rw [hmul_pow (k + 10) d] at hpow_le
    have hC_mul : C * (ζb + b + 10) ^ d ≤ (C * 2 ^ d) * (k + 10) ^ d := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left C hpow_le
    have hC'_mul : (C * 2 ^ d) * (k + 10) ^ d ≤ C' * (k + 10) ^ d :=
      Nat.mul_le_mul_right _ (by dsimp only [C']; omega)
    have hC_le_C' : C ≤ C' := by dsimp only [C']; omega
    omega
  rw [beepZeroLen_succ_eq]
  exact Nat.lt_of_le_of_lt (F_mono α harg_le) (hK0 k hk_ge_K0)

end BeeperPA.Worm

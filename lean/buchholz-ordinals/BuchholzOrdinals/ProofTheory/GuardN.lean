import BuchholzOrdinals.ProofTheory.CutElim

/-!
# `N`-Closure, Prefix/Tower Combinators, `L2` Induction, & Bar Induction (`BI`, `§4.13a`)

Proves:
1. Left-prefix transport `prefix_infProof` (`InfProof r b K Γ → InfProof r (H ++ b) K Γ`) and
   ergonomic `towerOmega` inference combinators.
2. General `N`-guarded iteration meta-lemma `nat_iter_tower` (using `towerLadder`).
3. Cut-free (`r = 0`) arithmetic closure of `N`: `0`, `+1`, `≤`, `+`, `×`, arbitrary `PA.Term`
   evaluation (`prove_N_term`), polynomial bounds, and `SetCode` stage bounds (`prove_N_maxStg`).
4. Full `L2` mathematical induction (`embed_ind`, `§4.11`) and full `L2` Bar Induction
   (`embed_bi`, `§4.13a`).
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open PALogic.Spec.PA
open L2Logic
open L2Logic.L2
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Left-Prefix Transport (`prefix_infProof`) and `towerOmega` Combinators -/

theorem prefix_infProof [HydraRule] (rules : OrdRules) (H : OT) (hH : HasOmega H)
    {r : Nat} {b : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof r b K Γ) : InfProof r (H ++ b) K Γ := by
  induction hd with
  | axLit _ hm => exact .axLit (hasOmega_append_left _ hH) hm
  | axAtom _ hp hn => exact .axAtom (hasOmega_append_left _ hH) hp hn
  | axN0 _ hm => exact .axN0 (hasOmega_append_left _ hH) hm
  | axN _ hp hn => exact .axN (hasOmega_append_left _ hH) hp hn
  | stepN hm hle _ ih =>
    refine .stepN hm ?_ ih
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | stepP hm hle _ ih =>
    refine .stepP hm ?_ ih
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | and hm _ hle1 hle2 hle _ _ ih1 ih2 =>
    refine .and hm (hasOmega_append_left _ hH)
      (rules.leK_add_left H hle1) (rules.leK_add_left H hle2) ?_ ih1 ih2
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | or hm hle _ ih =>
    refine .or hm ?_ ih
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | all0 hm hle _ ih =>
    refine .all0 hm (fun n => ?_) ih
    rw [List.append_assoc]; exact rules.leK_add_left H (hle n)
  | ex0 hm hle _ ih =>
    refine .ex0 hm ?_ ih
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | all1 hm hle _ ih =>
    refine .all1 hm (fun S => ?_) ih
    rw [List.append_assoc]; exact rules.leK_add_left H (hle S)
  | ex1 hm hle _ ih =>
    refine .ex1 hm ?_ ih
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | cutN _ hle1 hle2 hle _ _ ih1 ih2 =>
    refine .cutN (hasOmega_append_left _ hH)
      (rules.leK_add_left H hle1) (rules.leK_add_left H hle2) ?_ ih1 ih2
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | cut hr' hrl _ hle1 hle2 hle _ _ ih1 ih2 =>
    refine .cut hr' hrl (hasOmega_append_left _ hH)
      (rules.leK_add_left H hle1) (rules.leK_add_left H hle2) ?_ ih1 ih2
    rw [List.append_assoc]; exact rules.leK_add_left H hle
  | sub hle _ ih =>
    exact .sub (rules.leK_add_left H hle) ih
  | @omegaRule a0 _ i hip Δ_om _ hdom _ hΔ _ _ ih_maj ih_min =>
    have ha0_ne : a0 ≠ [] := otDom_nonempty_of_typed hdom
    have hdom' : otDom (H ++ a0) = .typed (2 * i) := by
      rw [otDom_append_nonempty H ha0_ne]; exact hdom
    have hOm' : HasOmega (subTypedOT [] (H ++ a0)) := by
      rw [subTypedOT_append_nonempty [] H ha0_ne]
      exact hasOmega_append_left _ hH
    refine .omegaRule hip hdom' hOm' hΔ ?_ ?_
    · rwa [subTypedOT_append_nonempty [] H ha0_ne]
    · intro z Ξ K' hK' hIn hOz hΞ hcf
      rw [subTypedOT_append_nonempty z H ha0_ne]
      exact ih_min z Ξ K' hK' hIn hOz hΞ hcf

theorem inf_mono_tower [HydraRule] (rules : OrdRules) {r d1 d2 K : Nat} {Γ : List InfForm}
    (hle : d1 ≤ d2) (hd : InfProof r (towerOmega d1) K Γ) :
    InfProof r (towerOmega d2) K Γ :=
  .sub (towerOmega_mono rules _ hle) hd

theorem inf_or_tower [HydraRule] (rules : OrdRules) {r d K : Nat} {A B : InfForm} {Γ : List InfForm}
    (hK : 1 ≤ K) (hm : InfForm.or A B ∈ Γ)
    (hd : InfProof r (towerOmega d) K (A :: B :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .or hm (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ)))) hd

theorem inf_and_tower [HydraRule] (rules : OrdRules) {r d K : Nat} {A B : InfForm} {Γ : List InfForm}
    (hK : 1 ≤ K) (hd_pos : 1 ≤ d) (hm : InfForm.and A B ∈ Γ)
    (hd1 : InfProof r (towerOmega d) K (A :: Γ))
    (hd2 : InfProof r (towerOmega d) K (B :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .and hm (hasOmega_towerOmega hd_pos) (.refl _) (.refl _)
    (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ))))
    hd1 hd2

theorem inf_all0_tower [HydraRule] (rules : OrdRules) {r d K : Nat} {f : Nat → InfForm} {Γ : List InfForm}
    (hK : 1 ≤ K) (hm : InfForm.all0 f ∈ Γ)
    (hdf : ∀ n : Nat, InfProof r (towerOmega d) K (f n :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .all0 hm (fun n => .lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K (f n :: Γ))))) hdf

theorem inf_ex0_tower [HydraRule] (rules : OrdRules) {r d K : Nat} (n : Nat) {f : Nat → InfForm}
    {Γ : List InfForm} (hK : 1 ≤ K) (hm : InfForm.ex0 f ∈ Γ)
    (hd : InfProof r (towerOmega d) K (f n :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .ex0 (n := n) hm (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ)))) hd

theorem inf_all1_tower [HydraRule] (rules : OrdRules) {r d K : Nat} {F : SetCode → InfForm}
    {Γ : List InfForm} (hK : 1 ≤ K) (hm : InfForm.all1 F ∈ Γ)
    (hdF : ∀ S : SetCode, InfProof r (towerOmega d) K (F S :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .all1 hm (fun S => .lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K (F S :: Γ))))) hdF

theorem inf_ex1_tower [HydraRule] (rules : OrdRules) {r d K : Nat} (S : SetCode) {F : SetCode → InfForm}
    {Γ : List InfForm} (hK : 1 ≤ K) (hm : InfForm.ex1 F ∈ Γ)
    (hd : InfProof r (towerOmega d) K (F S :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .ex1 (S := S) hm (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ)))) hd

theorem inf_stepN_tower [HydraRule] (rules : OrdRules) {r d K j : Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hd_pos : 1 ≤ d) (hm : InfForm.guardN true (j + 1) ∈ Γ)
    (hd : InfProof r (towerOmega d) K (.guardN true j :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .stepN hm (.lt (towerOmega_add_two_lt rules (Nat.le_trans hK (le_seqK_left K Γ)) hd_pos)) hd

theorem inf_stepP_tower [HydraRule] (rules : OrdRules) {r d K : Nat} {S : SetCode} {e : Elem}
    {Γ : List InfForm} (hK : 2 ≤ K) (hd_pos : 1 ≤ d) (hm : InfForm.atomP true S e ∈ Γ)
    (hd : InfProof r (towerOmega d) K (unfoldSetCode S e :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .stepP hm (.lt (towerOmega_add_two_lt rules (Nat.le_trans hK (le_seqK_left K Γ)) hd_pos)) hd

theorem inf_cutN_tower [HydraRule] (rules : OrdRules) {r d K j : Nat} {Γ : List InfForm}
    (hK : 1 ≤ K) (hd_pos : 1 ≤ d)
    (hd1 : InfProof r (towerOmega d) K (.guardN true j :: Γ))
    (hd2 : InfProof r (towerOmega d) K (.guardN false j :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .cutN (hasOmega_towerOmega hd_pos) (.refl _) (.refl _)
    (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ))))
    hd1 hd2

theorem inf_cut_tower [HydraRule] (rules : OrdRules) {r r' d K : Nat} {A : InfForm} {Γ : List InfForm}
    (hK : 1 ≤ K) (hd_pos : 1 ≤ d) (hr' : r' < r) (hrl : RankLe r' A)
    (hd1 : InfProof r (towerOmega d) K (A :: Γ))
    (hd2 : InfProof r (towerOmega d) K (A.neg :: Γ)) :
    InfProof r (towerOmega (d + 1)) K Γ :=
  .cut hr' hrl (hasOmega_towerOmega hd_pos) (.refl _) (.refl _)
    (.lt (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ))))
    hd1 hd2

/-- Cut `A` between a prefix-height derivation `InfProof r H K (A :: Γ)` and a fixed-tower
    derivation `InfProof r (towerOmega d) K (A.neg :: Γ)`, landing in `H ++ towerOmega (d + 1)`. -/
theorem prefix_cut_tower [HydraRule] (rules : OrdRules) {r r' d K : Nat} {H : OT} {A : InfForm}
    {Γ : List InfForm}
    (hH : HasOmega H) (hK : 1 ≤ K) (hd_pos : 1 ≤ d) (hr' : r' < r) (hrl : RankLe r' A)
    (hd1 : InfProof r H K (A :: Γ))
    (hd2 : InfProof r (towerOmega d) K (A.neg :: Γ)) :
    InfProof r (H ++ towerOmega (d + 1)) K Γ := by
  have hd2_pref : InfProof r (H ++ towerOmega d) K (A.neg :: Γ) :=
    prefix_infProof rules H hH hd2
  have hlt_step : LtK (seqK K Γ) ((H ++ towerOmega d) ++ oneOT) (H ++ towerOmega (d + 1)) := by
    rw [List.append_assoc]
    exact rules.ltK_add_left H
      (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ)))
  exact .cut hr' hrl (hasOmega_append_left _ hH)
    (.lt (rules.ltK_append_nonempty H (towerOmega_nonempty hd_pos)))
    (.refl _)
    (.lt hlt_step)
    hd1 hd2_pref

theorem prefix_cutN_tower [HydraRule] (rules : OrdRules) {r d K j : Nat} {H : OT} {Γ : List InfForm}
    (hH : HasOmega H) (hK : 1 ≤ K) (hd_pos : 1 ≤ d)
    (hd1 : InfProof r H K (.guardN true j :: Γ))
    (hd2 : InfProof r (towerOmega d) K (.guardN false j :: Γ)) :
    InfProof r (H ++ towerOmega (d + 1)) K Γ := by
  have hd2_pref : InfProof r (H ++ towerOmega d) K (.guardN false j :: Γ) :=
    prefix_infProof rules H hH hd2
  have hlt_step : LtK (seqK K Γ) ((H ++ towerOmega d) ++ oneOT) (H ++ towerOmega (d + 1)) := by
    rw [List.append_assoc]
    exact rules.ltK_add_left H
      (towerOmega_add_one_lt rules (Nat.le_trans hK (le_seqK_left K Γ)))
  exact .cutN (hasOmega_append_left _ hH)
    (.lt (rules.ltK_append_nonempty H (towerOmega_nonempty hd_pos)))
    (.refl _)
    (.lt hlt_step)
    hd1 hd2_pref

/-! ## 2. General `N`-Guarded Iteration Meta-Lemma (`nat_iter_tower`) -/

/-- Whenever `P 0` holds at `towerOmega d_step` and each step `P j → P (j + 1)` costs at most
    `++ towerOmega d_step`, `.guardN false m ∈ Γ` bounds `P m` at `towerOmega (d_step + 2)`! -/
theorem nat_iter_tower [HydraRule] (rules : OrdRules) {r d_step K : Nat} {P : Nat → InfForm}
    {Γ : List InfForm}
    (hK : 2 ≤ K)
    (hd_pos : 1 ≤ d_step)
    (hBase : InfProof r (towerOmega d_step) K (P 0 :: Γ))
    (hStep : ∀ (j : Nat) (H : OT), HasOmega H →
      InfProof r H K (P j :: Γ) →
      InfProof r (H ++ towerOmega d_step) K (P (j + 1) :: Γ))
    {m : Nat} (hGuard : InfForm.guardN false m ∈ Γ) :
    InfProof r (towerOmega (d_step + 2)) K (P m :: Γ) := by
  have hLadder : ∀ j : Nat, InfProof r (towerLadder d_step (j + 1)) K (P j :: Γ) := by
    intro j
    induction j with
    | zero =>
      exact .sub (.lt (towerOmega_lt_towerLadder rules _ hd_pos 1)) hBase
    | succ j' ih =>
      have h1 := hStep j' (towerLadder d_step (j' + 1))
        (hasOmega_towerLadder d_step (j' + 1)) ih
      have hk_ge : 2 ≤ seqK K (P (j' + 1) :: Γ) :=
        Nat.le_trans hK (le_seqK_left K _)
      exact .sub (.lt (towerLadder_step_lt rules hk_ge hd_pos (by omega))) h1
  have hm_k : m + 2 ≤ seqK K (P m :: Γ) := by
    have h2m : 2 * m + 2 ≤ seqK K (P m :: Γ) :=
      mem_negGuard_le_seqK K (List.mem_cons_of_mem _ hGuard)
    omega
  exact .sub (.lt (towerLadder_cap_lt rules hd_pos hm_k)) (hLadder m)

/-! ## 3. Cut-Free (`r = 0`) Closure of `N` Under `0`, `+1`, `≤`, `+`, `×`, `PA.Term`, & `maxStg` -/

theorem prove_N_zero [HydraRule] {r K : Nat} {Γ : List InfForm} :
    InfProof r (towerOmega 1) K (.guardN true 0 :: Γ) :=
  .axN0 (hasOmega_towerOmega (by omega)) List.mem_cons_self

theorem prefix_stepN [HydraRule] (rules : OrdRules) {r K j : Nat} {H : OT} {Γ : List InfForm}
    (hK : 2 ≤ K) (hH : HasOmega H)
    (hd : InfProof r H K (.guardN true j :: Γ)) :
    InfProof r (H ++ towerOmega 1) K (.guardN true (j + 1) :: Γ) := by
  have hk_ge : 2 ≤ seqK K (.guardN true (j + 1) :: Γ) :=
    Nat.le_trans hK (le_seqK_left K _)
  have hpad : LeK (seqK K (.guardN true (j + 1) :: Γ)) (H ++ twoOT) (H ++ towerOmega 1) :=
    rules.fixed_prefix_pad hk_ge (hasOmega_nonempty hH)
      (by simp [towerOmega]) (by simp [towerOmega, oneOT])
  exact .stepN List.mem_cons_self hpad
    (weaken_ctx rules hd (subCtx_insert_second_local _ _ _))
where
  subCtx_insert_second_local (A B : InfForm) (Δ : List InfForm) :
      SubCtx (A :: Δ) (A :: B :: Δ) := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem prove_N_const [HydraRule] (rules : OrdRules) {r K : Nat} (hK : 2 ≤ K) :
    (c : Nat) → {Γ : List InfForm} →
    InfProof r (towerOmega (c + 1)) K (.guardN true c :: Γ)
  | 0, _ => prove_N_zero
  | c + 1, Γ =>
    inf_stepN_tower rules hK (by omega) List.mem_cons_self
      (weaken_ctx rules (prove_N_const rules hK c) (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))

/-- Downward closure of `N`: if `a ≤ b` and `.guardN false b ∈ Γ`, then `N(a)` holds at `towerOmega 3`. -/
theorem prove_N_le [HydraRule] (rules : OrdRules) {r K a b : Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (hle : a ≤ b) (hb : InfForm.guardN false b ∈ Γ) :
    InfProof r (towerOmega 3) K (.guardN true a :: Γ) := by
  let P : Nat → InfForm := fun j => .guardN true (min j a)
  have hEq : P b = .guardN true a := by simp [P, Nat.min_eq_right hle]
  rw [← hEq]
  refine nat_iter_tower rules hK (d_step := 1) (by omega) ?_ ?_ hb
  · simp only [P, Nat.zero_min]
    exact prove_N_zero
  · intro j H hH hd
    by_cases hja : j < a
    · have hm1 : min j a = j := Nat.min_eq_left (Nat.le_of_lt hja)
      have hm2 : min (j + 1) a = j + 1 := Nat.min_eq_left hja
      simp only [P, hm1] at hd
      simp only [P, hm2]
      exact prefix_stepN rules hK hH hd
    · have hm1 : min j a = a := Nat.min_eq_right (by omega)
      have hm2 : min (j + 1) a = a := Nat.min_eq_right (by omega)
      simp only [P, hm1] at hd
      simp only [P, hm2]
      exact .sub (.lt (rules.ltK_append_nonempty H (by simp [towerOmega]))) hd

/-- Addition closure of `N`: `.guardN false a ∈ Γ` and `.guardN false b ∈ Γ` prove `N(a + b)` at `towerOmega 3`. -/
theorem prove_N_add [HydraRule] (rules : OrdRules) {r K a b : Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (ha : InfForm.guardN false a ∈ Γ) (hb : InfForm.guardN false b ∈ Γ) :
    InfProof r (towerOmega 3) K (.guardN true (a + b) :: Γ) := by
  refine nat_iter_tower rules hK (d_step := 1) (P := fun j => .guardN true (a + j))
    (by omega) ?_ ?_ hb
  · simp only [Nat.add_zero]
    exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
      (List.mem_cons_of_mem _ ha)
  · intro j H hH hd
    simp only [Nat.add_succ]
    exact prefix_stepN rules hK hH hd

/-- Multiplication closure of `N`: `.guardN false a ∈ Γ` and `.guardN false b ∈ Γ` prove `N(a * b)` at `towerOmega 6`. -/
theorem prove_N_mul [HydraRule] (rules : OrdRules) {r K a b : Nat} {Γ : List InfForm}
    (hK : 2 ≤ K) (ha : InfForm.guardN false a ∈ Γ) (hb : InfForm.guardN false b ∈ Γ) :
    InfProof r (towerOmega 6) K (.guardN true (a * b) :: Γ) := by
  refine nat_iter_tower rules hK (d_step := 4) (P := fun j => .guardN true (a * j))
    (by omega) ?_ ?_ hb
  · simp only [Nat.mul_zero]
    exact inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
  · intro j H hH hd
    simp only [Nat.mul_succ]
    have hd_wk : InfProof r H K (.guardN true (a * j) :: .guardN true (a * j + a) :: Γ) :=
      weaken_ctx rules hd (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hadd : InfProof r (towerOmega 3) K
        (.guardN false (a * j) :: .guardN true (a * j + a) :: Γ) := by
      have h1 := prove_N_add rules (r := r) (K := K) (a := a * j) (b := a)
        (Γ := .guardN false (a * j) :: Γ) hK List.mem_cons_self
        (List.mem_cons_of_mem _ ha)
      exact weaken_ctx rules h1 (subCtx_comm_head _ _ _)
    exact prefix_cutN_tower rules hH (by omega) (d := 3) (by omega) hd_wk hadd

/-- Height tower depth required to prove `N(t.eval env0)` from guards on `t.vars`. -/
def termTower : PA.Term → Nat
  | .var _   => 1
  | .zero    => 1
  | .succ t  => termTower t + 1
  | .add t u => max (max (termTower t) (termTower u)) 3 + 2
  | .mul t u => max (max (termTower t) (termTower u)) 6 + 2

theorem termTower_pos : (t : PA.Term) → 1 ≤ termTower t
  | .var _   => Nat.le_refl 1
  | .zero    => Nat.le_refl 1
  | .succ _  => by simp [termTower]
  | .add _ _ => by simp [termTower]
  | .mul _ _ => by simp [termTower]

/-- Cut-free (`r = 0`) proof of `N(t.eval env0)` from `.guardN false (env0 v) ∈ Γ` for `v ∈ t.vars`. -/
theorem prove_N_term [HydraRule] (rules : OrdRules) {r K : Nat} (hK : 2 ≤ K) (env0 : PA.Env) :
    (t : PA.Term) → {Γ : List InfForm} →
    (∀ v ∈ t.vars, InfForm.guardN false (env0 v) ∈ Γ) →
    InfProof r (towerOmega (termTower t)) K (.guardN true (t.eval env0) :: Γ)
  | .var i, _, hvars =>
    .axN (hasOmega_towerOmega (Nat.le_refl 1)) List.mem_cons_self
      (List.mem_cons_of_mem _ (hvars i (by simp [PA.Term.vars])))
  | .zero, _, _ => prove_N_zero
  | .succ t, Γ, hvars => by
    unfold PA.Term.eval termTower
    have ih := prove_N_term rules (r := r) hK env0 t (Γ := .guardN true (t.eval env0 + 1) :: Γ)
      (fun v hv => List.mem_cons_of_mem _ (hvars v hv))
    exact inf_stepN_tower rules hK (termTower_pos t) List.mem_cons_self ih
  | .add t u, Γ, hvars => by
    unfold PA.Term.eval termTower
    let d := max (max (termTower t) (termTower u)) 3
    have hd_pos : 1 ≤ d := by omega
    have dt := inf_mono_tower rules (d2 := d)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (prove_N_term rules (r := r) hK env0 t (Γ := .guardN true (t.eval env0 + u.eval env0) :: Γ)
        (fun v hv => List.mem_cons_of_mem _ (hvars v (List.mem_append_left _ hv))))
    have du := inf_mono_tower rules (d2 := d)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (prove_N_term rules (r := r) hK env0 u
        (Γ := .guardN false (t.eval env0) :: .guardN true (t.eval env0 + u.eval env0) :: Γ)
        (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hvars v (List.mem_append_right _ hv)))))
    have d_sum_raw := inf_mono_tower rules (d2 := d) (Nat.le_max_right _ _)
      (prove_N_add rules (r := r) (K := K) (a := t.eval env0) (b := u.eval env0)
        (Γ := .guardN false (u.eval env0) :: .guardN false (t.eval env0) :: Γ)
        hK (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    have d_sum : InfProof r (towerOmega d) K
        (.guardN false (u.eval env0) :: .guardN false (t.eval env0) ::
          .guardN true (t.eval env0 + u.eval env0) :: Γ) :=
      weaken_ctx rules d_sum_raw (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx3)))
    have c1 := inf_cutN_tower rules (by omega) hd_pos du d_sum
    exact inf_cutN_tower rules (by omega) (by omega)
      (inf_mono_tower rules (by omega) dt) c1
  | .mul t u, Γ, hvars => by
    unfold PA.Term.eval termTower
    let d := max (max (termTower t) (termTower u)) 6
    have hd_pos : 1 ≤ d := by omega
    have dt := inf_mono_tower rules (d2 := d)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (prove_N_term rules (r := r) hK env0 t (Γ := .guardN true (t.eval env0 * u.eval env0) :: Γ)
        (fun v hv => List.mem_cons_of_mem _ (hvars v (List.mem_append_left _ hv))))
    have du := inf_mono_tower rules (d2 := d)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (prove_N_term rules (r := r) hK env0 u
        (Γ := .guardN false (t.eval env0) :: .guardN true (t.eval env0 * u.eval env0) :: Γ)
        (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (hvars v (List.mem_append_right _ hv)))))
    have d_prod_raw := inf_mono_tower rules (d2 := d) (Nat.le_max_right _ _)
      (prove_N_mul rules (r := r) (K := K) (a := t.eval env0) (b := u.eval env0)
        (Γ := .guardN false (u.eval env0) :: .guardN false (t.eval env0) :: Γ)
        hK (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    have d_prod : InfProof r (towerOmega d) K
        (.guardN false (u.eval env0) :: .guardN false (t.eval env0) ::
          .guardN true (t.eval env0 * u.eval env0) :: Γ) :=
      weaken_ctx rules d_prod_raw (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx2 with rfl | hx3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx3)))
    have c1 := inf_cutN_tower rules (by omega) hd_pos du d_prod
    exact inf_cutN_tower rules (by omega) (by omega)
      (inf_mono_tower rules (by omega) dt) c1

/-- Cantor pairing closure of `N`: `.guardN false a ∈ Γ` and `.guardN false b ∈ Γ` prove `N(nPair a b)` at `towerOmega 12`. -/
theorem prove_N_nPair [HydraRule] (rules : OrdRules) {r K a b : Nat} {Γ : List InfForm}
    (hK : 4 ≤ K) (ha : InfForm.guardN false a ∈ Γ) (hb : InfForm.guardN false b ∈ Γ) :
    InfProof r (towerOmega 12) K (.guardN true (nPair a b) :: Γ) := by
  let s : PA.Term := .add (.var 0) (.var 1)
  let tPair : PA.Term := .add (.mul (.succ s) (.succ (.succ s))) (.var 1)
  let env0 : PA.Env := fun i => if i = 0 then a else b
  have heval : tPair.eval env0 = (a + b + 1) * (a + b + 2) + b := by
    simp [tPair, s, env0, PA.Term.eval]
  have htower : termTower tPair = 11 := by decide
  have hd_bnd : InfProof r (towerOmega 11) K
      (.guardN true ((a + b + 1) * (a + b + 2) + b) :: .guardN true (nPair a b) :: Γ) := by
    rw [← heval, ← htower]
    refine prove_N_term rules (r := r) (by omega) env0 tPair (fun v hv => ?_)
    have hv01 : v = 0 ∨ v = 1 := by
      simp [tPair, s, PA.Term.vars] at hv
      omega
    rcases hv01 with rfl | rfl
    · exact List.mem_cons_of_mem _ ha
    · exact List.mem_cons_of_mem _ hb
  have hd_le : InfProof r (towerOmega 11) K
      (.guardN false ((a + b + 1) * (a + b + 2) + b) :: .guardN true (nPair a b) :: Γ) := by
    have h1 := prove_N_le rules (r := r) (K := K) (by omega) (nPair_bound a b)
      (Γ := .guardN false ((a + b + 1) * (a + b + 2) + b) :: Γ) List.mem_cons_self
    exact inf_mono_tower rules (d1 := 3) (by omega)
      (weaken_ctx rules h1 (subCtx_comm_head _ _ _))
  exact inf_cutN_tower rules (by omega) (d := 11) (by omega) hd_bnd hd_le

/-- Stage bound witness for `packSetEnv Vs env1`: either `maxStg = 0` or `maxStg = stg (env1 Z)` for `Z ∈ Vs`. -/
theorem maxStg_packSetEnv_witness : (Vs : List Nat) → (env1 : CodeSetEnv) →
    maxStg (packSetEnv Vs env1) = 0 ∨
    ∃ Z ∈ Vs, maxStg (packSetEnv Vs env1) = stg (env1 Z)
  | [], _ => .inl rfl
  | V :: rest, env1 => by
    change max (stg (env1 V)) (maxStg (packSetEnv rest env1)) = 0 ∨
      ∃ Z ∈ V :: rest, max (stg (env1 V)) (maxStg (packSetEnv rest env1)) = stg (env1 Z)
    by_cases hge : maxStg (packSetEnv rest env1) ≤ stg (env1 V)
    · exact .inr ⟨V, List.mem_cons_self, Nat.max_eq_left hge⟩
    · have hlt : stg (env1 V) ≤ maxStg (packSetEnv rest env1) := by omega
      rw [Nat.max_eq_right hlt]
      rcases maxStg_packSetEnv_witness rest env1 with h0 | ⟨Z, hZ, heq⟩
      · have hpos := stg_pos (env1 V); omega
      · exact .inr ⟨Z, List.mem_cons_of_mem _ hZ, heq⟩

theorem prove_N_maxStg_add [HydraRule] (rules : OrdRules) {r K : Nat} (hK : 2 ≤ K)
    (Vs : List Nat) (env1 : CodeSetEnv) (offset : Nat) {Γ : List InfForm}
    (hVs : ∀ Z ∈ Vs, InfForm.guardN false (stg (env1 Z)) ∈ Γ) :
    InfProof r (towerOmega (offset + 2)) K
      (.guardN true (maxStg (packSetEnv Vs env1) + offset) :: Γ) := by
  induction offset generalizing Γ with
  | zero =>
    simp only [Nat.add_zero]
    rcases maxStg_packSetEnv_witness Vs env1 with h0 | ⟨Z, hZ, heq⟩
    · rw [h0]
      exact inf_mono_tower rules (d1 := 1) (by omega) prove_N_zero
    · rw [heq]
      exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
        (List.mem_cons_of_mem _ (hVs Z hZ))
  | succ off ih =>
    have hprev := ih (Γ := .guardN true (maxStg (packSetEnv Vs env1) + (off + 1)) :: Γ)
      (fun Z hZ => List.mem_cons_of_mem _ (hVs Z hZ))
    have heq_add : maxStg (packSetEnv Vs env1) + (off + 1) =
        (maxStg (packSetEnv Vs env1) + off) + 1 := by omega
    have heq_tw : off + 1 + 2 = (off + 2) + 1 := by omega
    rw [heq_add, heq_tw]
    exact inf_stepN_tower rules hK (by omega) List.mem_cons_self
      (by simpa [heq_add] using hprev)

/-! ## 4. Full `L2` Mathematical Induction (`embed_ind`, `§4.11`) -/

theorem embed_ind [HydraRule] (rules : OrdRules) (x : Nat) (p : L2.Form)
    (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p)
    (env0 : PA.Env) (env1 : CodeSetEnv) {r K : Nat} (hK : 2 ≤ K) {Γ : List InfForm}
    (hmem : translateL2 env0 env1 (L2.inductionAx x p) ∈ Γ) :
    InfProof r (towerOmega (2 * l2Rank p + 12)) K Γ := by
  let r0 := l2Rank p
  let P : Nat → InfForm := fun v => translateL2 (env0.update x v) env1 p
  have hP_rank : ∀ v, RankLe r0 (P v) := fun v => RankLe_translateL2 p (env0.update x v) env1
  let StepEx : InfForm := .ex0 (fun v => .and (.guardN true v) (.and (P v) (P (v + 1)).neg))
  have heq : translateL2 env0 env1 (L2.inductionAx x p) =
      .or (P 0).neg (.or StepEx (.all0 (fun n => .or (.guardN false n) (P n)))) := by
    simp only [L2.inductionAx, translateL2, translateL2_subst0 p env0 env1 h0,
      PA.Term.eval, InfForm.neg, Bool.not_false]
    congr 2; congr 1; congr 1; funext v; congr 1
    rw [translateL2_subst0 p (env0.update x v) env1 hs]
    have hev : (PA.Term.succ (.var x)).eval (env0.update x v) = v + 1 := by
      simp [PA.Term.eval, PA.Env.update]
    rw [hev, env_update_self]
    simp [P, InfForm.neg_neg]
  let d_step := 2 * r0 + 6
  have hd_step_pos : 1 ≤ d_step := by omega
  have h_top : InfProof r (towerOmega (d_step + 6)) K
      (translateL2 env0 env1 (L2.inductionAx x p) :: Γ) := by
    rw [heq]
    refine inf_or_tower rules (by omega) List.mem_cons_self ?_
    refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine inf_all0_tower rules (by omega)
      (List.mem_cons_of_mem _ List.mem_cons_self) (fun n => ?_)
    refine inf_or_tower rules (by omega) List.mem_cons_self ?_
    let Γ_n := InfForm.guardN false n ::
      P n ::
      InfForm.or (.guardN false n) (P n) ::
      StepEx ::
      InfForm.all0 (fun m => .or (.guardN false m) (P m)) ::
      (P 0).neg ::
      InfForm.or StepEx (.all0 (fun m => .or (.guardN false m) (P m))) ::
      InfForm.or (P 0).neg (.or StepEx (.all0 (fun m => .or (.guardN false m) (P m)))) :: Γ
    have hGuard_n : InfForm.guardN false n ∈ Γ_n := List.mem_cons_self
    have hPn_mem : P n ∈ Γ_n := List.mem_cons_of_mem _ List.mem_cons_self
    have hStepEx_mem : StepEx ∈ Γ_n :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    have hP0_neg_mem : (P 0).neg ∈ Γ_n :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    let Q : Nat → InfForm := fun j => if j ≤ n then P j else .lit true
    have hQn : InfProof r (towerOmega (d_step + 2)) K (Q n :: Γ_n) := by
      refine nat_iter_tower rules hK (d_step := d_step) (P := Q) hd_step_pos ?_ ?_ hGuard_n
      · simp only [Q, Nat.zero_le, ↓reduceIte]
        exact inf_mono_tower rules (d1 := 2 * r0 + 1) (by omega)
          (tautology rules (hP_rank 0) (by omega)
            (List.mem_cons_of_mem _ hP0_neg_mem) List.mem_cons_self)
      · intro j H hH hd_Qj
        by_cases hjn : j + 1 ≤ n
        · have hj_le : j ≤ n := by omega
          simp only [Q, hj_le, ↓reduceIte] at hd_Qj
          simp only [Q, hjn, ↓reduceIte]
          -- Cut-free step: instantiate `StepEx` at `j`!
          -- `StepEx` needs `.and (.guardN true j) (.and (P j) (P (j + 1)).neg)`!
          -- Left of outer `.and`: `prove_N_le` (`j ≤ n`) at `H ++ towerOmega 3`!
          -- Left of inner `.and`: `hd_Qj` (`P j`) at `H`!
          -- Right of inner `.and`: `tautology` on `P (j + 1)` at `H ++ towerOmega (2 * r0 + 1)`!
          let Γ_goal := P (j + 1) :: Γ_n
          have d_Nj : InfProof r (H ++ towerOmega 3) K
              (.guardN true j :: .and (.guardN true j) (.and (P j) (P (j + 1)).neg) :: Γ_goal) :=
            prefix_infProof rules H hH
              (prove_N_le rules hK hj_le
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGuard_n)))
          have d_Pj : InfProof r H K
              (P j :: .and (P j) (P (j + 1)).neg ::
                .and (.guardN true j) (.and (P j) (P (j + 1)).neg) :: Γ_goal) :=
            weaken_ctx rules hd_Qj (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hm
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
          have d_Pj1_neg : InfProof r (H ++ towerOmega (2 * r0 + 1)) K
              ((P (j + 1)).neg :: .and (P j) (P (j + 1)).neg ::
                .and (.guardN true j) (.and (P j) (P (j + 1)).neg) :: Γ_goal) :=
            prefix_infProof rules H hH
              (tautology rules (hP_rank (j + 1)) (by omega) List.mem_cons_self
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))
          let b_in := H ++ towerOmega (2 * r0 + 3)
          have hb_in_om : HasOmega b_in := hasOmega_append_left _ hH
          have d_inner : InfProof r (H ++ towerOmega (2 * r0 + 4)) K
              (.and (P j) (P (j + 1)).neg ::
                .and (.guardN true j) (.and (P j) (P (j + 1)).neg) :: Γ_goal) := by
            refine .and List.mem_cons_self hb_in_om
              (.lt (rules.ltK_append_nonempty H (towerOmega_nonempty (by omega))))
              (rules.leK_add_left H (towerOmega_mono rules _ (by omega)))
              ?_ d_Pj d_Pj1_neg
            rw [List.append_assoc]
            exact .lt (rules.ltK_add_left H
              (towerOmega_add_one_lt rules (Nat.le_trans (by omega) (le_seqK_left K _))))
          let b_out := H ++ towerOmega (2 * r0 + 4)
          have d_outer : InfProof r (H ++ towerOmega (2 * r0 + 5)) K
              (.and (.guardN true j) (.and (P j) (P (j + 1)).neg) :: Γ_goal) := by
            refine .and List.mem_cons_self (hasOmega_append_left _ hH)
              (rules.leK_add_left H (towerOmega_mono rules _ (by omega)))
              (.refl _)
              ?_ d_Nj d_inner
            rw [List.append_assoc]
            exact .lt (rules.ltK_add_left H
              (towerOmega_add_one_lt rules (Nat.le_trans (by omega) (le_seqK_left K _))))
          refine .ex0 (n := j) (List.mem_cons_of_mem _ hStepEx_mem) ?_ d_outer
          rw [List.append_assoc]
          exact .lt (rules.ltK_add_left H
            (towerOmega_add_one_lt rules (Nat.le_trans (by omega) (le_seqK_left K _))))
        · simp only [Q, hjn, ↓reduceIte]
          exact .axLit (hasOmega_append_left _ hH) List.mem_cons_self
    simp only [Q, Nat.le_refl n, ↓reduceIte] at hQn
    have hQn' : InfProof r (towerOmega (d_step + 2)) K Γ_n :=
      weaken_ctx rules hQn (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hm
        · exact hPn_mem
        · exact hm)
    exact hQn'
  have heq_tw : d_step + 6 = 2 * l2Rank p + 12 := by omega
  rw [heq_tw] at h_top
  exact weaken_ctx rules h_top (fun X hX => by
    rcases List.mem_cons.mp hX with rfl | hm
    · exact hmem
    · exact hm)

/-! ## 5. Full `L2` Bar Induction (`embed_bi`, `§4.13a`) -/

private theorem freeSetVars_prec_sub_biAx (prec : L2.Form) (yVar xVar XVar : Nat) (ψ : L2.Form)
    (hX : XVar ∉ prec.freeSetVars) :
    ∀ Z ∈ prec.freeSetVars, Z ∈ (L2.biAx prec yVar xVar XVar ψ).freeSetVars := by
  intro Z hZ
  have hne : Z ≠ XVar := fun heq => hX (heq ▸ hZ)
  simp only [L2.biAx, L2.wfForm, L2.progSetForm, L2.Form.freeSetVars, List.mem_append,
    List.mem_filter, bne_iff_ne]
  exact .inl ⟨.inl (.inl (.inl hZ)), hne⟩

/-- Embedding of full `L2` Bar Induction (`Pi11CABI.bi`) into `InfProof` (`§4.13a`). -/
theorem embed_bi [HydraRule] (rules : OrdRules)
    (prec : L2.Form) (yVar xVar XVar : Nat) (ψ : L2.Form)
    (harith : IsArith prec) (_hyx : yVar ≠ xVar)
    (hX : XVar ∉ prec.freeSetVars) (hy : yVar ∉ ψ.freeNumVars)
    (hs : SafeSubst0 xVar (.var yVar) ψ)
    (env0 : PA.Env) (env1 : CodeSetEnv)
    {r K : Nat} (hK : 4 ≤ K)
    (hr : l2Rank prec + l2Rank ψ + 6 < r)
    {Γ : List InfForm}
    (hmem : translateL2 env0 env1 (L2.biAx prec yVar xVar XVar ψ) ∈ Γ)
    (hSetGuards : ∀ Z ∈ (L2.biAx prec yVar xVar XVar ψ).freeSetVars,
      InfForm.guardN false (stg (env1 Z)) ∈ Γ) :
    InfProof r (towerOmega (2 * (l2Rank prec + l2Rank ψ) + 24)) K Γ := by
  let ρ := packNumEnv prec.freeNumVars env0
  let σ := packSetEnv prec.freeSetVars env1
  let S := SetCode.acc prec yVar xVar ρ σ
  have hS_stg : stg S = maxStg σ + 1 := by simp [S, stg]
  -- Key syntactic identity: `unfoldSetCode S (.num m)` matches `translateL2 ... (progSetForm premise)`!
  have h_prec_eq : ∀ (m y : Nat) (X_code : SetCode),
      evalArithBounded (((lookupNum ρ).update xVar m).update yVar y) σ false prec =
        (translateL2 ((env0.update xVar m).update yVar y) (env1.update XVar X_code) prec).neg := by
    intro m y X_code
    refine evalArithBounded_eq_translateL2 prec harith false ?_ ?_
    · intro v hv
      unfold PA.Env.update
      by_cases hvy : v = yVar
      · simp [hvy]
      · simp only [hvy, ↓reduceIte]
        by_cases hvx : v = xVar
        · simp [hvx]
        · simp only [hvx, ↓reduceIte]
          exact lookupNum_packNumEnv env0 hv
    · intro Z hZ
      have hZX : Z ≠ XVar := fun heq => hX (heq ▸ hZ)
      unfold CodeSetEnv.update
      simp only [hZX, ↓reduceIte]
      exact lookupSetOpt_packSetEnv env1 hZ
  -- First cut on `.guardN true (stg S)` so `.guardN false (stg S)` is in context!
  let D_total := 2 * (l2Rank prec + l2Rank ψ) + 24
  have hd_stgS : InfProof r (towerOmega (D_total - 1)) K (.guardN true (stg S) :: Γ) := by
    rw [hS_stg]
    have h1 := prove_N_maxStg_add rules (r := r) (K := K) (by omega)
      prec.freeSetVars env1 1 (Γ := Γ)
      (fun Z hZ => hSetGuards Z (freeSetVars_prec_sub_biAx prec yVar xVar XVar ψ hX Z hZ))
    exact inf_mono_tower rules (d1 := 3) (by omega) h1
  have hd_main : InfProof r (towerOmega (D_total - 1)) K (.guardN false (stg S) :: Γ) := by
    -- Unpack `biAx` into `.or (wfForm).neg (.or (progForm).neg (all0 xVar ψ))`!
    let WF_neg := (translateL2 env0 env1 (L2.wfForm prec yVar xVar XVar)).neg
    let Prog_neg := (translateL2 env0 env1 (L2.progForm prec yVar xVar ψ)).neg
    let Goal_all := translateL2 env0 env1 (.all0 xVar ψ)
    have hbi_eq : translateL2 env0 env1 (L2.biAx prec yVar xVar XVar ψ) =
        .or WF_neg (.or Prog_neg Goal_all) := rfl
    let Ψ : Nat → InfForm := fun m => translateL2 (env0.update xVar m) env1 ψ
    let G : Elem → InfForm := fun e =>
      match e with
      | .num m => .or (.guardN false m) (Ψ m)
      | .node _ _ => .lit false
    let rG := l2Rank ψ + 1
    have hG_rank : ∀ e', RankLe rG (G e') := by
      intro e'
      cases e' with
      | node _ _ => exact .lit rG false
      | num m =>
        exact .or (.guardN (l2Rank ψ) false m) (RankLe_translateL2 ψ _ env1)
    have hr_cut : uRank S + rG < r := by
      change (l2Rank prec + 3) + (l2Rank ψ + 1) < r
      omega
    -- Unpack `biAx` at the head, then contract into `hmem`!
    have h_inner : InfProof r (towerOmega (D_total - 1)) K
        (.or WF_neg (.or Prog_neg Goal_all) :: .guardN false (stg S) :: Γ) := by
      refine inf_or_tower rules (by omega) List.mem_cons_self ?_
      refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine inf_all0_tower rules (by omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) (fun n => ?_)
      refine inf_or_tower rules (by omega) List.mem_cons_self ?_
      -- Context `Γ_n` now contains: `.guardN false n`, `Ψ n`, `Prog_neg`, `WF_neg`, `.guardN false (stg S)`!
      let Γ_n := InfForm.guardN false n ::
        Ψ n ::
        InfForm.or (.guardN false n) (Ψ n) ::
        Prog_neg ::
        Goal_all ::
        WF_neg ::
        InfForm.or Prog_neg Goal_all ::
        InfForm.or WF_neg (.or Prog_neg Goal_all) ::
        InfForm.guardN false (stg S) :: Γ
      have huRank_S : uRank S = l2Rank prec + 3 := rfl
      have hGn : InfForm.guardN false n ∈ Γ_n := List.mem_cons_self
      have hΨn : Ψ n ∈ Γ_n := List.mem_cons_of_mem _ List.mem_cons_self
      have hProg_neg : Prog_neg ∈ Γ_n :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      have hWF_neg : WF_neg ∈ Γ_n :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hG_stgS : InfForm.guardN false (stg S) ∈ Γ_n :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      -- Instantiate `WF_neg` at `X := S`!
      have hWF_shape : WF_neg = .ex1 (fun X_c =>
          .and (.guardN true (stg X_c))
            (.and (translateL2 env0 (env1.update XVar X_c) (L2.progSetForm prec yVar xVar XVar))
              (.ex0 (fun m => .and (.guardN true m)
                (.atomP false X_c (.num m)))))) := by
        simp [WF_neg, L2.wfForm, translateL2, InfForm.neg, CodeSetEnv.update, PA.Term.eval,
          PA.Env.update]
      let d_br := 2 * (l2Rank prec + l2Rank ψ) + 16
      -- Branch 1: `.guardN true (stg S)` at `towerOmega d_br`
      have br_stg : InfProof r (towerOmega d_br) K (.guardN true (stg S) :: Γ_n) :=
        .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
          (List.mem_cons_of_mem _ hG_stgS)
      -- Branch 2a: `progSetForm prec yVar xVar` at `XVar ↦ S`!
      have br_progS : InfProof r (towerOmega d_br) K
          (translateL2 env0 (env1.update XVar S) (L2.progSetForm prec yVar xVar XVar) :: Γ_n) := by
        have hprogS_eq : translateL2 env0 (env1.update XVar S) (L2.progSetForm prec yVar xVar XVar) =
            .all0 (fun m => .or (.guardN false m)
              (.or (unfoldSetCode S (.num m)).neg (.atomP true S (.num m)))) := by
          simp only [L2.progSetForm, translateL2, CodeSetEnv.update, ↓reduceIte, PA.Term.eval]
          congr 1; funext m; congr 1
          have hxm : (PA.Env.update env0 xVar m) xVar = m := by simp [PA.Env.update]
          rw [hxm]; congr 1
          simp only [S, unfoldSetCode]
          congr 1; congr 1; funext y; congr 1; congr 1
          · exact (h_prec_eq m y S).symm
          · simp [PA.Env.update]
        rw [hprogS_eq]
        refine inf_all0_tower rules (by omega) List.mem_cons_self (fun m => ?_)
        refine inf_or_tower rules (by omega) List.mem_cons_self ?_
        refine inf_or_tower rules (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        -- Now `(unfoldSetCode S (.num m)).neg` is at head, `.atomP true S (.num m)` is 2nd!
        refine inf_stepP_tower rules (by omega) (by omega)
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        exact inf_mono_tower rules (d1 := 2 * uRank S + 1) (by omega)
          (tautology rules (RankLe_unfoldSetCode S (.num m)) (by omega)
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      -- Branch 2b: `.ex0 (fun m => .and (.guardN true m) (.atomP false S (.num m)))` at `m := n`!
      have br_exn : InfProof r (towerOmega d_br) K
          (.ex0 (fun m => .and (.guardN true m) (.atomP false S (.num m))) :: Γ_n) := by
        refine inf_ex0_tower rules n (by omega) List.mem_cons_self ?_
        refine inf_and_tower rules (by omega) (by omega) List.mem_cons_self ?_ ?_
        · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGn)))
        · -- Core `BI` step: prove `.atomP false S (.num n) :: ... :: Γ_n` via `omega_elim_single`!
          let d_st := 2 * (l2Rank prec + l2Rank ψ) + 12
          have h_om := omega_elim_single rules (S := S) (e := .num n) (G := G)
            (r := r) (rG := rG) (d_step := d_st) (K := K) (Γ := Γ_n)
            (by omega) hr_cut hG_rank ?_ hG_stgS
          · -- Unpack `G (.num n) = .or (.guardN false n) (Ψ n)` and contract into `Γ_n`!
            have h_inv := inv_or rules h_om (subCtx_comm_head _ _ _)
            refine inf_mono_tower rules (d1 := d_st + 2) (by omega)
              (weaken_ctx rules h_inv ?_)
            intro X hX
            rcases List.mem_cons.mp hX with rfl | hx1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGn))
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΨn))
              · rcases List.mem_cons.mp hx2 with rfl | hx3
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx3))
          · -- Prove `hStep` of `omega_elim_single`: `G` is progressive for `S` under `Prog_neg ∈ Γ_n`!
            intro e' K' hK'
            have hK4' : 4 ≤ K' := Nat.le_trans hK hK'
            cases e' with
            | node _ _ =>
              exact .axLit (hasOmega_towerOmega (by omega)) List.mem_cons_self
            | num m =>
              -- Unpack `G (.num m) = .or (.guardN false m) (Ψ m)` at pos 2!
              have h_sw : SubCtx
                  (.guardN false m :: Ψ m :: (substPosP S G (unfoldSetCode S (.num m))).neg :: Γ_n)
                  (.guardN false m :: Ψ m :: (substPosP S G (unfoldSetCode S (.num m))).neg ::
                    G (.num m) :: Γ_n) := fun X hX => by
                rcases List.mem_cons.mp hX with rfl | hx1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hx2 with rfl | hx3
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx3)))
              refine inf_or_tower rules (by omega)
                (List.mem_cons_of_mem _ List.mem_cons_self) ?_
              refine weaken_ctx rules ?_ h_sw
              -- Goal sequent `Δ_m := .guardN false m :: Ψ m :: U_neg :: Γ_n`!
              let U_neg := (substPosP S G (unfoldSetCode S (.num m))).neg
              let Δ_m := InfForm.guardN false m :: Ψ m :: U_neg :: Γ_n
              -- Instantiate `Prog_neg ∈ Γ_n` at `x := m`!
              have hProg_shape : Prog_neg = .ex0 (fun x_v =>
                  .and (.guardN true x_v)
                    (.and (.all0 (fun y_v => .or (.guardN false y_v)
                      (.or (translateL2 ((env0.update xVar x_v).update yVar y_v) env1 prec).neg
                        (Ψ y_v))))
                      (Ψ x_v).neg)) := by
                simp only [Prog_neg, L2.progForm, translateL2, InfForm.neg, Bool.not_false]
                congr 1; funext x_v; congr 1; congr 1; congr 1
                congr 1; funext y_v; congr 1; congr 1
                · simp [InfForm.neg_neg]
                · simp only [InfForm.neg_neg]
                  rw [translateL2_subst0 ψ ((env0.update xVar x_v).update yVar y_v) env1 hs]
                  have hevy : (PA.Term.var yVar).eval ((env0.update xVar x_v).update yVar y_v) = y_v := by
                    simp [PA.Term.eval, PA.Env.update]
                  rw [hevy]
                  refine translateL2_congr ψ ?_ (fun _ _ => rfl)
                  intro v hv
                  unfold PA.Env.update
                  by_cases hvx : v = xVar
                  · simp [hvx]
                  · simp only [hvx, ↓reduceIte]
                    have hv_ne_y : v ≠ yVar := fun hh => hy (hh ▸ hv)
                    simp [hv_ne_y]
              have hProg_mem_Δ : Prog_neg ∈ Δ_m :=
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ hProg_neg))
              rw [hProg_shape] at hProg_mem_Δ
              refine inf_ex0_tower rules m (by omega) hProg_mem_Δ ?_
              refine inf_and_tower rules (by omega) (by omega) List.mem_cons_self ?_ ?_
              · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · refine inf_and_tower rules (by omega) (by omega) List.mem_cons_self ?_ ?_
                · -- Prove `∀⁰ y_v, ¬N(y_v) ∨ ¬prec^N(y_v, m) ∨ Ψ y_v` from `U_neg`!
                  refine inf_all0_tower rules (by omega) List.mem_cons_self (fun y_v => ?_)
                  refine inf_or_tower rules (by omega) List.mem_cons_self ?_
                  refine inf_or_tower rules (by omega)
                    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
                  -- Unfold `U_neg` (`substPosP S G (unfoldSetCode S (.num m))` negated) and instantiate at `y_v`!
                  have hU_eq : U_neg = .ex0 (fun y =>
                      .and (.guardN true y)
                        (.and (translateL2 ((env0.update xVar m).update yVar y) env1 prec)
                          (.and (.guardN true y) (Ψ y).neg))) := by
                    have h_unf : substPosP S G (unfoldSetCode S (.num m)) =
                        .all0 (fun y => .or (.guardN false y)
                          (.or (translateL2 ((env0.update xVar m).update yVar y) env1 prec).neg
                            (.or (.guardN false y) (Ψ y)))) := by
                      change substPosP S G
                        (.all0 (fun y => .or (.guardN false y)
                          (.or (evalArithBounded (((lookupNum ρ).update xVar m).update yVar y) σ false prec)
                            (.atomP true S (.num y))))) = _
                      simp only [substPosP, ↓reduceIte]
                      congr 1; funext y; congr 1; congr 1
                      have hnot : ¬ MentionsSet S
                          (evalArithBounded (((lookupNum ρ).update xVar m).update yVar y) σ false prec) := by
                        refine evalArithBounded_not_mentions ?_ prec _ false
                        rw [hS_stg]; omega
                      rw [substPosP_id_of_not_mentions hnot, h_prec_eq m y (env1 XVar)]
                      have h_id_env : env1.update XVar (env1 XVar) = env1 := by
                        funext Z; unfold CodeSetEnv.update; by_cases hZ : Z = XVar <;> simp [hZ]
                      rw [h_id_env]
                    simp [U_neg, h_unf, InfForm.neg]
                  have hU_mem : U_neg ∈
                      (translateL2 ((env0.update xVar m).update yVar y_v) env1 prec).neg ::
                      Ψ y_v ::
                      InfForm.guardN false y_v ::
                      InfForm.or (translateL2 ((env0.update xVar m).update yVar y_v) env1 prec).neg (Ψ y_v) ::
                      InfForm.or (.guardN false y_v)
                        (.or (translateL2 ((env0.update xVar m).update yVar y_v) env1 prec).neg (Ψ y_v)) ::
                      InfForm.all0 (fun y => .or (.guardN false y)
                        (.or (translateL2 ((env0.update xVar m).update yVar y) env1 prec).neg (Ψ y))) ::
                      InfForm.and (.all0 (fun y => .or (.guardN false y)
                        (.or (translateL2 ((env0.update xVar m).update yVar y) env1 prec).neg (Ψ y))))
                        (Ψ m).neg ::
                      InfForm.and (.guardN true m)
                        (.and (.all0 (fun y => .or (.guardN false y)
                          (.or (translateL2 ((env0.update xVar m).update yVar y) env1 prec).neg (Ψ y))))
                          (Ψ m).neg) :: Δ_m := by
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
                  rw [hU_eq] at hU_mem
                  let d_leaf := 2 * (l2Rank prec + l2Rank ψ) + 1
                  refine inf_mono_tower rules (d1 := d_leaf + 4) (by omega) ?_
                  refine inf_ex0_tower rules (d := d_leaf + 3) y_v (by omega) hU_mem ?_
                  refine inf_and_tower rules (d := d_leaf + 2) (by omega) (by omega) List.mem_cons_self ?_ ?_
                  · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                  · refine inf_and_tower rules (d := d_leaf + 1) (by omega) (by omega) List.mem_cons_self ?_ ?_
                    · exact inf_mono_tower rules (d1 := 2 * l2Rank prec + 1) (by omega)
                        (tautology rules
                          (RankLe_translateL2 prec ((env0.update xVar m).update yVar y_v) env1) (by omega)
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ List.mem_cons_self)))
                          List.mem_cons_self)
                    · refine inf_and_tower rules (d := d_leaf) (by omega) (by omega) List.mem_cons_self ?_ ?_
                      · exact .axN (hasOmega_towerOmega (by omega)) List.mem_cons_self
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self))))))
                      · exact inf_mono_tower rules (d1 := 2 * l2Rank ψ + 1) (by omega)
                          (tautology rules
                            (RankLe_translateL2 ψ (env0.update xVar y_v) env1) (by omega)
                            List.mem_cons_self
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
                · -- Prove `(Ψ m).neg` against `Ψ m ∈ Δ_m`!
                  exact inf_mono_tower rules (d1 := 2 * l2Rank ψ + 1) (by omega)
                    (tautology rules
                      (RankLe_translateL2 ψ (env0.update xVar m) env1) (by omega)
                      List.mem_cons_self
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      -- Combine `br_stg`, `br_progS`, `br_exn` into `WF_neg ∈ Γ_n`!
      have hWF_mem_n : WF_neg ∈ Γ_n := hWF_neg
      rw [hWF_shape] at hWF_mem_n
      refine inf_mono_tower rules (d1 := d_br + 3) (by omega) ?_
      refine inf_ex1_tower rules (d := d_br + 2) S (by omega) hWF_mem_n ?_
      refine inf_and_tower rules (d := d_br + 1) (by omega) (by omega) List.mem_cons_self
        (inf_mono_tower rules (by omega)
          (weaken_ctx rules br_stg (subCtx_insert_second_bi _ _ _))) ?_
      refine inf_and_tower rules (d := d_br) (by omega) (by omega) List.mem_cons_self
        (weaken_ctx rules br_progS (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
        (weaken_ctx rules br_exn (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
    exact weaken_ctx rules h_inner (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hm
      · rw [← hbi_eq]; exact List.mem_cons_of_mem _ hmem
      · exact hm)
  have hcut := inf_cutN_tower rules (by omega) (d := D_total - 1) (by omega) hd_stgS hd_main
  have hD_eq : D_total - 1 + 1 = D_total := by omega
  rwa [hD_eq] at hcut
where
  subCtx_insert_second_bi (A B : InfForm) (Δ : List InfForm) :
      SubCtx (A :: Δ) (A :: B :: Δ) := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

end BuchholzOrdinals.ProofTheory


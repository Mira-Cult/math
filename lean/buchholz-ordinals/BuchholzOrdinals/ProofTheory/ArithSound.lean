import BuchholzOrdinals.ProofTheory.GuardN

/-!
# Arithmetic Soundness (`§4.7`) and Bounded `Σ⁰₁` Witness Extraction

Proves Buchholz's Arithmetic Soundness & Witness Bounding theorem (`§4.7`) directly
on cut-free (`r = 0`) derivations `InfProof 0 a K Γ` using `OrdRules` (`R (dNat 0 a) x`):
1. `EvalOut B F`: covariant existential witness evaluation at numeric bound `B`.
2. `ValidAt x F`: input-validity invariant at age `x`, including guarded existentials
   `ValidAt.guardAnd` (`∃ t, N(t) ∧ B(t)`) and bounded universals `ValidAt.bAll0`.
3. `arith_soundness`: every `InfProof 0 a K Γ` (`4 ≤ K ≤ x`, `∀ F ∈ Γ, ValidAt x F`)
   satisfies some `F ∈ Γ` at bound `R (dNat 0 a) x`, collapsing `omegaRule` nodes at
   stage `i ≥ 1` via `collapse_infProof` + `OrdRules.R_d0_typed_capture`.
4. `IsBoundedBody`: clean syntactic grammar covering both `markedBeepAtForm` and
   `markedSeenByForm`, connecting `ValidAt` and `EvalOut` directly to `Spec.PA.Form.holds`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Output Evaluation (`EvalOut`) and Input Validity (`ValidAt`) -/

/-- Covariant existential evaluation of `IsPos 0` formulas against numeric bound `B`. -/
def EvalOut (B : Nat) : InfForm → Prop
  | .lit b          => b = true
  | .guardN true m  => 2 * m + 2 < B
  | .guardN false _ => False
  | .atomP _ _ _    => False
  | .and A C        => EvalOut B A ∧ EvalOut B C
  | .or  A C        => EvalOut B A ∨ EvalOut B C
  | .ex0 f          => ∃ n : Nat, EvalOut B (f n)
  | .all0 f         => ∀ n : Nat, EvalOut B (f n)
  | .all1 _         => False
  | .ex1  _         => False

theorem EvalOut_mono {B1 B2 : Nat} (hle : B1 ≤ B2) :
    {F : InfForm} → EvalOut B1 F → EvalOut B2 F
  | .lit _, h          => h
  | .guardN true _, h  => Nat.lt_of_lt_of_le h hle
  | .guardN false _, h => nomatch h
  | .atomP _ _ _, h    => nomatch h
  | .and _ _, ⟨h1, h2⟩ => ⟨EvalOut_mono hle h1, EvalOut_mono hle h2⟩
  | .or _ _, .inl h1   => .inl (EvalOut_mono hle h1)
  | .or _ _, .inr h2   => .inr (EvalOut_mono hle h2)
  | .ex0 _, ⟨n, hn⟩    => ⟨n, EvalOut_mono hle hn⟩
  | .all0 _, hf        => fun n => EvalOut_mono hle (hf n)
  | .all1 _, h         => nomatch h
  | .ex1 _, h          => nomatch h

/-- Input validity at Hydra age parameter `x` for `IsPos 0` sequent formulas. -/
inductive ValidAt : Nat → InfForm → Prop where
  | lit {x : Nat} (b : Bool) : ValidAt x (.lit b)
  | guardN_pos {x : Nat} (m : Nat) : ValidAt x (.guardN true m)
  | guardN_neg {x m : Nat} : 2 * m + 2 ≤ x → ValidAt x (.guardN false m)
  | and {x : Nat} {A B : InfForm} : ValidAt x A → ValidAt x B → ValidAt x (.and A B)
  | guardAnd {x : Nat} (t : Nat) {B : InfForm} :
      (∀ y : Nat, 2 * t + 2 ≤ y → ValidAt y B) →
      ValidAt x (.and (.guardN true t) B)
  | or {x : Nat} {A B : InfForm} : ValidAt x A → ValidAt x B → ValidAt x (.or A B)
  | ex0 {x : Nat} {f : Nat → InfForm} : (∀ n : Nat, ValidAt x (f n)) → ValidAt x (.ex0 f)
  | bAll0 {x : Nat} (m : Nat) {g : Nat → InfForm} :
      2 * m + 2 ≤ x →
      (∀ v : Nat, IsPos 0 (g v)) →
      (∀ v : Nat, v < m → ValidAt x (g v)) →
      ValidAt x (.all0 (fun v => .or (.guardN false v) (.or (.lit (!decide (v < m))) (g v))))

theorem ValidAt_mono {x : Nat} {F : InfForm} (h : ValidAt x F) :
    ∀ {z : Nat}, x ≤ z → ValidAt z F := by
  induction h with
  | lit b => intro _ _; exact .lit b
  | guardN_pos m => intro _ _; exact .guardN_pos m
  | guardN_neg hm => intro _ hxz; exact .guardN_neg (Nat.le_trans hm hxz)
  | and _ _ ihA ihB => intro _ hxz; exact .and (ihA hxz) (ihB hxz)
  | guardAnd t hB => intro _ _; exact .guardAnd t hB
  | or _ _ ihA ihB => intro _ hxz; exact .or (ihA hxz) (ihB hxz)
  | ex0 _ ihf => intro _ hxz; exact .ex0 (fun n => ihf n hxz)
  | bAll0 m hm hpos _ ihg =>
    intro _ hxz
    exact .bAll0 m (Nat.le_trans hm hxz) hpos (fun v hv => ihg v hv hxz)

theorem validAt_isPos_zero {x : Nat} {F : InfForm} (h : ValidAt x F) : IsPos 0 F := by
  induction h with
  | lit _ => trivial
  | guardN_pos _ => trivial
  | guardN_neg _ => trivial
  | and _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | guardAnd t _ ihB => exact ⟨trivial, ihB (2 * t + 2) (Nat.le_refl _)⟩
  | or _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | ex0 _ ihf => exact ihf
  | bAll0 _ _ hpos _ => exact fun v => ⟨trivial, trivial, hpos v⟩

theorem maxNegGuard_le_of_validAt {x : Nat} :
    {Γ : List InfForm} → (∀ F ∈ Γ, ValidAt x F) → maxNegGuard Γ ≤ x
  | [], _ => Nat.zero_le x
  | hd :: tl, hΓ => by
    have ih := maxNegGuard_le_of_validAt (fun F hF => hΓ F (List.mem_cons_of_mem _ hF))
    cases hd with
    | guardN pos m =>
      cases pos with
      | true => simpa [maxNegGuard] using ih
      | false =>
        cases hΓ (.guardN false m) List.mem_cons_self with
        | guardN_neg hm =>
          simp only [maxNegGuard]
          exact Nat.max_le.mpr ⟨hm, ih⟩
    | _ => simpa [maxNegGuard] using ih

theorem seqK_le_of_validAt [HydraRule] {K x : Nat} {Γ : List InfForm}
    (hKx : K ≤ x) (hΓ : ∀ F ∈ Γ, ValidAt x F) : seqK K Γ ≤ x :=
  Nat.max_le.mpr ⟨hKx, maxNegGuard_le_of_validAt hΓ⟩

/-! ## 2. `R (dNat 0 _)` Monotonicity Helpers and Arithmetic Soundness (`§4.7`) -/

private theorem R_d0_ge_self [HydraRule] (rules : OrdRules) (a : OT) (x : Nat) :
    x ≤ R (dNat 0 a) x :=
  rules.R_ge_self x (inT0_dNat_zero a)

private theorem R_d0_pos_omega [HydraRule] (rules : OrdRules) {a : OT} (ha : HasOmega a) (x : Nat) :
    x + 1 ≤ R (dNat 0 a) x :=
  rules.R_pos_omega x (inT0_dNat_zero a) (hasOmega_dNat ha)

private theorem R_d0_mono_arg [HydraRule] (rules : OrdRules) (a : OT) {x y : Nat}
    (hx : 1 ≤ x) (hxy : x ≤ y) : R (dNat 0 a) x ≤ R (dNat 0 a) y :=
  rules.R_mono_arg (inT0_dNat_zero a) hx hxy

private theorem R_d0_mono_leK [HydraRule] (rules : OrdRules) {b a : OT} {k x : Nat}
    (hk : 1 ≤ k) (hkx : k ≤ x) (hle : LeK k b a) :
    R (dNat 0 b) x ≤ R (dNat 0 a) x :=
  rules.R_mono_leK (inT0_dNat_zero b) (inT0_dNat_zero a) hk hkx (rules.leK_D_mono (.fin 0) hle)

private theorem R_d0_mono_seqK [HydraRule] (rules : OrdRules) {b a : OT} {K x : Nat} {Δ : List InfForm}
    (hK : 4 ≤ K) (hkx : seqK K Δ ≤ x) (hle : LeK (seqK K Δ) b a) :
    R (dNat 0 b) x ≤ R (dNat 0 a) x :=
  R_d0_mono_leK rules (Nat.le_trans (by omega) (le_seqK_left K Δ)) hkx hle

private theorem R_d0_le_succ [HydraRule] (rules : OrdRules) (b : OT) {x : Nat} (hx : 1 ≤ x) :
    R (dNat 0 b) x ≤ R (dNat 0 (b ++ oneOT)) x := by
  calc R (dNat 0 b) x
    _ ≤ R (dNat 0 b) (R (dNat 0 b) x) := R_d0_mono_arg rules b hx (R_d0_ge_self rules b x)
    _ = R (dNat 0 (b ++ oneOT)) x := (rules.R_d0_succ b x).symm

/-- Buchholz `§4.7` Arithmetic Soundness & Witness Bounding on `InfProof 0 a K Γ`. -/
theorem arith_soundness [HydraRule] (rules : OrdRules) {a : OT} {K : Nat} {Γ : List InfForm}
    (hd : InfProof 0 a K Γ) :
    4 ≤ K → ∀ {x : Nat}, K ≤ x → (∀ F ∈ Γ, ValidAt x F) →
    ∃ F ∈ Γ, EvalOut (R (dNat 0 a) x) F := by
  induction hd with
  | axLit _ hm =>
    intro _ _ _ _
    exact ⟨.lit true, hm, rfl⟩
  | @axAtom _ _ S e _ _ hp _ =>
    intro _ _ _ hΓ
    have hpos : IsPos 0 (.atomP true S e) := validAt_isPos_zero (hΓ _ hp)
    exact absurd hpos (by have := stg_pos S; unfold IsPos; omega)
  | @axN0 a0 _ _ ha hm =>
    intro hK x hKx _
    have hlt : 2 * 0 + 2 < R (dNat 0 a0) x := by
      have := R_d0_pos_omega rules ha x
      omega
    exact ⟨.guardN true 0, hm, hlt⟩
  | @axN a0 _ m _ ha hp hn =>
    intro _ x _ hΓ
    cases hΓ _ hn with
    | guardN_neg hm_le =>
      have hlt : 2 * m + 2 < R (dNat 0 a0) x := by
        have := R_d0_pos_omega rules ha x
        omega
      exact ⟨.guardN true m, hp, hlt⟩
  | @stepN a0 b0 K0 m Γ0 hm hle d_b ih =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    have hΓ' : ∀ F ∈ InfForm.guardN true m :: Γ0, ValidAt x F := fun F hF => by
      rcases List.mem_cons.mp hF with rfl | hmg
      · exact .guardN_pos m
      · exact hΓ F hmg
    obtain ⟨F, hF_mem, hF_ev⟩ := ih hK hKx hΓ'
    have hR_step : R (dNat 0 b0) x + 3 ≤ R (dNat 0 a0) x := by
      calc R (dNat 0 b0) x + 3
        _ ≤ R (dNat 0 (b0 ++ twoOT)) x := rules.R_d0_succ2_ge x (hasOmega_infProof rules d_b)
        _ ≤ R (dNat 0 a0) x := R_d0_mono_seqK rules hK hk_le hle
    rcases List.mem_cons.mp hF_mem with rfl | hmg
    · refine ⟨.guardN true (m + 1), hm, ?_⟩
      change 2 * m + 2 < R (dNat 0 b0) x at hF_ev
      change 2 * (m + 1) + 2 < R (dNat 0 a0) x
      omega
    · exact ⟨F, hmg, EvalOut_mono (by omega) hF_ev⟩
  | @stepP _ _ _ S e _ hm _ _ _ =>
    intro _ _ _ hΓ
    have hpos : IsPos 0 (.atomP true S e) := validAt_isPos_zero (hΓ _ hm)
    exact absurd hpos (by have := stg_pos S; unfold IsPos; omega)
  | @and a0 b0 b1 b2 K0 A B Γ0 hm _ hle1 hle2 hle _ _ ih1 ih2 =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    have hx1 : 1 ≤ x := by omega
    have hR_b_a : R (dNat 0 (b0 ++ oneOT)) x ≤ R (dNat 0 a0) x :=
      R_d0_mono_seqK rules hK hk_le hle
    have hAB : ValidAt x (.and A B) := hΓ _ hm
    have hRun : ValidAt x A ∧ (∀ y : Nat, x ≤ y → EvalOut y A → ValidAt y B) := by
      cases hAB with
      | and hA hB =>
        exact ⟨hA, fun y hxy _ => ValidAt_mono hB hxy⟩
      | guardAnd t hB_fn =>
        exact ⟨.guardN_pos t, fun _ _ hEv => hB_fn _ (Nat.le_of_lt hEv)⟩
    have hΓ1 : ∀ F ∈ A :: Γ0, ValidAt x F := fun F hF => by
      rcases List.mem_cons.mp hF with rfl | hmg
      · exact hRun.1
      · exact hΓ F hmg
    have hk1_le : seqK K0 (A :: Γ0) ≤ x := seqK_le_of_validAt hKx hΓ1
    have hR_b1_b : R (dNat 0 b1) x ≤ R (dNat 0 b0) x :=
      R_d0_mono_seqK rules hK hk1_le hle1
    obtain ⟨F1, hF1_mem, hF1_ev⟩ := ih1 hK hKx hΓ1
    rcases List.mem_cons.mp hF1_mem with rfl | hmg1
    · let y := R (dNat 0 b1) x
      have hxy : x ≤ y := R_d0_ge_self rules b1 x
      have hKy : K0 ≤ y := Nat.le_trans hKx hxy
      have hy1 : 1 ≤ y := by omega
      have hB_y : ValidAt y B := hRun.2 y hxy hF1_ev
      have hΓ2 : ∀ F ∈ B :: Γ0, ValidAt y F := fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hmg
        · exact hB_y
        · exact ValidAt_mono (hΓ F hmg) hxy
      have hk2_le : seqK K0 (B :: Γ0) ≤ y := seqK_le_of_validAt hKy hΓ2
      have hR_b2_a : R (dNat 0 b2) y ≤ R (dNat 0 a0) x := by
        calc R (dNat 0 b2) y
          _ ≤ R (dNat 0 b0) y := R_d0_mono_seqK rules hK hk2_le hle2
          _ ≤ R (dNat 0 b0) (R (dNat 0 b0) x) := R_d0_mono_arg rules b0 hy1 hR_b1_b
          _ = R (dNat 0 (b0 ++ oneOT)) x := (rules.R_d0_succ b0 x).symm
          _ ≤ R (dNat 0 a0) x := hR_b_a
      have hy_le_a : y ≤ R (dNat 0 a0) x :=
        Nat.le_trans (R_d0_ge_self rules b2 y) hR_b2_a
      obtain ⟨F2, hF2_mem, hF2_ev⟩ := ih2 hK hKy hΓ2
      rcases List.mem_cons.mp hF2_mem with rfl | hmg2
      · exact ⟨_, hm, EvalOut_mono hy_le_a hF1_ev, EvalOut_mono hR_b2_a hF2_ev⟩
      · exact ⟨F2, hmg2, EvalOut_mono hR_b2_a hF2_ev⟩
    · have hR_b1_a : R (dNat 0 b1) x ≤ R (dNat 0 a0) x :=
        Nat.le_trans hR_b1_b (Nat.le_trans (R_d0_le_succ rules b0 hx1) hR_b_a)
      exact ⟨F1, hmg1, EvalOut_mono hR_b1_a hF1_ev⟩
  | @or a0 b0 K0 A B Γ0 hm hle _ ih =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    have hR_le : R (dNat 0 b0) x ≤ R (dNat 0 a0) x :=
      Nat.le_trans (R_d0_le_succ rules b0 (by omega))
        (R_d0_mono_seqK rules hK hk_le hle)
    have hAB_val : ValidAt x (.or A B) := hΓ _ hm
    cases hAB_val with
    | or hA hB =>
      have hΓ' : ∀ F ∈ A :: B :: Γ0, ValidAt x F := fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hx1
        · exact hA
        · rcases List.mem_cons.mp hx1 with rfl | hmg
          · exact hB
          · exact hΓ F hmg
      obtain ⟨F, hF_mem, hF_ev⟩ := ih hK hKx hΓ'
      have hF_ev' := EvalOut_mono hR_le hF_ev
      rcases List.mem_cons.mp hF_mem with rfl | hx1
      · exact ⟨_, hm, .inl hF_ev'⟩
      · rcases List.mem_cons.mp hx1 with rfl | hmg
        · exact ⟨_, hm, .inr hF_ev'⟩
        · exact ⟨F, hmg, hF_ev'⟩
  | @all0 a0 b_fn K0 f Γ0 hm hle _ ih =>
    intro hK x hKx hΓ
    by_cases hEx : ∃ H ∈ Γ0, EvalOut (R (dNat 0 a0) x) H
    · exact hEx
    · have hf_val : ValidAt x (.all0 f) := hΓ _ hm
      cases hf_val with
      | @bAll0 _ m g hm_le _ hg =>
        refine ⟨_, hm, fun v => ?_⟩
        by_cases hv : v < m
        · have hfv_val : ValidAt x (.or (.guardN false v) (.or (.lit (!decide (v < m))) (g v))) :=
            .or (.guardN_neg (by omega)) (.or (.lit _) (hg v hv))
          have hΓ_v : ∀ F ∈ InfForm.or (.guardN false v)
              (.or (.lit (!decide (v < m))) (g v)) :: Γ0, ValidAt x F := fun F hF => by
            rcases List.mem_cons.mp hF with rfl | hmg
            · exact hfv_val
            · exact hΓ F hmg
          have hk_v : seqK K0 (InfForm.or (.guardN false v)
              (.or (.lit (!decide (v < m))) (g v)) :: Γ0) ≤ x :=
            seqK_le_of_validAt hKx hΓ_v
          have hR_v : R (dNat 0 (b_fn v)) x ≤ R (dNat 0 a0) x :=
            Nat.le_trans (R_d0_le_succ rules (b_fn v) (by omega))
              (R_d0_mono_seqK rules hK hk_v (hle v))
          obtain ⟨H, hH_mem, hH_ev⟩ := ih v hK hKx hΓ_v
          have hH_ev' := EvalOut_mono hR_v hH_ev
          rcases List.mem_cons.mp hH_mem with rfl | hmg
          · exact hH_ev'
          · exact absurd ⟨H, hmg, hH_ev'⟩ hEx
        · have hdec : (!decide (v < m)) = true := by simp [hv]
          exact .inr (.inl hdec)
  | @ex0 a0 b0 K0 n f Γ0 hm hle _ ih =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    have hR_le : R (dNat 0 b0) x ≤ R (dNat 0 a0) x :=
      Nat.le_trans (R_d0_le_succ rules b0 (by omega))
        (R_d0_mono_seqK rules hK hk_le hle)
    have hf_val : ValidAt x (.ex0 f) := hΓ _ hm
    cases hf_val with
    | ex0 hf =>
      have hΓ' : ∀ F ∈ f n :: Γ0, ValidAt x F := fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hmg
        · exact hf n
        · exact hΓ F hmg
      obtain ⟨F, hF_mem, hF_ev⟩ := ih hK hKx hΓ'
      have hF_ev' := EvalOut_mono hR_le hF_ev
      rcases List.mem_cons.mp hF_mem with rfl | hmg
      · exact ⟨_, hm, n, hF_ev'⟩
      · exact ⟨F, hmg, hF_ev'⟩
  | all1 hm _ _ _ =>
    intro _ _ _ hΓ
    exact nomatch (validAt_isPos_zero (hΓ _ hm))
  | ex1 hm _ _ _ =>
    intro _ _ _ hΓ
    exact nomatch (validAt_isPos_zero (hΓ _ hm))
  | @cutN a0 b0 b1 b2 K0 j Γ0 _ hle1 hle2 hle _ _ ih1 ih2 =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    have hx1 : 1 ≤ x := by omega
    have hR_b_a : R (dNat 0 (b0 ++ oneOT)) x ≤ R (dNat 0 a0) x :=
      R_d0_mono_seqK rules hK hk_le hle
    have hR_b1_b : R (dNat 0 b1) x ≤ R (dNat 0 b0) x :=
      R_d0_mono_seqK rules hK hk_le hle1
    have hΓ1 : ∀ F ∈ InfForm.guardN true j :: Γ0, ValidAt x F := fun F hF => by
      rcases List.mem_cons.mp hF with rfl | hmg
      · exact .guardN_pos j
      · exact hΓ F hmg
    obtain ⟨F1, hF1_mem, hF1_ev⟩ := ih1 hK hKx hΓ1
    rcases List.mem_cons.mp hF1_mem with rfl | hmg1
    · let y := R (dNat 0 b1) x
      have hxy : x ≤ y := R_d0_ge_self rules b1 x
      have hKy : K0 ≤ y := Nat.le_trans hKx hxy
      have hy1 : 1 ≤ y := by omega
      have hj_le : 2 * j + 2 ≤ y := Nat.le_of_lt hF1_ev
      have hΓ2 : ∀ F ∈ InfForm.guardN false j :: Γ0, ValidAt y F := fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hmg
        · exact .guardN_neg hj_le
        · exact ValidAt_mono (hΓ F hmg) hxy
      have hk2_le : seqK K0 (InfForm.guardN false j :: Γ0) ≤ y :=
        seqK_le_of_validAt hKy hΓ2
      have hR_b2_a : R (dNat 0 b2) y ≤ R (dNat 0 a0) x := by
        calc R (dNat 0 b2) y
          _ ≤ R (dNat 0 b0) y := R_d0_mono_seqK rules hK hk2_le hle2
          _ ≤ R (dNat 0 b0) (R (dNat 0 b0) x) := R_d0_mono_arg rules b0 hy1 hR_b1_b
          _ = R (dNat 0 (b0 ++ oneOT)) x := (rules.R_d0_succ b0 x).symm
          _ ≤ R (dNat 0 a0) x := hR_b_a
      obtain ⟨F2, hF2_mem, hF2_ev⟩ := ih2 hK hKy hΓ2
      rcases List.mem_cons.mp hF2_mem with rfl | hmg2
      · exact nomatch hF2_ev
      · exact ⟨F2, hmg2, EvalOut_mono hR_b2_a hF2_ev⟩
    · have hR_b1_a : R (dNat 0 b1) x ≤ R (dNat 0 a0) x :=
        Nat.le_trans hR_b1_b (Nat.le_trans (R_d0_le_succ rules b0 hx1) hR_b_a)
      exact ⟨F1, hmg1, EvalOut_mono hR_b1_a hF1_ev⟩
  | cut hr' _ _ _ _ _ _ _ _ _ =>
    exact nomatch hr'
  | @sub a0 b0 K0 Γ0 hle _ ih =>
    intro hK x hKx hΓ
    have hk_le : seqK K0 Γ0 ≤ x := seqK_le_of_validAt hKx hΓ
    obtain ⟨F, hF_mem, hF_ev⟩ := ih hK hKx hΓ
    exact ⟨F, hF_mem, EvalOut_mono (R_d0_mono_seqK rules hK hk_le hle) hF_ev⟩
  | @omegaRule a0 K0 i _ Δ_om Γ0 hdom hOm hΔ hd_maj _ _ ih_min =>
    intro hK x hKx hΓ
    have hΓ_i : ∀ F ∈ Γ0, IsPos i F :=
      fun F hF => IsPos_mono (Nat.zero_le i) (validAt_isPos_zero (hΓ F hF))
    have hΔΓ_i : ∀ F ∈ Δ_om ++ Γ0, IsPos i F := fun F hF => by
      rcases List.mem_append.mp hF with hl | hr
      · exact hΔ F hl
      · exact hΓ_i F hr
    have hcf_z : CFProof i (dNat (2 * i) (subTypedOT [] a0)) K0 (Δ_om ++ Γ0) :=
      collapse_infProof rules hd_maj (by omega) i hΔΓ_i
    have hΓΓ_x : ∀ F ∈ Γ0 ++ Γ0, ValidAt x F := fun F hF => by
      rcases List.mem_append.mp hF with hl | hr <;> exact hΓ F ‹_›
    obtain ⟨F, hF_mem, hF_ev⟩ := ih_min (dNat (2 * i) (subTypedOT [] a0)) Γ0 K0
      (Nat.le_refl K0) (inT_dNat_self (2 * i) _) (hasOmega_dNat hOm) hΓ_i hcf_z hK hKx hΓΓ_x
    have hCap : R (dNat 0 a0) x =
        R (dNat 0 (subTypedOT (dNat (2 * i) (subTypedOT [] a0)) a0)) x :=
      rules.R_d0_typed_capture x hdom (hasOmega_nonempty hOm)
    rw [← hCap] at hF_ev
    rcases List.mem_append.mp hF_mem with hl | hr <;> exact ⟨F, ‹_›, hF_ev⟩

/-! ## 3. First-Order `PA` Bounded-Body Grammar & `holds` Extraction -/

theorem isPos0_ofPA : (p : PA.Form) → (env0 : PA.Env) → (env1 : CodeSetEnv) →
    IsPos 0 (translateL2 env0 env1 (L2.ofPA p))
  | .eq _ _, _, _ => trivial
  | .lt _ _, _, _ => trivial
  | .neg p, env0, env1 => by
    -- Wait: check `IsPos 0 F.neg`! Let's prove `isPos0_neg` first!
    exact isPos0_neg (isPos0_ofPA p env0 env1)
  | .imp p q, env0, env1 =>
    ⟨isPos0_neg (isPos0_ofPA p env0 env1), isPos0_ofPA q env0 env1⟩
  | .all x p, env0, env1 =>
    fun n => ⟨trivial, isPos0_ofPA p (env0.update x n) env1⟩
where
  isPos0_neg : {F : InfForm} → IsPos 0 F → IsPos 0 F.neg
    | .lit _, _ => trivial
    | .guardN _ _, _ => trivial
    | .atomP true S _, h => by unfold IsPos at h; have := stg_pos S; omega
    | .atomP false _ _, h => nomatch h
    | .and _ _, ⟨h1, h2⟩ => ⟨isPos0_neg h1, isPos0_neg h2⟩
    | .or _ _, ⟨h1, h2⟩ => ⟨isPos0_neg h1, isPos0_neg h2⟩
    | .all0 _, hf => fun n => isPos0_neg (hf n)
    | .ex0 _, hf => fun n => isPos0_neg (hf n)
    | .all1 _, h => nomatch h
    | .ex1 _, h => nomatch h

/-- Bounded-universal `Σ⁰₁` matrix grammar parameterized by outer existential time variable `tVar`. -/
inductive IsBoundedBody (tVar : Nat) : PA.Form → Prop where
  | eq (t u : PA.Term) : IsBoundedBody tVar (.eq t u)
  | lt (t u : PA.Term) : IsBoundedBody tVar (.lt t u)
  | neg_eq (t u : PA.Term) : IsBoundedBody tVar (.neg (.eq t u))
  | and {p q : PA.Form} : IsBoundedBody tVar p → IsBoundedBody tVar q → IsBoundedBody tVar (.and p q)
  | or {p q : PA.Form} : IsBoundedBody tVar p → IsBoundedBody tVar q → IsBoundedBody tVar (.or p q)
  | ex (z : Nat) {p : PA.Form} : z ≠ tVar → IsBoundedBody tVar p → IsBoundedBody tVar (.ex z p)
  | bAll_var (z : Nat) {p : PA.Form} : z ≠ tVar → IsBoundedBody tVar p →
      IsBoundedBody tVar (.bAll z (.var tVar) p)

theorem translateL2_ofPA_and (p q : PA.Form) (env0 : PA.Env) (env1 : CodeSetEnv) :
    translateL2 env0 env1 (L2.ofPA (.and p q)) =
      .and (translateL2 env0 env1 (L2.ofPA p)) (translateL2 env0 env1 (L2.ofPA q)) := by
  simp [PA.Form.and, L2.ofPA, translateL2, InfForm.neg]

theorem translateL2_ofPA_or (p q : PA.Form) (env0 : PA.Env) (env1 : CodeSetEnv) :
    translateL2 env0 env1 (L2.ofPA (.or p q)) =
      .or (translateL2 env0 env1 (L2.ofPA p)) (translateL2 env0 env1 (L2.ofPA q)) := by
  simp [PA.Form.or, L2.ofPA, translateL2]

theorem translateL2_ofPA_ex (z : Nat) (p : PA.Form) (env0 : PA.Env) (env1 : CodeSetEnv) :
    translateL2 env0 env1 (L2.ofPA (.ex z p)) =
      .ex0 (fun v => .and (.guardN true v)
        (translateL2 (env0.update z v) env1 (L2.ofPA p))) := by
  simp [PA.Form.ex, L2.ofPA, translateL2, InfForm.neg]

theorem translateL2_ofPA_bAll_var (z tVar : Nat) (hz : z ≠ tVar) (p : PA.Form)
    (env0 : PA.Env) (env1 : CodeSetEnv) :
    translateL2 env0 env1 (L2.ofPA (.bAll z (.var tVar) p)) =
      .all0 (fun v => .or (.guardN false v)
        (.or (.lit (!decide (v < env0 tVar)))
          (translateL2 (env0.update z v) env1 (L2.ofPA p)))) := by
  simp only [PA.Form.bAll, L2.ofPA, translateL2, InfForm.neg]
  congr 1; funext v; congr 1; congr 1
  simp [PA.Term.eval, PA.Env.update, Ne.symm hz]

theorem validAt_of_isBoundedBody [HydraRule] {tVar : Nat} {Q : PA.Form} (hQ : IsBoundedBody tVar Q) :
    ∀ (env0 : PA.Env) (env1 : CodeSetEnv) {y : Nat},
    2 * env0 tVar + 2 ≤ y → ValidAt y (translateL2 env0 env1 (L2.ofPA Q)) := by
  induction hQ with
  | eq t u => intro env0 env1 _ _; exact .lit _
  | lt t u => intro env0 env1 _ _; exact .lit _
  | neg_eq t u => intro env0 env1 _ _; exact .lit _
  | and _ _ ihp ihq =>
    intro env0 env1 y hy
    rw [translateL2_ofPA_and]
    exact .and (ihp env0 env1 hy) (ihq env0 env1 hy)
  | or _ _ ihp ihq =>
    intro env0 env1 y hy
    rw [translateL2_ofPA_or]
    exact .or (ihp env0 env1 hy) (ihq env0 env1 hy)
  | ex z hzne _ ihp =>
    intro env0 env1 y hy
    rw [translateL2_ofPA_ex]
    refine .ex0 (fun v => .and (.guardN_pos v) (ihp (env0.update z v) env1 ?_))
    simpa [PA.Env.update, Ne.symm hzne] using hy
  | @bAll_var z p hzne _ ihp =>
    intro env0 env1 y hy
    rw [translateL2_ofPA_bAll_var z tVar hzne p env0 env1]
    refine .bAll0 (env0 tVar) hy (fun v => isPos0_ofPA p _ _) (fun v _ => ihp (env0.update z v) env1 ?_)
    simpa [PA.Env.update, Ne.symm hzne] using hy

theorem holds_of_evalOut_isBoundedBody [HydraRule] {tVar : Nat} {Q : PA.Form} (hQ : IsBoundedBody tVar Q) :
    ∀ {B : Nat} (env0 : PA.Env) (env1 : CodeSetEnv),
    EvalOut B (translateL2 env0 env1 (L2.ofPA Q)) → Q.holds env0 := by
  induction hQ with
  | eq t u =>
    intro B env0 env1 hEv
    unfold PA.Form.holds
    exact of_decide_eq_true hEv
  | lt t u =>
    intro B env0 env1 hEv
    unfold PA.Form.holds
    exact of_decide_eq_true hEv
  | neg_eq t u =>
    intro B env0 env1 hEv
    change (!decide (t.eval env0 = u.eval env0)) = true at hEv
    intro heq
    change t.eval env0 = u.eval env0 at heq
    simp [heq] at hEv
  | and _ _ ihp ihq =>
    intro B env0 env1 hEv
    rw [translateL2_ofPA_and] at hEv
    have hp := ihp env0 env1 hEv.1
    have hq := ihq env0 env1 hEv.2
    intro himp
    exact himp hp hq
  | or _ _ ihp ihq =>
    intro B env0 env1 hEv
    rw [translateL2_ofPA_or] at hEv
    intro hnp
    rcases hEv with h1 | h2
    · exact absurd (ihp env0 env1 h1) hnp
    · exact ihq env0 env1 h2
  | ex z _ _ ihp =>
    intro B env0 env1 hEv
    rw [translateL2_ofPA_ex] at hEv
    obtain ⟨v, _, hEv_p⟩ := hEv
    have hp := ihp (env0.update z v) env1 hEv_p
    intro hall
    exact hall v hp
  | bAll_var z hzne _ ihp =>
    intro B env0 env1 hEv
    rw [translateL2_ofPA_bAll_var z tVar hzne _ env0 env1] at hEv
    intro v hv_lt
    have hv_lt' : v < env0 tVar := by
      simpa [PA.Form.holds, PA.Term.eval, PA.Env.update, Ne.symm hzne] using hv_lt
    rcases hEv v with h1 | h2 | h3
    · exact nomatch h1
    · simp [hv_lt'] at h2; exact nomatch h2
    · exact ihp (env0.update z v) env1 h3

theorem validAt_ex_boundedBody [HydraRule] {tVar x : Nat} {Q : PA.Form} (hQ : IsBoundedBody tVar Q)
    (env0 : PA.Env) (env1 : CodeSetEnv) :
    ValidAt x (translateL2 env0 env1 (L2.ofPA (.ex tVar Q))) := by
  rw [translateL2_ofPA_ex]
  refine .ex0 (fun t => .guardAnd t (fun y hy => ?_))
  refine validAt_of_isBoundedBody hQ (env0.update tVar t) env1 ?_
  simpa [PA.Env.update] using hy

theorem extract_ex_boundedBody [HydraRule] {tVar B : Nat} {Q : PA.Form} (hQ : IsBoundedBody tVar Q)
    (env0 : PA.Env) (env1 : CodeSetEnv)
    (hEv : EvalOut B (translateL2 env0 env1 (L2.ofPA (.ex tVar Q)))) :
    ∃ t : Nat, 2 * t + 2 < B ∧ Q.holds (env0.update tVar t) := by
  rw [translateL2_ofPA_ex] at hEv
  obtain ⟨t, ht_lt, hEv_Q⟩ := hEv
  exact ⟨t, ht_lt, holds_of_evalOut_isBoundedBody hQ (env0.update tVar t) env1 hEv_Q⟩

/-! ### `IsBoundedBody 1` Verification for `markedBeepAtForm` and `markedSeenByForm` -/

private theorem isBoundedBody_conjList {tVar : Nat} :
    {fs : List PA.Form} → (∀ f ∈ fs, IsBoundedBody tVar f) → IsBoundedBody tVar (TraceEncoding.conjList fs)
  | [], _ => .eq .zero .zero
  | [f], hf => hf f List.mem_cons_self
  | f :: _ :: _, hf =>
    .and (hf f List.mem_cons_self)
      (isBoundedBody_conjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

private theorem isBoundedBody_disjList {tVar : Nat} :
    {fs : List PA.Form} → (∀ f ∈ fs, IsBoundedBody tVar f) → IsBoundedBody tVar (TraceEncoding.disjList fs)
  | [], _ => .neg_eq .zero .zero
  | [f], hf => hf f List.mem_cons_self
  | f :: _ :: _, hf =>
    .or (hf f List.mem_cons_self)
      (isBoundedBody_disjList (fun h hh => hf h (List.mem_cons_of_mem _ hh)))

private theorem isBoundedBody_bEx {tVar z : Nat} (hz : z ≠ tVar) (bnd : PA.Term)
    {p : PA.Form} (hp : IsBoundedBody tVar p) : IsBoundedBody tVar (.bEx z bnd p) :=
  .ex z hz (.and (.lt (.var z) bnd) hp)

private theorem isBoundedBody_betaForm [HydraRule] (b c idx val : PA.Term) :
    IsBoundedBody 1 (TraceEncoding.betaForm b c idx val) :=
  .and (.lt _ _) (isBoundedBody_bEx (by decide) _ (.eq _ _))

private theorem isBoundedBody_transArm [HydraRule] (q : Nat) (rb : Bool) (tr : Trans) :
    IsBoundedBody 1 (TraceEncoding.transArmForm q rb tr) := by
  unfold TraceEncoding.transArmForm
  refine isBoundedBody_conjList (fun f hf => ?_)
  rcases List.mem_cons.mp hf with rfl | h1
  · exact .eq _ _
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact .eq _ _
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact .eq _ _
      · rcases List.mem_cons.mp h3 with rfl | h4
        · cases tr.dir <;> exact .and (.eq _ _) (.eq _ _)
        · nomatch h4

private theorem isBoundedBody_tableArms [HydraRule] : (q : Nat) → (tbl : Table) →
    ∀ f ∈ TraceEncoding.tableArms q tbl, IsBoundedBody 1 f
  | _, [] => fun _ h => nomatch h
  | q, (tr0, tr1) :: rest => fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact isBoundedBody_transArm q false tr0
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact isBoundedBody_transArm q true tr1
      · exact isBoundedBody_tableArms (q + 1) rest f h2

private theorem isBoundedBody_stepForm3 [HydraRule] (M : Machine) :
    IsBoundedBody 1 (TraceEncoding.stepForm3 M) := by
  unfold TraceEncoding.stepForm3
  refine isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
    (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _ ?_)))
  refine isBoundedBody_conjList (fun f hf => ?_)
  rcases List.mem_cons.mp hf with rfl | h1
  · exact .eq _ _
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact .eq _ _
    · rcases List.mem_cons.mp h2 with rfl | h3
      · refine isBoundedBody_disjList (fun g hg => ?_)
        rcases List.mem_cons.mp hg with rfl | hg1
        · refine isBoundedBody_conjList (fun u hu => ?_)
          rcases List.mem_cons.mp hu with rfl | hu1
          · exact .eq _ _
          · rcases List.mem_cons.mp hu1 with rfl | hu2
            · exact .eq _ _
            · rcases List.mem_cons.mp hu2 with rfl | hu3
              · exact .eq _ _
              · rcases List.mem_cons.mp hu3 with rfl | hu4
                · exact .eq _ _
                · nomatch hu4
        · rcases List.mem_cons.mp hg1 with rfl | hg2
          · refine isBoundedBody_conjList (fun u hu => ?_)
            rcases List.mem_cons.mp hu with rfl | hu1
            · exact .lt _ _
            · rcases List.mem_cons.mp hu1 with rfl | hu2
              · exact .eq _ _
              · rcases List.mem_cons.mp hu2 with rfl | hu3
                · exact .eq _ _
                · rcases List.mem_cons.mp hu3 with rfl | hu4
                  · exact .eq _ _
                  · nomatch hu4
          · exact isBoundedBody_tableArms 0 M.table g hg2
      · nomatch h3

private theorem isBoundedBody_readSymForm [HydraRule] (symMark : Bool) (rTerm : PA.Term) :
    IsBoundedBody 1 (readSymForm symMark rTerm) := by
  cases symMark <;> exact isBoundedBody_bEx (by decide) _ (.eq _ _)

theorem isBoundedBody_markedBeepAt [HydraRule] (M : Machine) (qMark : Nat) (symMark : Bool) :
    IsBoundedBody 1 (markedBeepAtForm M qMark symMark (.var 1)) := by
  unfold markedBeepAtForm
  refine .ex 2 (by decide) (.ex 3 (by decide) (.ex 4 (by decide)
    (.ex 5 (by decide) (.ex 6 (by decide) (.ex 7 (by decide) ?_)))))
  have hdec3 : ∀ idx base, IsBoundedBody 1
      (TraceEncoding.conjList
        [ TraceEncoding.betaForm (.var 2) (.var 3) idx (.var base)
        , TraceEncoding.betaForm (.var 4) (.var 5) idx (.var (base + 1))
        , TraceEncoding.betaForm (.var 6) (.var 7) idx (.var (base + 2)) ]) := fun idx base =>
    .and (isBoundedBody_betaForm _ _ _ _)
      (.and (isBoundedBody_betaForm _ _ _ _) (isBoundedBody_betaForm _ _ _ _))
  refine .and
    (.and (isBoundedBody_betaForm _ _ _ _)
      (.and (isBoundedBody_betaForm _ _ _ _) (isBoundedBody_betaForm _ _ _ _)))
    (.and ?_ ?_)
  · refine .bAll_var 10 (by decide) ?_
    refine isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
      (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
        (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _ ?_)))))
    exact .and (hdec3 _ 12) (.and (hdec3 _ 16) (isBoundedBody_stepForm3 M))
  · refine isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
      (isBoundedBody_bEx (by decide) _ ?_))
    exact .and (hdec3 _ 12) (.and (.eq _ _) (isBoundedBody_readSymForm symMark _))

theorem isBoundedBody_markedSeenBy [HydraRule] (M : Machine) (qMark : Nat) (symMark : Bool) :
    IsBoundedBody 1 (markedSeenByForm M qMark symMark (.var 0) (.var 1)) := by
  unfold markedSeenByForm
  refine .ex 2 (by decide) (.ex 3 (by decide) (.ex 4 (by decide) (.ex 5 (by decide)
    (.ex 6 (by decide) (.ex 7 (by decide) (.ex 8 (by decide) (.ex 9 (by decide) ?_)))))))
  have hdec4 : ∀ idx base, IsBoundedBody 1
      (TraceEncoding.conjList
        [ TraceEncoding.betaForm (.var 2) (.var 3) idx (.var base)
        , TraceEncoding.betaForm (.var 4) (.var 5) idx (.var (base + 1))
        , TraceEncoding.betaForm (.var 6) (.var 7) idx (.var (base + 2))
        , TraceEncoding.betaForm (.var 8) (.var 9) idx (.var (base + 3)) ]) := fun idx base =>
    .and (isBoundedBody_betaForm _ _ _ _)
      (.and (isBoundedBody_betaForm _ _ _ _)
        (.and (isBoundedBody_betaForm _ _ _ _) (isBoundedBody_betaForm _ _ _ _)))
  have hcount : IsBoundedBody 1 (markedCountStepForm qMark symMark) :=
    .or (.and (.and (.eq _ _) (isBoundedBody_readSymForm symMark _)) (.eq _ _))
      (.or (.and (.lt _ _) (.eq _ _))
        (.or (.and (.lt _ _) (.eq _ _))
          (.and (isBoundedBody_readSymForm (!symMark) _) (.eq _ _))))
  refine .and
    (.and (isBoundedBody_betaForm _ _ _ _)
      (.and (isBoundedBody_betaForm _ _ _ _)
        (.and (isBoundedBody_betaForm _ _ _ _) (isBoundedBody_betaForm _ _ _ _))))
    (.and ?_ ?_)
  · refine .bAll_var 10 (by decide) ?_
    refine isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
      (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
        (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
          (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _ ?_)))))))
    exact .and (hdec4 _ 12) (.and (hdec4 _ 16) (.and (isBoundedBody_stepForm3 M) hcount))
  · refine isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _
      (isBoundedBody_bEx (by decide) _ (isBoundedBody_bEx (by decide) _ ?_)))
    exact .and (hdec4 _ 12) (.lt _ _)

/-! ## 4. Top-Level Cut-Free `Π⁰₂` Extraction Combinator (`extract_pi02_from_infProof0`) -/

/-- Given a cut-free (`r = 0`) derivation of `translateL2 env0 env1 (L2.ofPA (.all 0 (.ex 1 Q)))`
    at height `towerOmega d` (`1 ≤ d`) and `K = 4`, extracts explicit witnesses bounded by `R (cTower d) (max 5 (2 * N + 2))`! -/
theorem extract_pi02_from_infProof0 [HydraRule] (rules : OrdRules)
    {d : Nat} (hd_pos : 1 ≤ d) {Q : PA.Form} (hQ : IsBoundedBody 1 Q)
    (hd : InfProof 0 (towerOmega d) 4
      [translateL2 (fun _ => 0) (fun _ => .empty) (L2.ofPA (.all 0 (.ex 1 Q)))]) :
    ∀ N : Nat, ∃ t : Nat,
      2 * t + 2 < R (cTower d) (max 5 (2 * N + 2)) ∧
      Q.holds (PA.Env.update (PA.Env.update (fun _ => 0) 0 N) 1 t) := by
  intro N
  let env0_0 : PA.Env := fun _ => 0
  let env1_0 : CodeSetEnv := fun _ => .empty
  let env0_N : PA.Env := env0_0.update 0 N
  let ExForm : InfForm := translateL2 env0_N env1_0 (L2.ofPA (.ex 1 Q))
  -- Invert `.all0` at `N` and `.or` on `.or (.guardN false N) ExForm`!
  have hall_eq : translateL2 env0_0 env1_0 (L2.ofPA (.all 0 (.ex 1 Q))) =
      .all0 (fun m => .or (.guardN false m) (translateL2 (env0_0.update 0 m) env1_0 (L2.ofPA (.ex 1 Q)))) := rfl
  rw [hall_eq] at hd
  have hd_N_or := inv_all0 rules hd (SubCtx.refl _) N
  have hd_N : InfProof 0 (towerOmega d) 4 [.guardN false N, ExForm] :=
    inv_or rules hd_N_or (SubCtx.refl _)
  -- Set `x0 := max 5 (2 * N + 2)` and `x1 := R (dNat 0 (towerOmega d)) x0`!
  let x0 := max 5 (2 * N + 2)
  let x1 := R (dNat 0 (towerOmega d)) x0
  have hx0_ge4 : 4 ≤ x0 := by omega
  have hx1_gt : x0 + 1 ≤ x1 :=
    R_d0_pos_omega rules (hasOmega_towerOmega hd_pos) x0
  have hValid_x1 : ∀ F ∈ [InfForm.guardN false N, ExForm], ValidAt x1 F := fun F hF => by
    rcases List.mem_cons.mp hF with rfl | h1
    · exact .guardN_neg (by omega)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact validAt_ex_boundedBody hQ env0_N env1_0
      · nomatch h2
  obtain ⟨F, hF_mem, hF_ev⟩ :=
    arith_soundness rules hd_N (Nat.le_refl 4) (x := x1) (by omega) hValid_x1
  -- Bound `R (dNat 0 (towerOmega d)) x1 = R (dNat 0 (towerOmega d ++ oneOT)) x0 ≤ R (cTower d) x0`!
  have hBound : R (dNat 0 (towerOmega d)) x1 ≤ R (cTower d) x0 := by
    have h1 : R (dNat 0 (towerOmega d)) x1 = R (dNat 0 (towerOmega d ++ oneOT)) x0 :=
      (rules.R_d0_succ (towerOmega d) x0).symm
    have hle_ot : LeK 1 (towerOmega d ++ oneOT) (towerOmega (d + 1)) :=
      .lt (towerOmega_add_one_lt rules (Nat.le_refl 1))
    have h2 : R (dNat 0 (towerOmega d ++ oneOT)) x0 ≤ R (dNat 0 (towerOmega (d + 1))) x0 :=
      R_d0_mono_leK rules (Nat.le_refl 1) (by omega) hle_ot
    rw [h1]
    exact h2
  rcases List.mem_cons.mp hF_mem with rfl | h1
  · exact nomatch hF_ev
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact extract_ex_boundedBody hQ env0_N env1_0 (EvalOut_mono hBound hF_ev)
    · nomatch h2

end BuchholzOrdinals.ProofTheory

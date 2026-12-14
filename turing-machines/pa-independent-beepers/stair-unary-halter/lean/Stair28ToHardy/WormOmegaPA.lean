import Stair28ToHardy.WormMarkerPA

/-!
# Stair28 `Add2O`, `OmegaSqMul`, `TauO` Order, and `MarkerO` in PA

Proves inside `BeeperPA.Spec.PA`:
1. Ordinal helpers (`isCNF_twoO`, `ltO_oneO_twoO`, `ltO_zero_of_ne_zero`, `appendO_zero_right`,
   `appendO_isRawE0`, `appendO_lt_right`, `appendO_le_right`, `repeatOmegaO_strictMono`, `tauO_strictMono_step`).
2. Non-recursive 3-case `Add2O e e'` (`2 + e` on CNF exponents): `total`, `unique`, `isCNF`,
   `gt_one`, `strictMono`, and `add2O_norm1_le` (`N_1(2+e) ≤ N_1(e) + 4`).
3. 4-clause Horn `OmegaSqMul a b` (`ω^2 * a`): `total`, `unique`, `zero_iff`, `isCNF`, `tau_ge3`,
   `omegaSqMul_append_omegaMul_isCNF`, `omegaSqMul_append_omegaMul_isLimit`, `omegaSqMul_append_omegaMul_lt`,
   `omegaSqMul_norm_le` (`N_0(ω^2 * a) ≤ 5 * N_0(a)`), and `omegaSqMul_append_omegaMul_norm`
   (`N_0(ω^2 * a + ω * r) = N_0(ω^2 * a) + 3 * r`).
4. `MarkerO a r t m` (`ω^2 * (ω^2 * a + ω * r) + ω * t`): `total`, `unique`, `isCNF`, `isLimit`,
   `markerO_norm_le` (`N_0(m) ≤ 25 * N_0(a) + 15 * r + 3 * t`), `markerO_fast`, `markerO_slow`,
   `markerO_stage`, and `markerO_tower` (`TauO (n+3) a → TauO (n+4) b → MarkerO a r t m → LtO m b`).
-/

namespace Stair28ToHardy.WormOmegaPA

open BeeperPA.Spec.PA
open PAKit.ND
open PAKit.Code
open PAKit.Horn
open PAKit.CNF
open Stair28ToHardy.WormOpsPA
open Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA
open Stair28ToHardy.CycleCandPA
open Stair28ToHardy.WormOrdPA
open Stair28ToHardy.WormLexPA
open Stair28ToHardy.WormMarkerPA

/-! ## 1. Ordinal, `AppendO`, `RepeatOmegaO`, and `TauO` Helpers -/

theorem isRawE0_cons_inv {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r)
    (h : Prov Γ (IsRawE0 (consO e r))) : Prov Γ (.and (IsRawE0 e) (IsRawE0 r)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsRawE0 (consO (.var 700) (.var 710))) (.and (IsRawE0 (.var 700)) (IsRawE0 (.var 710)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI ?_))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → FreshInCtx z [IsRawE0 (consO (.var 700) (.var 710))] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [consO_vars, Term.vars]; omega)) (freshInCtx_nil _)
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → z ∉ (Form.and (IsRawE0 (.var 700)) (IsRawE0 (.var 710))).freeVars := fun z hz =>
      not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
    refine isRawE0_cases 10 11 (termBelow_consO (tbv 700) (tbv 710)) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by simp only [Form.and, Form.freeVars, List.mem_append] at hz
                      rcases hz with h1 | h2
                      · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
                      · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [consO_vars, Term.vars]) (by simp [consO_vars, Term.vars]) assumeHead
      (botE (negE (consO_ne_zero (.var 700) (.var 710)) assumeHead)) ?_
    haveP hInj := consO_inj (andEL assumeHead)
    exact andI (isRawE0_congr (tbv 10) (tbv 700) (eqSymm (andEL hInj)) (andEL (andER assumeHead)))
      (isRawE0_congr (tbv 11) (tbv 710) (eqSymm (andER hInj)) (andER (andER assumeHead)))
  have hI := inst_closed_fn2 (Γ := Γ) (fun e' r' => .imp (IsRawE0 (consO e' r')) (.and (IsRawE0 e') (IsRawE0 r')))
    (fun _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_and (isRawE0_boundIn _) (isRawE0_boundIn _)))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.and, Form.subst, isRawE0_subst (x := v) hv9, consO_subst])
    he hr hCl
  exact impE hI h

theorem isCNF_twoO {Γ : List Form} : Prov Γ (IsCNF twoO) :=
  isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
    (orIL (eqRefl zeroO)) isCNF_zero isCNF_one

theorem ltO_oneO_twoO {Γ : List Form} : Prov Γ (LtO oneO twoO) :=
  ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_oneO 800)
    isRawE0_zero (cmpO_zero_cons tb0 tb0)

theorem ltO_zero_of_ne_zero {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hR : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) : Prov Γ (LtO zeroO a) := by
  have hCl : Prov [] (.all 700 (.imp (IsRawE0 (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (LtO zeroO (.var 700))))) := by
    refine allI 700 (freshInCtx_nil _) (impI (impI ?_))
    let Δ0 := [Form.neg (.eq (.var 700) zeroO), IsRawE0 (.var 700)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → z ∉ (LtO zeroO (.var 700)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 700) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      (botE (negE (weakHead assumeHead) assumeHead)) ?_
    exact ltO_congr tb0 (termBelow_consT (tbv 10) (tbv 11)) tb0 (tbv 700) (eqRefl _) (eqSymm (andEL assumeHead))
      (cmpO_zero_cons (tbv 10) (tbv 11))
  have hI := inst_closed_fn1 (Γ := Γ) (fun a' => .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (LtO zeroO a')))
    (fun _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (cmpO_boundIn _ _ _)))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, ltO_subst hv9, Term.subst])
    ha hCl
  exact impE (impE hI hR) hne

theorem ltO_leO_trans {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h1 : Prov Γ (LtO a b)) (h2 : Prov Γ (LeO b c)) : Prov Γ (LtO a c) :=
  orE h2 (ltO_trans ha hb hc (weakHead h1) assumeHead)
    (ltO_congr ha hb ha hc (eqRefl _) assumeHead (weakHead h1))

theorem leO_ltO_trans {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (h1 : Prov Γ (LeO a b)) (h2 : Prov Γ (LtO b c)) : Prov Γ (LtO a c) :=
  orE h1 (ltO_trans ha hb hc assumeHead (weakHead h2))
    (ltO_congr hb hc ha hc (eqSymm assumeHead) (eqRefl _) (weakHead h2))

theorem appendO_zero_right_intro {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hR : Prov Γ (IsRawE0 a)) : Prov Γ (AppendO a zeroO a) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (AppendO (.var 0) zeroO (.var 0))
  have hFB : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (appendO_boundIn _ _ _))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.freeVars, List.mem_append] at hu
    rcases hu with h1 | h2
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases (pair3T_vars _ _ _ u).mp (hornDerivable_freeVars appendBody_valid _ u h2) with h | h | h <;> simp [Term.vars] at h; exact h; exact h
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI ?_)
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → FreshInCtx z [IsRawE0 (.var 0), ih] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → z ∉ (AppendO (.var 0) zeroO (.var 0)).freeVars := fun z hz =>
      hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars appendBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · exact appendO_congr tb0 tb0 tb0 (tbv 0) tb0 (tbv 0) (eqSymm assumeHead) (eqRefl _) (eqSymm assumeHead) (appendO_zero tb0)
    · haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead assumeHead)) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by decide)), appendO_subst (x := 0) (Or.inl (by decide)), Term.subst, ↓reduceIte] at hIH
      exact appendO_congr (termBelow_consT (tbv 10) (tbv 11)) tb0 (termBelow_consT (tbv 10) (tbv 11)) (tbv 0) tb0 (tbv 0)
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqSymm (andEL assumeHead))
        (appendO_cons (tbv 10) (tbv 11) tb0 (tbv 11) (impE hIH (andER (andER assumeHead))))
  have hI := inst0 (Γ := Γ) hCl0 (allBoundIn_imp (isRawE0_boundIn _) (appendO_boundIn _ _ _)) ha
  simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by decide)), appendO_subst (x := 0) (Or.inl (by decide)), Term.subst, ↓reduceIte] at hI
  exact impE hI hR

theorem appendO_zero_right {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hR : Prov Γ (IsRawE0 a)) (hAp : Prov Γ (AppendO a zeroO b)) : Prov Γ (.eq b a) :=
  appendO_unique ha tb0 hb ha hAp (appendO_zero_right_intro ha hR)

theorem appendO_isRawE0 {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hRa : Prov Γ (IsRawE0 a)) (hRb : Prov Γ (IsRawE0 b)) (hAp : Prov Γ (AppendO a b c)) :
    Prov Γ (IsRawE0 c) := by
  let inner (a' b' c' : Term) : Form := .imp (IsRawE0 a') (.imp (IsRawE0 b') (.imp (AppendO a' b' c') (IsRawE0 c')))
  have hIB : ∀ x y z, AllBoundIn 800 906 (inner x y z) := fun _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _)))
  let F : Form := .all 710 (.all 711 (inner (.var 0) (.var 710) (.var 711)))
  have hFB : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _)))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨⟨h1 | h2 | h3 | h4, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · have := hornDerivable_freeVars rawE0Body_valid _ u h2; simp [Term.vars] at this; omega
    · rcases (pair3T_vars _ _ _ u).mp (hornDerivable_freeVars appendBody_valid _ u h3) with h | h | h <;> simp [Term.vars] at h; exact h; omega; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ u h4; simp [Term.vars] at this; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z [AppendO (.var 0) (.var 710) (.var 711), IsRawE0 (.var 710), IsRawE0 (.var 0), ih] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (IsRawE0 (.var 711)).freeVars := fun z hz =>
      hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
    refine appendO_cases 10 11 12 (tbv 0) (tbv 710) (tbv 711) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars rawE0Body_valid _ z hz; simp [Term.vars] at this; omega)
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
    · exact isRawE0_congr (tbv 710) (tbv 711) (eqSymm (andER assumeHead)) (weakHead (weakHead assumeHead))
    · haveP hR10_11 := isRawE0_cons_inv (tbv 10) (tbv 11) (isRawE0_congr (tbv 0) (termBelow_consT (tbv 10) (tbv 11)) (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, inner, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, ↓reduceIte,
        isRawE0_subst (x := 0) (Or.inl (by decide)), appendO_subst (x := 0) (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE_self 710 _ hIH
      haveP hI2 := allE 711 (.var 12) _ (safe_of_boundIn_below (hIB _ _ _) (tbv 12)) hI1
      simp only [inner, Form.subst, isRawE0_subst (x := 711) (Or.inl (by decide)), appendO_subst (x := 711) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at hI2
      haveP hR12 := impE (impE (impE hI2 (andER hR10_11)) (weakHead (weakHead assumeHead))) (andER (andER assumeHead))
      exact isRawE0_congr (termBelow_consT (tbv 10) (tbv 12)) (tbv 711) (eqSymm (andEL (andER assumeHead)))
        (isRawE0_cons (tbv 10) (tbv 12) (andEL hR10_11) hR12)
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (inner (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) ?_))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: boundVars (inner (.var 0) (.var 710) (.var 711)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h; omega; omega; have := hIB _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, inner, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, ↓reduceIte,
      isRawE0_subst (x := 0) (Or.inl (by decide)), appendO_subst (x := 0) (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 711 _ (allE_self 710 _ h0)
  have hI := inst_closed_fn3 (Γ := Γ) inner hIB
    (fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, appendO_subst (x := v) hv9])
    ha hb hc hCl
  exact impE (impE (impE hI hRa) hRb) hAp

theorem appendO_lt_right {Γ : List Form} {a u v m1 m2 : Term}
    (ha : TermBelow 800 a) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hRa : Prov Γ (IsRawE0 a)) (hA1 : Prov Γ (AppendO a u m1)) (hA2 : Prov Γ (AppendO a v m2)) (hLt : Prov Γ (LtO u v)) :
    Prov Γ (LtO m1 m2) := by
  let inner (a' u' v' m1' m2' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (AppendO a' u' m1') (.imp (AppendO a' v' m2') (.imp (LtO u' v') (LtO m1' m2'))))
  have hIB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
    (allBoundIn_imp (cmpO_boundIn _ _ _) (cmpO_boundIn _ _ _))))
  have hISub : ∀ t0 t1 t2 t3 t4 x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (inner t0 t1 t2 t3 t4).subst x s = inner (t0.subst x s) (t1.subst x s) (t2.subst x s) (t3.subst x s) (t4.subst x s) :=
    fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := x) hx9, appendO_subst (x := x) hx9, ltO_subst hx9]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _ _ _)))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact this
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h2) with h | h | h <;> simp [Term.vars] at h; exact h; omega; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3) with h | h | h <;> simp [Term.vars] at h; exact h; omega; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h4) with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h5) with h | h | h <;> simp [Term.vars] at h <;> omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI ?_))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [LtO (.var 710) (.var 711), AppendO (.var 0) (.var 711) (.var 713), AppendO (.var 0) (.var 710) (.var 712), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 16) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 16) ∨ 800 ≤ z → z ∉ (LtO (.var 712) (.var 713)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine appendO_cases 10 11 12 (tbv 0) (tbv 710) (tbv 712) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead)) ?_ ?_
    · haveP hEq2 := appendO_unique tb0 (tbv 711) (tbv 713) (tbv 711)
        (appendO_congr (tbv 0) (tbv 711) (tbv 713) tb0 (tbv 711) (tbv 713) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
        (appendO_zero (tbv 711))
      exact ltO_congr (tbv 710) (tbv 711) (tbv 712) (tbv 713) (eqSymm (andER assumeHead)) (eqSymm hEq2) (weakHead assumeHead)
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (.eq (.var 712) (consO (.var 10) (.var 12))) (AppendO (.var 11) (.var 710) (.var 12))) :: Δ0
      have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 16) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine appendO_cases 13 14 15 (tbv 0) (tbv 711) (tbv 713) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr1 y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        ⟨hFr1 13 (Or.inl (by omega)), hFr1 14 (Or.inl (by omega)), hFr1 15 (Or.inl (by omega))⟩
        ⟨hGNF 13 (Or.inl (by omega)), hGNF 14 (Or.inl (by omega)), hGNF 15 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead))
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))) ?_
      haveP hInj := consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))
      haveP hR10_11 := isRawE0_cons_inv (tbv 10) (tbv 11)
        (isRawE0_congr (tbv 0) (termBelow_consT (tbv 10) (tbv 11)) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hAp2 := appendO_congr (tbv 14) (tbv 711) (tbv 15) (tbv 11) (tbv 711) (tbv 15) (eqSymm (andER hInj)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
        ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE_self 710 _ hIH
      haveP hI2 := allE_self 711 _ hI1
      haveP hI3 := allE 712 (.var 12) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI2
      simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, ↓reduceIte, hISub _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
        show (11 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide] at hI3
      haveP hI4 := allE 713 (.var 15) _ (safe_of_boundIn_below (hIB _ _ _ _ _) (tbv 15)) hI3
      simp only [hISub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 713 by decide, show (710 : Nat) ≠ 713 by decide, show (711 : Nat) ≠ 713 by decide, show (12 : Nat) ≠ 713 by decide] at hI4
      haveP hLtTail := impE (impE (impE (impE hI4 (andER hR10_11)) (andER (andER (weakHead assumeHead)))) hAp2) (weakHead (weakHead assumeHead))
      exact ltO_congr (termBelow_consT (tbv 10) (tbv 12)) (termBelow_consT (tbv 10) (tbv 15)) (tbv 712) (tbv 713)
        (eqSymm (andEL (andER (weakHead assumeHead)))) (eqTrans (consO_congr (andEL hInj) (eqRefl _)) (eqSymm (andEL (andER assumeHead))))
        (ltO_cons_intro_tail (tbv 10) (tbv 12) (tbv 15) (andEL hR10_11) hLtTail)
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) ?_))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h; omega; omega; omega; omega; have := hIB _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0)))
  have hI := inst_closed_fn5 (Γ := Γ) inner hIB hISub ha hu hv hm1 hm2 hCl
  exact impE (impE (impE (impE hI hRa) hA1) hA2) hLt

theorem appendO_le_right {Γ : List Form} {a u v m1 m2 : Term}
    (ha : TermBelow 800 a) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hRa : Prov Γ (IsRawE0 a)) (hA1 : Prov Γ (AppendO a u m1)) (hA2 : Prov Γ (AppendO a v m2)) (hLe : Prov Γ (LeO u v)) :
    Prov Γ (LeO m1 m2) :=
  orE hLe
    (orIL (appendO_lt_right ha hu hv hm1 hm2 (weakHead hRa) (weakHead hA1) (weakHead hA2) assumeHead))
    (orIR (appendO_unique ha hv hm1 hm2 (appendO_congr ha hu hm1 ha hv hm1 (eqRefl _) assumeHead (eqRefl _) (weakHead hA1)) (weakHead hA2)))

theorem repeatOmegaO_strictMono {Γ : List Form} {e r1 r2 w1 w2 : Term}
    (he : TermBelow 800 e) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2) (hw1 : TermBelow 800 w1) (hw2 : TermBelow 800 w2)
    (hRe : Prov Γ (IsRawE0 e)) (hLt : Prov Γ (.lt r1 r2)) (h1 : Prov Γ (RepeatOmegaO e r1 w1)) (h2 : Prov Γ (RepeatOmegaO e r2 w2)) :
    Prov Γ (LtO w1 w2) := by
  let inner (r1' e' r2' w1' w2' : Term) : Form :=
    .imp (IsRawE0 e') (.imp (.lt r1' r2') (.imp (RepeatOmegaO e' r1' w1') (.imp (RepeatOmegaO e' r2' w2') (LtO w1' w2'))))
  have hIB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))
  have hISub : ∀ t0 t1 t2 t3 t4 x, (x < 800 ∨ 906 ≤ x) → ∀ s,
      (inner t0 t1 t2 t3 t4).subst x s = inner (t0.subst x s) (t1.subst x s) (t2.subst x s) (t3.subst x s) (t4.subst x s) :=
    fun _ _ _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := x) hx9, repeatOmegaO_subst (x := x) hx9, ltO_subst hx9]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFSub : ∀ s, F.subst 700 s = .all 710 (.all 711 (.all 712 (.all 713 (inner s (.var 710) (.var 711) (.var 712) (.var 713))))) := fun s => by
    simp only [F, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
      show (713 : Nat) ≠ 700 by decide, ↓reduceIte, hISub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hCl0 : Prov [] (.all 700 F) := by
    refine indOn 700 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub .zero]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))
      haveP hw10 := repeatOmegaO_unique (tbv 710) tb0 (tbv 712) tb0 (weakHead assumeHead) (repeatOmegaO_zero (tbv 710))
      let Δ0 := [RepeatOmegaO (.var 710) (.var 711) (.var 713), RepeatOmegaO (.var 710) .zero (.var 712), .lt .zero (.var 711), IsRawE0 (.var 710)]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (LtO (.var 712) (.var 713)).freeVars := fun z hz =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (tbv 710) (tbv 711) (tbv 713) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))))) ?_
      exact ltO_congr tb0 (termBelow_consT (tbv 710) (tbv 12)) (tbv 712) (tbv 713)
        (eqSymm (weakHead hw10)) (eqSymm (andEL (andER assumeHead))) (cmpO_zero_cons (tbv 710) (tbv 12))
    · rw [hFSub (.succ (.var 700))]
      have hFrA : ∀ z, 710 ≤ z → z ≤ 713 → FreshInCtx z [F] := fun z h1 h2 =>
        freshInCtx_cons (by
          by_cases c0 : z = 710
          · exact not_mem_freeVars_all (Or.inl c0)
          · by_cases c1 : z = 711
            · exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c1)))
            · by_cases c2 : z = 712
              · exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c2)))))
              · have c3 : z = 713 := by omega
                exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c3)))))))) (freshInCtx_nil _)
      refine allI 710 (hFrA 710 (by omega) (by omega)) (allI 711 (hFrA 711 (by omega) (by omega))
        (allI 712 (hFrA 712 (by omega) (by omega)) (allI 713 (hFrA 713 (by omega) (by omega)) (impI (impI (impI (impI ?_)))))))
      let Δ0 := [RepeatOmegaO (.var 710) (.var 711) (.var 713), RepeatOmegaO (.var 710) (.succ (.var 700)) (.var 712), .lt (.succ (.var 700)) (.var 711), IsRawE0 (.var 710), F]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_imp (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (not_mem_freeVars_imp (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))))))))))))) (freshInCtx_nil _)))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (LtO (.var 712) (.var 713)).freeVars := fun z hz =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (tbv 710) (termBelow_succ (tbv 700)) (tbv 712) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (succNeZero (.var 700)) (andEL assumeHead))) ?_
      let Δ1 := Form.and (.eq (.succ (.var 700)) (.succ (.var 11))) (.and (.eq (.var 712) (consO (.var 710) (.var 12))) (RepeatOmegaO (.var 710) (.var 11) (.var 12))) :: Δ0
      have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine repeatOmegaO_cases 13 14 15 (tbv 710) (tbv 711) (tbv 713) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr1 y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        ⟨hFr1 13 (Or.inl (by omega)), hFr1 14 (Or.inl (by omega)), hFr1 15 (Or.inl (by omega))⟩
        ⟨hGNF 13 (Or.inl (by omega)), hGNF 14 (Or.inl (by omega)), hGNF 15 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (ltZeroCtx (.succ (.var 700))) (ltRwR (.succ (.var 700)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
      haveP hLt' := succLtCancel (ltRwR (.succ (.var 700)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hRep1 := repeatOmegaO_congr (tbv 710) (tbv 11) (tbv 12) (tbv 710) (tbv 700) (tbv 12) (eqRefl _) (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hI1 := allE_self 710 _ (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hI2 := allE 711 (.var 14) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI1
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, ↓reduceIte, hISub _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at hI2
      haveP hI3 := allE 712 (.var 12) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI2
      simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, ↓reduceIte, hISub _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide, show (14 : Nat) ≠ 712 by decide] at hI3
      haveP hI4 := allE 713 (.var 15) _ (safe_of_boundIn_below (hIB _ _ _ _ _) (tbv 15)) hI3
      simp only [hISub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 713 by decide, show (710 : Nat) ≠ 713 by decide, show (14 : Nat) ≠ 713 by decide, show (12 : Nat) ≠ 713 by decide] at hI4
      haveP hRaw710 : IsRawE0 (.var 710) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hLtTail := impE (impE (impE (impE hI4 hRaw710) hLt') hRep1) (andER (andER assumeHead))
      exact ltO_congr (termBelow_consT (tbv 710) (tbv 12)) (termBelow_consT (tbv 710) (tbv 15)) (tbv 712) (tbv 713)
        (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (andER assumeHead)))
        (ltO_cons_intro_tail (tbv 710) (tbv 12) (tbv 15) hRaw710 hLtTail)
  have hI := inst_closed_fn5 (Γ := Γ) inner hIB hISub hr1 he hr2 hw1 hw2 hCl0
  exact impE (impE (impE (impE hI hRe) hLt) h1) h2

theorem tauO_strictMono_step {Γ : List Form} {k a b : Term}
    (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (TauO k a)) (h2 : Prov Γ (TauO (.succ k) b)) : Prov Γ (LtO a b) := by
  let inner (k' a' b' : Term) : Form := .imp (TauO k' a') (.imp (TauO (.succ k') b') (LtO a' b'))
  have hIB : ∀ x y z, AllBoundIn 800 906 (inner x y z) := fun _ _ _ =>
    allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _) (cmpO_boundIn _ _ _))
  have hISub : ∀ x y z v, (v < 800 ∨ 906 ≤ v) → ∀ s, (inner x y z).subst v s = inner (x.subst v s) (y.subst v s) (z.subst v s) :=
    fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [inner, Form.subst, tauO_subst (x := v) hv9, ltO_subst hv9, Term.subst]
  let F : Form := .all 710 (.all 711 (inner (.var 700) (.var 710) (.var 711)))
  have hFSub : ∀ s, F.subst 700 s = .all 710 (.all 711 (inner s (.var 710) (.var 711))) := fun s => by
    simp only [F, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte, hISub _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hCl0 : Prov [] (.all 700 F) := by
    refine indOn 700 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub .zero]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_)))
      haveP ha0 := tauO_unique tb0 (tbv 710) tb0 (weakHead assumeHead) tauO_zero
      haveP hb1 := tauO_unique (termBelow_succ tb0) (tbv 711) (termBelow_oneO 800) assumeHead (tauO_succ tb0 tb0 tauO_zero)
      exact ltO_congr tb0 (termBelow_oneO 800) (tbv 710) (tbv 711) (eqSymm ha0) (eqSymm hb1) (cmpO_zero_cons tb0 tb0)
    · rw [hFSub (.succ (.var 700))]
      have hFrA : ∀ z, 710 ≤ z → z ≤ 711 → FreshInCtx z [F] := fun z h1 h2 =>
        freshInCtx_cons (by
          by_cases c0 : z = 710
          · exact not_mem_freeVars_all (Or.inl c0)
          · have c1 : z = 711 := by omega
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c1)))) (freshInCtx_nil _)
      refine allI 710 (hFrA 710 (by omega) (by omega)) (allI 711 (hFrA 711 (by omega) (by omega)) (impI (impI ?_)))
      let Δ0 := [TauO (.succ (.succ (.var 700))) (.var 711), TauO (.succ (.var 700)) (.var 710), F]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
          (not_mem_freeVars_imp (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))))))) (freshInCtx_nil _)))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → z ∉ (LtO (.var 710) (.var 711)).freeVars := fun z hz =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine tauO_cases 10 11 (termBelow_succ (tbv 700)) (tbv 710) (by omega) (by omega) (by omega)
        (fun y hy => hFr y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 700)) (andEL assumeHead))) ?_
      let Δ1 := Form.and (.eq (.succ (.var 700)) (.succ (.var 10))) (.and (.eq (.var 710) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine tauO_cases 12 13 (termBelow_succ (termBelow_succ (tbv 700))) (tbv 711) (by omega) (by omega) (by omega)
        (fun y hy => hFr1 y (Or.inr hy))
        (fun z hz => by have := hornDerivable_freeVars cmpBody_valid _ z hz; simp [pair3T_vars, Term.vars] at this; omega)
        (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.succ (.var 700))) (andEL assumeHead))) ?_
      haveP hT1 := tauO_congr (tbv 10) (tbv 11) (tbv 700) (tbv 11) (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hT2 := tauO_congr (tbv 12) (tbv 13) (termBelow_succ (tbv 700)) (tbv 13) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI1 := allE 710 (.var 11) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ 710 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE 711 (.var 13) _ (safe_of_boundIn_below (hIB _ _ _) (tbv 13)) hI1
      simp only [hISub _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 711 by decide, show (11 : Nat) ≠ 711 by decide] at hI2
      haveP hLt := impE (impE hI2 hT1) hT2
      exact ltO_congr (termBelow_omegaPowO (tbv 11)) (termBelow_omegaPowO (tbv 13)) (tbv 710) (tbv 711)
        (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (andER assumeHead)))
        (ltO_cons_intro_head (tbv 11) tb0 (tbv 13) tb0 hLt)
  have hI := inst_closed_fn3 (Γ := Γ) inner hIB hISub hk ha hb hCl0
  exact impE (impE hI h1) h2

/-! ## 2. Non-Recursive 3-Case `Add2O(e, e')` (`2 + e` on CNF Exponents) -/

/-- `Add2O e e'`: non-recursive 3-case relation expressing `e' = 2 + e` on CNF ordinals (binders `820, 821`). -/
def Add2O (e e' : Term) : Form :=
  .or (.and (.eq e zeroO) (.eq e' twoO))
  (.or (.ex 820 (.and (.eq e (consO zeroO (.var 820))) (.eq e' (consO zeroO (consO zeroO (consO zeroO (.var 820)))))))
       (.ex 820 (.ex 821 (.and (.neg (.eq (.var 820) zeroO)) (.and (.eq e (consO (.var 820) (.var 821))) (.eq e' e))))))

theorem add2O_boundIn (e e' : Term) : AllBoundIn 800 906 (Add2O e e') :=
  allBoundIn_or (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))
    (allBoundIn_or (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))

theorem add2O_freeVars (e e' : Term) (z : Nat) (h : z ∈ (Add2O e e').freeVars) :
    z ∈ e.vars ∨ z ∈ e'.vars := by
  simp only [Add2O, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter,
    bne_iff_ne, ne_eq, twoO, oneO, omegaPowO, consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false, false_or] at h
  rcases h with (h | h) | (⟨(h | h) | (h | h), n0⟩ | ⟨⟨h | ((h | h) | (h | h)), n1⟩, n0⟩)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h
  · exact absurd h n0
  · exact Or.inr h
  · exact absurd h n0
  · exact absurd h n0
  · exact Or.inl h
  · rcases h with h | h; exact absurd h n0; exact absurd h n1
  · exact Or.inr h
  · exact Or.inl h

theorem add2O_not_free {e e' : Term} {z : Nat} (h1 : z ∉ e.vars) (h2 : z ∉ e'.vars) :
    z ∉ (Add2O e e').freeVars := fun hm => (add2O_freeVars e e' z hm).elim h1 h2

theorem add2O_subst (e e' : Term) (x : Nat) (hx : x ≠ 820 ∧ x ≠ 821) (s : Term) :
    (Add2O e e').subst x s = Add2O (e.subst x s) (e'.subst x s) := by
  have hne0 : (820 : Nat) ≠ x := by omega
  have hne1 : (821 : Nat) ≠ x := by omega
  simp only [Add2O, Form.or, Form.ex, Form.and, Form.subst, hne0, hne1, ↓reduceIte, twoO, oneO, omegaPowO, consO_subst, Term.subst]

theorem add2O_congr {Γ : List Form} {e1 a1 e2 a2 : Term}
    (he1 : TermBelow 800 e1) (ha1 : TermBelow 800 a1) (he2 : TermBelow 800 e2) (ha2 : TermBelow 800 a2)
    (ee : Prov Γ (.eq e1 e2)) (ea : Prov Γ (.eq a1 a2)) (h : Prov Γ (Add2O e1 a1)) :
    Prov Γ (Add2O e2 a2) := by
  have h1 : Prov Γ (Add2O e2 a1) := by
    have hs := eqSubstCtx 906 e1 e2 (Add2O (.var 906) a1)
      (safe_of_boundIn_below (add2O_boundIn _ _) he1) (safe_of_boundIn_below (add2O_boundIn _ _) he2) ee
      (by simpa [add2O_subst _ _ 906 ⟨by decide, by decide⟩, Term.subst, term_subst_of_not_free a1 906 _ (termBelow_not_mem ha1 (by omega))] using h)
    simpa [add2O_subst _ _ 906 ⟨by decide, by decide⟩, Term.subst, term_subst_of_not_free a1 906 _ (termBelow_not_mem ha1 (by omega))] using hs
  have hs := eqSubstCtx 906 a1 a2 (Add2O e2 (.var 906))
    (safe_of_boundIn_below (add2O_boundIn _ _) ha1) (safe_of_boundIn_below (add2O_boundIn _ _) ha2) ea
    (by simpa [add2O_subst _ _ 906 ⟨by decide, by decide⟩, Term.subst, term_subst_of_not_free e2 906 _ (termBelow_not_mem he2 (by omega))] using h1)
  simpa [add2O_subst _ _ 906 ⟨by decide, by decide⟩, Term.subst, term_subst_of_not_free e2 906 _ (termBelow_not_mem he2 (by omega))] using hs

theorem add2O_zero {Γ : List Form} : Prov Γ (Add2O zeroO twoO) := orIL (andI (eqRefl _) (eqRefl _))

theorem add2O_cons0 {Γ : List Form} {r : Term} (hr : TermBelow 800 r) :
    Prov Γ (Add2O (consO zeroO r) (consO zeroO (consO zeroO (consO zeroO r)))) := by
  refine orIR (orIL (exI_below 820 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) hr ?_))
  simp only [Form.and, Form.subst, consO_subst, Term.subst, ↓reduceIte, term_subst_of_not_free r 820 _ (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) (eqRefl _)

theorem add2O_cons_pos {Γ : List Form} {h r : Term} (hh : TermBelow 800 h) (hr : TermBelow 800 r)
    (hne : Prov Γ (.neg (.eq h zeroO))) : Prov Γ (Add2O (consO h r) (consO h r)) := by
  refine orIR (orIR (exI_below 820 h _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))) hh ?_))
  simp only [Form.ex, Form.and, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte, consO_subst, Term.subst,
    term_subst_of_not_free h 820 _ (termBelow_not_mem hh (by omega)), term_subst_of_not_free r 820 _ (termBelow_not_mem hr (by omega))]
  refine exI_below 821 r _ (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))) hr ?_
  simp only [Form.subst, ↓reduceIte, consO_subst, Term.subst,
    term_subst_of_not_free h 821 _ (termBelow_not_mem hh (by omega)), term_subst_of_not_free r 821 _ (termBelow_not_mem hr (by omega))]
  exact andI hne (andI (eqRefl _) (eqRefl _))

theorem add2O_total {Γ : List Form} {e : Term} (he : TermBelow 800 e) (hR : Prov Γ (IsRawE0 e)) :
    Prov Γ (.ex 825 (Add2O e (.var 825))) := by
  have hCl : Prov [] (.all 700 (.imp (IsRawE0 (.var 700)) (.ex 825 (Add2O (.var 700) (.var 825))))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → FreshInCtx z [IsRawE0 (.var 700)] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ 800 ≤ z → z ∉ (Form.ex 825 (Add2O (.var 700) (.var 825))).freeVars := fun z hz => by
      by_cases h8 : z = 825
      · exact not_mem_freeVars_ex (Or.inl h8)
      · exact not_mem_freeVars_ex (Or.inr (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine isRawE0_cases 10 11 (tbv 700) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
                      rcases add2O_freeVars _ _ z hz.1 with h | h <;> simp [Term.vars] at h; omega; exact absurd h hz.2)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · refine exI_below 825 twoO _ (add2O_boundIn _ _) (termBelow_twoO 800) ?_
      simp only [add2O_subst _ _ 825 ⟨by decide, by decide⟩, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 825 by decide]
      exact add2O_congr tb0 (termBelow_twoO 800) (tbv 700) (termBelow_twoO 800) (eqSymm assumeHead) (eqRefl _) add2O_zero
    · refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · refine exI_below 825 (consO zeroO (consO zeroO (consO zeroO (.var 11)))) _ (add2O_boundIn _ _)
          (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 11)))) ?_
        simp only [add2O_subst _ _ 825 ⟨by decide, by decide⟩, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 825 by decide]
        exact add2O_congr (termBelow_consO tb0 (tbv 11)) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 11))))
          (tbv 700) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 11))))
          (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead)))) (eqRefl _) (add2O_cons0 (tbv 11))
      · refine exI_below 825 (.var 700) _ (add2O_boundIn _ _) (tbv 700) ?_
        simp only [add2O_subst _ _ 825 ⟨by decide, by decide⟩, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 825 by decide]
        exact add2O_congr (termBelow_consO (tbv 10) (tbv 11)) (termBelow_consO (tbv 10) (tbv 11)) (tbv 700) (tbv 700)
          (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (weakHead assumeHead))) (add2O_cons_pos (tbv 10) (tbv 11) assumeHead)
  have hI := inst_closed_fn1 (Γ := Γ) (fun e' => .imp (IsRawE0 e') (.ex 825 (Add2O e' (.var 825))))
    (fun _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (add2O_boundIn _ _)))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); have hne : (825 : Nat) ≠ v := (by omega); simp only [Form.ex, Form.subst, hne, ↓reduceIte, isRawE0_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩, Term.subst])
    he hCl
  exact impE hI hR

/-- Case-split eliminator for `Add2O e e'`. -/
theorem add2O_cases {Γ : List Form} (v1 v2 : Nat) {e e' : Term} {q : Form}
    (h1Lt : v1 < 800) (h2Lt : v2 < 800) (hne : v1 ≠ v2)
    (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hFr8 : FreshInCtx 820 Γ ∧ FreshInCtx 821 Γ) (hq8 : 820 ∉ q.freeVars ∧ 821 ∉ q.freeVars)
    (hFrV : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ) (hqV : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars)
    (heV : v1 ∉ e.vars ∧ v2 ∉ e.vars) (he'V : v1 ∉ e'.vars ∧ v2 ∉ e'.vars)
    (h : Prov Γ (Add2O e e'))
    (h0 : Prov (.and (.eq e zeroO) (.eq e' twoO) :: Γ) q)
    (h1 : Prov (.and (.eq e (consO zeroO (.var v1))) (.eq e' (consO zeroO (consO zeroO (consO zeroO (.var v1))))) :: Γ) q)
    (h2 : Prov (.and (.neg (.eq (.var v1) zeroO)) (.and (.eq e (consO (.var v1) (.var v2))) (.eq e' e)) :: Γ) q) :
    Prov Γ q := by
  refine orE h h0 (orE assumeHead ?_ ?_)
  · refine exE_as 820 v1 assumeHead (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) h1Lt
      (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 820 _) (not_mem_freeVars_ex_self 820 _)) hFr8.1))
      hq8.1
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, he'V.1] at hm; omega))))
        (freshInCtx_cons (not_mem_freeVars_or
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, he'V.1] at hm; omega))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, heV.1, he'V.1] at hm)))))))) hFrV.1))
      hqV.1
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, he'V.1] at hm; omega)) ?_
    haveP hS : Form.and (.eq e (consO zeroO (.var v1))) (.eq e' (consO zeroO (consO zeroO (consO zeroO (.var v1))))) := by
      simpa only [Form.and, Form.subst, consO_subst, Term.subst, ↓reduceIte,
        term_subst_of_not_free e 820 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free e' 820 _ (termBelow_not_mem he' (by omega))] using assumeHead
    exact cut hS (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))) h1)
  · refine exE2_as 820 821 v1 v2 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
      h1Lt h2Lt hne
      (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 820 _) (not_mem_freeVars_ex_self 820 _)) hFr8.1))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 821 _)))
        (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; exact termBelow_not_mem he (by decide) hm) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; exact termBelow_not_mem he' (by decide) hm))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 821 _)))) hFr8.2))
      hq8.1 hq8.2
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, heV.1, he'V.1] at hm)))))))
        (freshInCtx_cons (not_mem_freeVars_or
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, he'V.1] at hm; omega))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, heV.1, he'V.1] at hm)))))))) hFrV.1))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.2] at hm; omega) (by intro hm; simp [Form.freeVars, heV.2, he'V.2] at hm)))))))
        (freshInCtx_cons (not_mem_freeVars_or
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.2] at hm; omega) (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, he'V.2] at hm; omega))))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.2] at hm; omega) (by intro hm; simp [Form.freeVars, heV.2, he'V.2] at hm)))))))) hFrV.2))
      hqV.1 hqV.2
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.1] at hm; omega) (by intro hm; simp [Form.freeVars, heV.1, he'V.1] at hm)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, heV.2] at hm; omega) (by intro hm; simp [Form.freeVars, heV.2, he'V.2] at hm))) ?_
    haveP hS : Form.and (.neg (.eq (.var v1) zeroO)) (.and (.eq e (consO (.var v1) (.var v2))) (.eq e' e)) := by
      simpa only [Form.and, Form.subst, show (821 : Nat) ≠ 820 by decide, show v1 ≠ 821 by omega, ↓reduceIte, consO_subst, Term.subst,
        term_subst_of_not_free e 820 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free e' 820 _ (termBelow_not_mem he' (by omega)),
        term_subst_of_not_free e 821 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free e' 821 _ (termBelow_not_mem he' (by omega))] using assumeHead
    exact cut hS (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))) h2)

theorem add2O_unique {Γ : List Form} {e a1 a2 : Term}
    (he : TermBelow 800 e) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (h1 : Prov Γ (Add2O e a1)) (h2 : Prov Γ (Add2O e a2)) : Prov Γ (.eq a1 a2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (Add2O (.var 700) (.var 710)) (.imp (Add2O (.var 700) (.var 711)) (.eq (.var 710) (.var 711))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_))))
    let Δ0 := [Add2O (.var 700) (.var 711), Add2O (.var 700) (.var 710)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (Form.eq (.var 710) (.var 711)).freeVars := fun z hz =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 710)
      ⟨hFr0 820 (Or.inr (by omega)), hFr0 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) ?_ ?_ ?_
    · refine add2O_cases 12 13 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (hFr0 820 (Or.inr (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (hFr0 821 (Or.inr (by omega)))⟩
        ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (hFr0 12 (Or.inl (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (hFr0 13 (Or.inl (by omega)))⟩
        ⟨hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero zeroO (.var 12)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (andER assumeHead))) (andEL (weakHead assumeHead)))))
    · refine add2O_cases 12 13 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 820 (Or.inr (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 821 (Or.inr (by omega)))⟩
        ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 12 (Or.inl (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 13 (Or.inl (by omega)))⟩
        ⟨hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (consO_ne_zero zeroO (.var 10)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (eqTrans (andER (weakHead assumeHead)) (eqTrans (consO_congr (eqRefl _) (consO_congr (eqRefl _) (consO_congr (eqRefl _) (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))) (eqSymm (andER assumeHead))))
        (botE (negE (andEL assumeHead) (eqSymm (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL (andER assumeHead))))))))
    · refine add2O_cases 12 13 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 820 (Or.inr (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 821 (Or.inr (by omega)))⟩
        ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 12 (Or.inl (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 13 (Or.inl (by omega)))⟩
        ⟨hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL assumeHead))))
        (botE (negE (andEL (weakHead assumeHead)) (andEL (consO_inj (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (andEL assumeHead))))))
        (eqTrans (andER (andER (weakHead assumeHead))) (eqSymm (andER (andER assumeHead))))
  have hI := inst_closed_fn3 (Γ := Γ) (fun e' a1' a2' => .imp (Add2O e' a1') (.imp (Add2O e' a2') (.eq a1' a2')))
    (fun _ _ _ => allBoundIn_imp (add2O_boundIn _ _) (allBoundIn_imp (add2O_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ _ _ v hv _ => by simp only [Form.subst, add2O_subst _ _ v ⟨by omega, by omega⟩]) he ha1 ha2 hCl
  exact impE (impE hI h1) h2

theorem add2O_isCNF {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hC : Prov Γ (IsCNF e)) (hA : Prov Γ (Add2O e e')) : Prov Γ (IsCNF e') := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsCNF (.var 700)) (.imp (Add2O (.var 700) (.var 710)) (IsCNF (.var 710)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI ?_)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z [Add2O (.var 700) (.var 710), IsCNF (.var 700)] := fun z hz =>
      freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (IsCNF (.var 710)).freeVars := fun z hz =>
      hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 710)
      ⟨hFr 820 (Or.inr (by omega)), hFr 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_ ?_
    · exact isCNF_congr (termBelow_twoO 800) (tbv 710) (eqSymm (andER assumeHead)) isCNF_twoO
    · haveP hC0 := isCNF_congr (tbv 700) (termBelow_consO tb0 (tbv 10)) (andEL assumeHead) (weakHead (weakHead assumeHead))
      haveP hC1 := isCNF_cons_cons tb0 tb0 (tbv 10) (orIL (eqRefl zeroO)) isCNF_zero hC0
      haveP hC2 := isCNF_cons_cons tb0 tb0 (termBelow_consO tb0 (tbv 10)) (orIL (eqRefl zeroO)) isCNF_zero hC1
      exact isCNF_congr (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (tbv 710) (eqSymm (andER assumeHead)) hC2
    · exact isCNF_congr (tbv 700) (tbv 710) (eqSymm (andER (andER assumeHead))) (weakHead (weakHead assumeHead))
  have hI := inst_closed_fn2 (Γ := Γ) (fun e1 e2 => .imp (IsCNF e1) (.imp (Add2O e1 e2) (IsCNF e2)))
    (fun _ _ => allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (add2O_boundIn _ _) (isCNF_boundIn _)))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isCNF_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩])
    he he' hCl
  exact impE (impE hI hC) hA

theorem add2O_gt_one {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hR : Prov Γ (IsRawE0 e)) (hA : Prov Γ (Add2O e e')) : Prov Γ (LtO oneO e') := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsRawE0 (.var 700)) (.imp (Add2O (.var 700) (.var 710)) (LtO oneO (.var 710)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI ?_)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z [Add2O (.var 700) (.var 710), IsRawE0 (.var 700)] := fun z hz =>
      freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (LtO oneO (.var 710)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega)
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 710)
      ⟨hFr 820 (Or.inr (by omega)), hFr 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_ ?_
    · exact ltO_congr (termBelow_oneO 800) (termBelow_twoO 800) (termBelow_oneO 800) (tbv 710) (eqRefl _) (eqSymm (andER assumeHead)) ltO_oneO_twoO
    · exact ltO_congr (termBelow_oneO 800) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (termBelow_oneO 800) (tbv 710)
        (eqRefl _) (eqSymm (andER assumeHead))
        (ltO_cons_intro_tail tb0 tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) isRawE0_zero (cmpO_zero_cons tb0 (termBelow_consO tb0 (tbv 10))))
    · haveP hR10 := andEL (isRawE0_cons_inv (tbv 10) (tbv 11) (isRawE0_congr (tbv 700) (termBelow_consO (tbv 10) (tbv 11)) (andEL (andER assumeHead)) (weakHead (weakHead assumeHead))))
      haveP hLt := ltO_cons_intro_head tb0 tb0 (tbv 10) (tbv 11) (ltO_zero_of_ne_zero (tbv 10) hR10 (andEL assumeHead))
      exact ltO_congr (termBelow_oneO 800) (termBelow_consO (tbv 10) (tbv 11)) (termBelow_oneO 800) (tbv 710)
        (eqRefl _) (eqTrans (eqSymm (andEL (andER assumeHead))) (eqSymm (andER (andER assumeHead)))) hLt
  have hI := inst_closed_fn2 (Γ := Γ) (fun e1 e2 => .imp (IsRawE0 e1) (.imp (Add2O e1 e2) (LtO oneO e2)))
    (fun _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (add2O_boundIn _ _) (cmpO_boundIn _ _ _)))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩, ltO_subst hv9, oneO, omegaPowO, consO_subst, Term.subst])
    he he' hCl
  exact impE (impE hI hR) hA

theorem add2O_strictMono {Γ : List Form} {e1 e2 a1 a2 : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (hR1 : Prov Γ (IsRawE0 e1)) (hR2 : Prov Γ (IsRawE0 e2))
    (hLt : Prov Γ (LtO e1 e2)) (hA1 : Prov Γ (Add2O e1 a1)) (hA2 : Prov Γ (Add2O e2 a2)) :
    Prov Γ (LtO a1 a2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsRawE0 (.var 700)) (.imp (IsRawE0 (.var 710)) (.imp (LtO (.var 700) (.var 710))
      (.imp (Add2O (.var 700) (.var 711)) (.imp (Add2O (.var 710) (.var 712)) (LtO (.var 711) (.var 712))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))
    let Δ0 := [Add2O (.var 710) (.var 712), Add2O (.var 700) (.var 711), LtO (.var 700) (.var 710), IsRawE0 (.var 710), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (LtO (.var 711) (.var 712)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    -- Split on Add2O e2 a2 first!
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 710) (tbv 712)
      ⟨hFr0 820 (Or.inr (by omega)), hFr0 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_ ?_
    · -- e2 = 0 -> e1 < 0 impossible!
      exact botE (negE (ltO_zero_neg (tbv 700)) (ltO_congr (tbv 700) (tbv 710) (tbv 700) tb0 (eqRefl _) (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))))
    · -- e2 = consO 0 10, a2 = consO 0 (consO 0 (consO 0 10))
      refine add2O_cases 12 13 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 820 (Or.inr (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 821 (Or.inr (by omega)))⟩
        ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 12 (Or.inl (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 13 (Or.inl (by omega)))⟩
        ⟨hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead assumeHead)) ?_ ?_ ?_
      · -- e1 = 0, a1 = twoO = consO 0 (consO 0 0) < consO 0 (consO 0 (consO 0 10))
        exact ltO_congr (termBelow_twoO 800) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (tbv 711) (tbv 712)
          (eqSymm (andER assumeHead)) (eqSymm (andER (weakHead assumeHead)))
          (ltO_cons_intro_tail tb0 (termBelow_oneO 800) (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) isRawE0_zero
            (ltO_cons_intro_tail tb0 tb0 (termBelow_consO tb0 (tbv 10)) isRawE0_zero (cmpO_zero_cons tb0 (tbv 10))))
      · -- e1 = consO 0 12 < consO 0 10 -> 12 < 10 -> 3 tails!
        haveP hElim := ltO_cons_elim tb0 (tbv 12) tb0 (tbv 10)
          (ltO_congr (tbv 700) (tbv 710) (termBelow_consO tb0 (tbv 12)) (termBelow_consO tb0 (tbv 10))
            (andEL assumeHead) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP h12lt10 := orE hElim (botE (negE (ltO_irrefl tb0) assumeHead)) (andER assumeHead)
        exact ltO_congr (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 12))))
          (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (tbv 711) (tbv 712)
          (eqSymm (andER assumeHead)) (eqSymm (andER (weakHead assumeHead)))
          (ltO_cons_intro_tail tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 12))) (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) isRawE0_zero
            (ltO_cons_intro_tail tb0 (termBelow_consO tb0 (tbv 12)) (termBelow_consO tb0 (tbv 10)) isRawE0_zero
              (ltO_cons_intro_tail tb0 (tbv 12) (tbv 10) isRawE0_zero h12lt10)))
      · -- e1 = consO 12 13 (12 ≠ 0) < consO 0 10 impossible!
        haveP hElim := ltO_cons_elim (tbv 12) (tbv 13) tb0 (tbv 10)
          (ltO_congr (tbv 700) (tbv 710) (termBelow_consO (tbv 12) (tbv 13)) (termBelow_consO tb0 (tbv 10))
            (andEL (andER assumeHead)) (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        exact botE (orE hElim (negE (ltO_zero_neg (tbv 12)) assumeHead) (negE (andEL (weakHead assumeHead)) (andEL assumeHead)))
    · -- e2 = consO 10 11 (10 ≠ 0), a2 = e2
      haveP hR10 := andEL (isRawE0_cons_inv (tbv 10) (tbv 11) (isRawE0_congr (tbv 710) (termBelow_consO (tbv 10) (tbv 11)) (andEL (andER assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP h0lt10 := ltO_zero_of_ne_zero (tbv 10) hR10 (andEL assumeHead)
      refine add2O_cases 12 13 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 820 (Or.inr (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 821 (Or.inr (by omega)))⟩
        ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 12 (Or.inl (by omega))),
         freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm) (hFr0 13 (Or.inl (by omega)))⟩
        ⟨hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead assumeHead)) ?_ ?_ ?_
      · exact ltO_congr (termBelow_twoO 800) (termBelow_consO (tbv 10) (tbv 11)) (tbv 711) (tbv 712)
          (eqSymm (andER assumeHead)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andER (andER (weakHead assumeHead)))))
          (ltO_cons_intro_head tb0 (termBelow_oneO 800) (tbv 10) (tbv 11) (weakHead h0lt10))
      · exact ltO_congr (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 12)))) (termBelow_consO (tbv 10) (tbv 11)) (tbv 711) (tbv 712)
          (eqSymm (andER assumeHead)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andER (andER (weakHead assumeHead)))))
          (ltO_cons_intro_head tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 12))) (tbv 10) (tbv 11) (weakHead h0lt10))
      · exact ltO_congr (tbv 700) (tbv 710) (tbv 711) (tbv 712)
          (eqSymm (andER (andER assumeHead))) (eqSymm (andER (andER (weakHead assumeHead))))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
  have hI := inst_closed_fn4 (Γ := Γ) (fun e1' e2' a1' a2' =>
      .imp (IsRawE0 e1') (.imp (IsRawE0 e2') (.imp (LtO e1' e2') (.imp (Add2O e1' a1') (.imp (Add2O e2' a2') (LtO a1' a2'))))))
    (fun _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_imp (add2O_boundIn _ _) (allBoundIn_imp (add2O_boundIn _ _) (cmpO_boundIn _ _ _))))))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, ltO_subst hv9, add2O_subst _ _ v ⟨by omega, by omega⟩])
    he1 he2 ha1 ha2 hCl
  exact impE (impE (impE (impE (impE hI hR1) hR2) hLt) hA1) hA2

/-- `Add2O` norm-1 bound: `N_1(2 + e) ≤ N_1(e) + 4`. -/
theorem add2O_norm1_le {Γ : List Form} {e e' we we' n n' : Term}
    (he : TermBelow 800 e) (he' : TermBelow 800 e') (hwe : TermBelow 800 we) (hwe' : TermBelow 800 we')
    (hn : TermBelow 800 n) (hn' : TermBelow 800 n')
    (hR : Prov Γ (IsRawE0 e)) (hA : Prov Γ (Add2O e e'))
    (hRe : Prov Γ (RawCanonWorm e we)) (hRe' : Prov Γ (RawCanonWorm e' we'))
    (hSe : Prov Γ (SumSizeJ we (.succ .zero) n)) (hSe' : Prov Γ (SumSizeJ we' (.succ .zero) n')) :
    Prov Γ (.le n' (.add n (.num 4))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsRawE0 (.var 700)) (.imp (Add2O (.var 700) (.var 710))
      (.imp (RawCanonWorm (.var 700) (.var 711)) (.imp (RawCanonWorm (.var 710) (.var 712))
      (.imp (SumSizeJ (.var 711) (.succ .zero) (.var 713)) (.imp (SumSizeJ (.var 712) (.succ .zero) (.var 714))
        (.le (.var 714) (.add (.var 713) (.num 4))))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI ?_)))))))))))
    let Δ0 := [SumSizeJ (.var 712) (.succ .zero) (.var 714), SumSizeJ (.var 711) (.succ .zero) (.var 713),
      RawCanonWorm (.var 710) (.var 712), RawCanonWorm (.var 700) (.var 711), Add2O (.var 700) (.var 710), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (Form.le (.var 714) (.add (.var 713) (.num 4))).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars, Term.num] at hm; omega
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 710)
      ⟨hFr0 820 (Or.inr (by omega)), hFr0 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_ ?_
    · -- e = 0, e' = twoO = consO 0 (consO 0 0) -> we' = [0, 0] -> n' = 2 + 2 = 4 ≤ n + 4!
      haveP hR1 := rawCanonWorm_cons0 tb0 tb0 rawCanonWorm_zero
      haveP hR2 := rawCanonWorm_cons0 (termBelow_oneO 800) (termBelow_consT tb0 tb0) hR1
      haveP hEqW := rawCanonWorm_unique (termBelow_twoO 800) (tbv 712) (termBelow_consT tb0 (termBelow_consT tb0 tb0))
        (isCNF_to_raw (termBelow_twoO 800) isCNF_twoO)
        (rawCanonWorm_congr (to900v 710) (to900v 712) (to900 (termBelow_twoO 800)) (to900v 712) (andER assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))) hR2
      haveP hS2 := sumSizeJ_cons tb0 (termBelow_consT tb0 tb0) (termBelow_succ tb0) (termBelow_succ (termBelow_succ tb0))
        (sumSizeJ_singleton_zero (termBelow_succ tb0))
      haveP hN' := sumSizeJ_unique (tbv 712) (termBelow_succ tb0) (tbv 714)
        (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (termBelow_succ (termBelow_succ tb0)))
        (isWord_congr (to900 (termBelow_consT tb0 (termBelow_consT tb0 tb0))) (to900v 712) (eqSymm hEqW) (isWord_cons tb0 (termBelow_consT tb0 tb0) (isWord_cons tb0 tb0 isWord_nil)))
        (weakHead assumeHead)
        (sumSizeJ_congr (to900 (termBelow_consT tb0 (termBelow_consT tb0 tb0))) (to900 (termBelow_succ tb0))
          (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (termBelow_succ (termBelow_succ tb0))))
          (to900v 712) (to900 (termBelow_succ tb0)) (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (termBelow_succ (termBelow_succ tb0))))
          (eqSymm hEqW) (eqRefl _) (eqRefl _) hS2)
      haveP hEq4 : Form.eq (.add (.succ (.add .zero (.succ .zero))) (.succ (.succ .zero))) (.num 4) :=
        eqTrans (congrAddL _ (congrSucc (zeroAdd _))) (eqTrans (addSucc _ _) (congrSucc (eqTrans (addSucc _ _) (congrSucc (addZero _)))))
      exact leRwL _ (eqSymm (eqTrans hN' hEq4)) (rightLeAdd (.var 713) (.num 4))
    · -- e = consO 0 10, e' = consO 0 (consO 0 (consO 0 10)): we = 0::wr, we' = 0::0::0::wr -> n' = n + 4!
      haveP hR10 := andER (isRawE0_cons_inv tb0 (tbv 10) (isRawE0_congr (tbv 700) (termBelow_consO tb0 (tbv 10)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      let Δ1 := Form.and (.eq (.var 700) (consO zeroO (.var 10))) (.eq (.var 710) (consO zeroO (consO zeroO (consO zeroO (.var 10))))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 14) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
      refine exE_as 820 12 (rawCanonWorm_total (tbv 10) hR10) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr1 820 (Or.inr rfl)) (hGNF 820 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hRw12 : RawCanonWorm (.var 10) (.var 12) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (weakHead hR10) hRw12
      let Δ2 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 12) :: Δ1
      have hFr2 : ∀ z, (13 ≤ z ∧ z ≤ 14) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr rfl))
      refine exE_as 820 13 (sumSizeJ_total (tbv 12) (termBelow_succ tb0) hW12) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr rfl)) (hGNF 820 (Or.inr (by omega))) (hFr2 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS13 : SumSizeJ (.var 12) (.succ .zero) (.var 13) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
      haveP hN := normJ_cons0 (tbv 10) (tbv 711) (tbv 12) (termBelow_succ tb0) (tbv 713) (tbv 13) (weakHead (weakHead hR10))
        (rawCanonWorm_congr (to900v 700) (to900v 711) (to900 (termBelow_consO tb0 (tbv 10))) (to900v 711)
          (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (weakHead hRw12) hS13 (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hR1 := rawCanonWorm_cons0 (tbv 10) (tbv 12) (weakHead hRw12)
      haveP hR2 := rawCanonWorm_cons0 (termBelow_consO tb0 (tbv 10)) (termBelow_consT tb0 (tbv 12)) hR1
      haveP hR3 := rawCanonWorm_cons0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12))) hR2
      haveP hEqW' := rawCanonWorm_unique (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))))
        (tbv 712) (termBelow_consT tb0 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12))))
        (isRawE0_cons tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) isRawE0_zero
          (isRawE0_cons tb0 (termBelow_consO tb0 (tbv 10)) isRawE0_zero (isRawE0_cons tb0 (tbv 10) isRawE0_zero (weakHead (weakHead hR10)))))
        (rawCanonWorm_congr (to900v 710) (to900v 712) (to900 (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))))) (to900v 712)
          (andER (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hR3
      haveP hS_0 := sumSizeJ_congr (to900 (termBelow_consT tb0 (tbv 12))) (to900 (termBelow_succ tb0))
        (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (tbv 13)))
        (to900 (termBelow_consT tb0 (tbv 12))) (to900 (termBelow_succ tb0)) (to900v 713)
        (eqRefl _) (eqRefl _) (eqTrans (congrAddL _ (congrSucc (zeroAdd _))) (eqSymm hN))
        (sumSizeJ_cons tb0 (tbv 12) (termBelow_succ tb0) (tbv 13) hS13)
      haveP hS_1 := sumSizeJ_congr (to900 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12)))) (to900 (termBelow_succ tb0))
        (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (tbv 713)))
        (to900 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12)))) (to900 (termBelow_succ tb0)) (to900 (termBelow_add (termBelow_succ (termBelow_succ tb0)) (tbv 713)))
        (eqRefl _) (eqRefl _) (congrAddL _ (congrSucc (zeroAdd _)))
        (sumSizeJ_cons tb0 (termBelow_consT tb0 (tbv 12)) (termBelow_succ tb0) (tbv 713) hS_0)
      haveP hS_2 := sumSizeJ_congr (to900 (termBelow_consT tb0 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12))))) (to900 (termBelow_succ tb0))
        (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (termBelow_succ tb0))) (termBelow_add (termBelow_succ (termBelow_succ tb0)) (tbv 713))))
        (to900v 712) (to900 (termBelow_succ tb0)) (to900 (termBelow_add (termBelow_num 800 4) (tbv 713)))
        (eqSymm hEqW') (eqRefl _)
        (eqTrans (congrAddL _ (congrSucc (zeroAdd _))) (eqTrans (eqSymm (addAssoc _ _ _))
          (congrAddL _ (eqTrans (addSucc _ _) (congrSucc (eqTrans (addSucc _ _) (congrSucc (addZero _))))))))
        (sumSizeJ_cons tb0 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12))) (termBelow_succ tb0) (termBelow_add (termBelow_succ (termBelow_succ tb0)) (tbv 713)) hS_1)
      haveP hN' := sumSizeJ_unique (tbv 712) (termBelow_succ tb0) (tbv 714) (termBelow_add (termBelow_num 800 4) (tbv 713))
        (isWord_congr (to900 (termBelow_consT tb0 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12))))) (to900v 712) (eqSymm hEqW')
          (isWord_cons tb0 (termBelow_consT tb0 (termBelow_consT tb0 (tbv 12)))
            (isWord_cons tb0 (termBelow_consT tb0 (tbv 12)) (isWord_cons tb0 (tbv 12) (weakHead hW12)))))
        (weakHead (weakHead (weakHead assumeHead))) hS_2
      exact leRwL _ (eqSymm (eqTrans hN' (addComm (.num 4) (.var 713)))) (leRefl _)
    · -- e' = e -> we' = we -> n' = n ≤ n + 4!
      haveP hEqW := rawCanonWorm_unique (tbv 700) (tbv 712) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (rawCanonWorm_congr (to900v 710) (to900v 712) (to900v 700) (to900v 712) (andER (andER assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hEqN := sumSizeJ_unique (tbv 711) (termBelow_succ tb0) (tbv 714) (tbv 713)
        (rawCanonWorm_isWord (tbv 700) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (sumSizeJ_congr (to900v 712) (to900 (termBelow_succ tb0)) (to900v 714) (to900v 711) (to900 (termBelow_succ tb0)) (to900v 714) hEqW (eqRefl _) (eqRefl _) (weakHead assumeHead))
        (weakHead (weakHead assumeHead))
      exact leRwL _ (eqSymm hEqN) (leftLeAdd (.var 713) (.num 4))
  have hI := inst_closed_fn6 (Γ := Γ) (fun e1 e2 w1 w2 n1 n2 =>
      .imp (IsRawE0 e1) (.imp (Add2O e1 e2) (.imp (RawCanonWorm e1 w1) (.imp (RawCanonWorm e2 w2)
      (.imp (SumSizeJ w1 (.succ .zero) n1) (.imp (SumSizeJ w2 (.succ .zero) n2) (.le n2 (.add n1 (.num 4)))))))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (add2O_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
      (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_le _ _ _ _)))))))
    (fun _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.le, Form.subst, isRawE0_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst, term_subst_num])
    he he' hwe hwe' hn hn' hCl
  exact impE (impE (impE (impE (impE (impE hI hR) hA) hRe) hRe') hSe) hSe'

/-! ## 3. `OmegaSqMul(a, b)`: Left Multiplication by `ω^2` (4-Clause Pure Horn) -/

def omegaSqMulBody : HornBody :=
  .or
    (.pure (.eq (.var hornV) (pairT zeroO zeroO)))
    (.or
      (.ex 800 (.ex 801
        (.and (.pure (.eq (.var hornV) (pairT (consO zeroO (.var 800)) (consO twoO (.var 801)))))
              (.req (pairT (.var 800) (.var 801))))))
      (.or
        (.ex 800 (.ex 801 (.ex 802
          (.and (.pure (.eq (.var hornV)
                  (pairT (consO (consO zeroO (.var 800)) (.var 801))
                         (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))))
                (.req (pairT (.var 801) (.var 802)))))))
        (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
          (.and (.pure (.eq (.var hornV)
                  (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                         (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))))
                (.req (pairT (.var 803) (.var 804)))))))))))

theorem omegaSqMulBody_valid : omegaSqMulBody.Valid [] := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT vars_in_bound_zero vars_in_bound_zero)
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT
        (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_consT vars_in_bound_zero vars_in_bound_zero)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_pairT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT
        (vars_in_bound_consT (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_consT vars_in_bound_zero (vars_in_bound_var (by decide))))) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_pairT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_pairT
        (vars_in_bound_consT (vars_in_bound_consT (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_consT (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_pairT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def OmegaSqMul (a b : Term) : Form := hornDerivable omegaSqMulBody (pairT a b)

theorem omegaSqMul_boundIn (a b : Term) : AllBoundIn 800 906 (OmegaSqMul a b) :=
  hornDerivable_boundIn omegaSqMulBody_valid (pairT a b)

theorem omegaSqMul_freeVars (a b : Term) (z : Nat) (h : z ∈ (OmegaSqMul a b).freeVars) :
    z ∈ a.vars ∨ z ∈ b.vars :=
  (pairT_vars a b z).mp (hornDerivable_freeVars omegaSqMulBody_valid (pairT a b) z h)

theorem omegaSqMul_not_free {a b : Term} {z : Nat} (h1 : z ∉ a.vars) (h2 : z ∉ b.vars) :
    z ∉ (OmegaSqMul a b).freeVars := fun hm => (omegaSqMul_freeVars a b z hm).elim h1 h2

theorem omegaSqMul_subst (a b : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (OmegaSqMul a b).subst x s = OmegaSqMul (a.subst x s) (b.subst x s) := by
  rw [OmegaSqMul, hornDerivable_subst omegaSqMulBody_valid _ hx s, PAKit.Code.pairT_subst]; rfl

theorem omegaSqMul_eval_subst (t : Term) :
    (HornBody.eval (hornDerivable omegaSqMulBody) omegaSqMulBody).subst hornV t =
    .or
      (.eq t (pairT zeroO zeroO))
      (.or
        (.ex 800 (.ex 801
          (.and (.eq t (pairT (consO zeroO (.var 800)) (consO twoO (.var 801))))
                (OmegaSqMul (.var 800) (.var 801)))))
        (.or
          (.ex 800 (.ex 801 (.ex 802
            (.and (.eq t (pairT (consO (consO zeroO (.var 800)) (.var 801))
                                (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802))))
                  (OmegaSqMul (.var 801) (.var 802))))))
          (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804
            (.and (.eq t (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                                (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804))))
                  (OmegaSqMul (.var 803) (.var 804)))))))))) := by
  simp only [omegaSqMulBody, HornBody.eval, Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide,
    show (802 : Nat) ≠ hornV by decide, show (803 : Nat) ≠ hornV by decide, show (804 : Nat) ≠ hornV by decide,
    ↓reduceIte, PAKit.Code.pairT_subst, twoO, oneO, omegaPowO, consO_subst, Term.subst]
  rfl

theorem omegaSqMul_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermOutside 900 906 a1) (hb1 : TermOutside 900 906 b1)
    (ha2 : TermOutside 900 906 a2) (hb2 : TermOutside 900 906 b2)
    (ea : Prov Γ (.eq a1 a2)) (eb : Prov Γ (.eq b1 b2)) (h : Prov Γ (OmegaSqMul a1 b1)) :
    Prov Γ (OmegaSqMul a2 b2) :=
  hornDerivable_congr_any omegaSqMulBody_valid (PAKit.CNF.termOutside_pairT ha1 hb1) (PAKit.CNF.termOutside_pairT ha2 hb2) (pair_congr ea eb) h

theorem omegaSqMul_zero {Γ : List Form} : Prov Γ (OmegaSqMul zeroO zeroO) := by
  refine horn_intro omegaSqMulBody_valid (termBelow_pairT tb0 tb0) ?_
  rw [omegaSqMul_eval_subst]; exact orIL (eqRefl _)

theorem omegaSqMul_cons {Γ : List Form} {e r e' b' : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (he' : TermBelow 800 e') (hb' : TermBelow 800 b')
    (hRe : Prov Γ (IsRawE0 e)) (hAdd : Prov Γ (Add2O e e')) (hRec : Prov Γ (OmegaSqMul r b')) :
    Prov Γ (OmegaSqMul (consO e r) (consO e' b')) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsRawE0 (.var 700)) (.imp (Add2O (.var 700) (.var 711)) (.imp (OmegaSqMul (.var 710) (.var 712))
        (OmegaSqMul (consO (.var 700) (.var 710)) (consO (.var 711) (.var 712)))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    let Δ0 := [OmegaSqMul (.var 710) (.var 712), Add2O (.var 700) (.var 711), IsRawE0 (.var 700)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (OmegaSqMul (consO (.var 700) (.var 710)) (consO (.var 711) (.var 712))).freeVars := fun z hz =>
      omegaSqMul_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 711)
      ⟨hFr 820 (Or.inr (by omega)), hFr 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) ?_ ?_ ?_
    · -- Clause 2: e = 0, e' = twoO
      refine horn_intro omegaSqMulBody_valid (termBelow_pairT (termBelow_consO (tbv 700) (tbv 710)) (termBelow_consO (tbv 711) (tbv 712))) ?_
      rw [omegaSqMul_eval_subst]
      refine orIR (orIL (exI_below 800 (.var 710) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _))) (tbv 710) ?_))
      simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst, twoO, oneO, omegaPowO, consO_subst,
        omegaSqMul_subst _ _ 800 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 800 by decide, show (712 : Nat) ≠ 800 by decide]
      refine exI_below 801 (.var 712) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) (tbv 712) ?_
      simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 801 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 801 by decide, show (712 : Nat) ≠ 801 by decide]
      exact andI (pair_congr (consO_congr (andEL assumeHead) (eqRefl _)) (consO_congr (andER assumeHead) (eqRefl _))) (weakHead assumeHead)
    · -- Clause 3: e = consO 0 10, e' = consO 0 (consO 0 (consO 0 10))
      refine horn_intro omegaSqMulBody_valid (termBelow_pairT (termBelow_consO (tbv 700) (tbv 710)) (termBelow_consO (tbv 711) (tbv 712))) ?_
      rw [omegaSqMul_eval_subst]
      refine orIR (orIR (orIL (exI_below 800 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)))) (tbv 10) ?_)))
      simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst,
        omegaSqMul_subst _ _ 800 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 800 by decide, show (712 : Nat) ≠ 800 by decide]
      refine exI_below 801 (.var 710) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _))) (tbv 710) ?_
      simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 801 (Or.inl (by decide)), Term.subst,
        show (10 : Nat) ≠ 801 by decide, show (700 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 801 by decide, show (712 : Nat) ≠ 801 by decide]
      refine exI_below 802 (.var 712) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) (tbv 712) ?_
      simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 802 (Or.inl (by decide)), Term.subst,
        show (10 : Nat) ≠ 802 by decide, show (700 : Nat) ≠ 802 by decide, show (710 : Nat) ≠ 802 by decide, show (711 : Nat) ≠ 802 by decide, show (712 : Nat) ≠ 802 by decide]
      exact andI (pair_congr (consO_congr (andEL assumeHead) (eqRefl _)) (consO_congr (andER assumeHead) (eqRefl _))) (weakHead assumeHead)
    · -- Clause 4: e = consO 10 11 (10 ≠ 0), unpack IsRawE0 10 into consO 12 13!
      haveP hR10 := andEL (isRawE0_cons_inv (tbv 10) (tbv 11)
        (isRawE0_congr (tbv 700) (termBelow_consO (tbv 10) (tbv 11)) (andEL (andER assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))
      let Δ1 := Form.and (.neg (.eq (.var 10) zeroO)) (.and (.eq (.var 700) (consO (.var 10) (.var 11))) (.eq (.var 711) (.var 700))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (by intro hm; simp [Form.and, Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine isRawE0_cases 12 13 (tbv 10) (by omega) (by omega) (by omega)
        (fun y hy => hFr1 y (Or.inr hy))
        (fun z hz => by rcases omegaSqMul_freeVars _ _ z hz with h | h <;> simp [consO_vars, Term.vars] at h <;> omega)
        (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) hR10
        (botE (negE (andEL (weakHead assumeHead)) assumeHead)) ?_
      haveP heEq : Form.eq (.var 700) (consO (consO (.var 12) (.var 13)) (.var 11)) :=
        eqTrans (andEL (andER (weakHead assumeHead))) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP he'Eq : Form.eq (.var 711) (consO (consO (.var 12) (.var 13)) (.var 11)) :=
        eqTrans (andER (andER (weakHead assumeHead))) heEq
      refine horn_intro omegaSqMulBody_valid (termBelow_pairT (termBelow_consO (tbv 700) (tbv 710)) (termBelow_consO (tbv 711) (tbv 712))) ?_
      rw [omegaSqMul_eval_subst]
      refine orIR (orIR (orIR (exI_below 800 (.var 12) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)))))) (tbv 12) ?_)))
      simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, show (803 : Nat) ≠ 800 by decide, show (804 : Nat) ≠ 800 by decide,
        ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 800 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 800 by decide, show (712 : Nat) ≠ 800 by decide]
      refine exI_below 801 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _))))) (tbv 13) ?_
      simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, show (804 : Nat) ≠ 801 by decide,
        ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 801 (Or.inl (by decide)), Term.subst,
        show (12 : Nat) ≠ 801 by decide, show (700 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 801 by decide, show (712 : Nat) ≠ 801 by decide]
      refine exI_below 802 (.var 11) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)))) (tbv 11) ?_
      simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 802 by decide,
        ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 802 (Or.inl (by decide)), Term.subst,
        show (12 : Nat) ≠ 802 by decide, show (13 : Nat) ≠ 802 by decide, show (700 : Nat) ≠ 802 by decide, show (710 : Nat) ≠ 802 by decide, show (711 : Nat) ≠ 802 by decide, show (712 : Nat) ≠ 802 by decide]
      refine exI_below 803 (.var 710) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _))) (tbv 710) ?_
      simp only [Form.subst, show (804 : Nat) ≠ 803 by decide, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 803 (Or.inl (by decide)), Term.subst,
        show (11 : Nat) ≠ 803 by decide, show (12 : Nat) ≠ 803 by decide, show (13 : Nat) ≠ 803 by decide, show (700 : Nat) ≠ 803 by decide, show (710 : Nat) ≠ 803 by decide, show (711 : Nat) ≠ 803 by decide, show (712 : Nat) ≠ 803 by decide]
      refine exI_below 804 (.var 712) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) (tbv 712) ?_
      simp only [Form.subst, ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 804 (Or.inl (by decide)), Term.subst,
        show (11 : Nat) ≠ 804 by decide, show (12 : Nat) ≠ 804 by decide, show (13 : Nat) ≠ 804 by decide, show (700 : Nat) ≠ 804 by decide, show (710 : Nat) ≠ 804 by decide, show (711 : Nat) ≠ 804 by decide, show (712 : Nat) ≠ 804 by decide]
      exact andI (pair_congr (consO_congr heEq (eqRefl _)) (consO_congr he'Eq (eqRefl _))) (weakHead (weakHead assumeHead))
  have hI := inst_closed_fn4 (Γ := Γ) (fun e1 r1 e1' b1' =>
      .imp (IsRawE0 e1) (.imp (Add2O e1 e1') (.imp (OmegaSqMul r1 b1') (OmegaSqMul (consO e1 r1) (consO e1' b1')))))
    (fun _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (add2O_boundIn _ _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (omegaSqMul_boundIn _ _))))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩, omegaSqMul_subst _ _ v hv9, consO_subst])
    he hr he' hb' hCl
  exact impE (impE (impE hI hRe) hAdd) hRec

theorem omegaSqMul_elim_zero {Γ : List Form} {b : Term} (hb : TermBelow 800 b)
    (h : Prov Γ (OmegaSqMul zeroO b)) : Prov Γ (.eq b zeroO) := by
  have hCl : Prov [] (.all 700 (.imp (OmegaSqMul zeroO (.var 700)) (.eq (.var 700) zeroO))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    haveP he := horn_elim omegaSqMulBody_valid (termBelow_pairT tb0 (tbv 700)) assumeHead
    rw [omegaSqMul_eval_subst] at he
    have hFr : ∀ z, 800 ≤ z → z ≤ 804 → FreshInCtx z [OmegaSqMul zeroO (.var 700)] := fun z _ _ =>
      freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hNF : ∀ z, 800 ≤ z → z ≤ 804 → z ∉ (Form.eq (.var 700) zeroO).freeVars := fun z _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])
    refine orE he (andER (pair_inj assumeHead)) (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · refine exE2 800 801
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))) (hFr 800 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))) (hFr 801 (by omega) (by omega))))
        (hNF 800 (by omega) (by omega)) (hNF 801 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (consO_ne_zero zeroO (.var 800)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · refine exE3 800 801 802
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _)) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))) (hFr 800 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _)))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))) (hFr 801 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _)))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))) (hFr 802 (by omega) (by omega)))))
        (hNF 800 (by omega) (by omega)) (hNF 801 (by omega) (by omega)) (hNF 802 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (consO_ne_zero (consO zeroO (.var 800)) (.var 801)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · refine Stair28ToHardy.WormOpsPA.exE5 800 801 802 803 804
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _)) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))) (hFr 800 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _)))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))) (hFr 801 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _)))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))) (hFr 802 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _)))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))))) (hFr 803 (by omega) (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _))))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _)))))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 804 _))))))))))) (hFr 804 (by omega) (by omega)))))
        (hNF 800 (by omega) (by omega)) (hNF 801 (by omega) (by omega)) (hNF 802 (by omega) (by omega)) (hNF 803 (by omega) (by omega)) (hNF 804 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (consO_ne_zero (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
  have hI := inst_closed_fn1 (Γ := Γ) (fun b' => .imp (OmegaSqMul zeroO b') (.eq b' zeroO))
    (fun _ => allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_eq _ _ _ _))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, omegaSqMul_subst _ _ v hv9, Term.subst]) hb hCl
  exact impE hI h

theorem omegaSqMul_elim_cons {Γ : List Form} {e r b : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hb : TermBelow 800 b)
    (h : Prov Γ (OmegaSqMul (consO e r) b)) :
    Prov Γ (.ex 822 (.ex 823 (.and (.eq b (consO (.var 822) (.var 823))) (.and (Add2O e (.var 822)) (OmegaSqMul r (.var 823)))))) := by
  let Res (e' r' b' : Term) : Form :=
    .ex 822 (.ex 823 (.and (.eq b' (consO (.var 822) (.var 823))) (.and (Add2O e' (.var 822)) (OmegaSqMul r' (.var 823)))))
  have hResB : ∀ e' r' b', AllBoundIn 800 906 (Res e' r' b') := fun _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _))))
  have hResNF : ∀ {e' r' b' : Term} {z : Nat}, z ∉ e'.vars → z ∉ r'.vars → z ∉ b'.vars → z ≠ 822 → z ≠ 823 → z ∉ (Res e' r' b').freeVars :=
    fun h1 h2 h3 _ _ => not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (by intro hm; simp [Form.freeVars, consO_vars, Term.vars, h3] at hm; omega)
      (not_mem_freeVars_and (add2O_not_free h1 (by simp [Term.vars]; omega)) (omegaSqMul_not_free h2 (by simp [Term.vars]; omega)))))))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (OmegaSqMul (consO (.var 700) (.var 710)) (.var 711)) (Res (.var 700) (.var 710) (.var 711)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    haveP he' := horn_elim omegaSqMulBody_valid (termBelow_pairT (termBelow_consO (tbv 700) (tbv 710)) (tbv 711)) assumeHead
    rw [omegaSqMul_eval_subst] at he'
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ (800 ≤ z ∧ z ≤ 804) → FreshInCtx z [OmegaSqMul (consO (.var 700) (.var 710)) (.var 711)] := fun z hz =>
      freshInCtx_cons (omegaSqMul_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ (800 ≤ z ∧ z ≤ 804) → z ∉ (Res (.var 700) (.var 710) (.var 711)).freeVars := fun z hz =>
      hResNF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega)
    have hMkRes : ∀ {Δ : List Form} {e' b' : Term}, TermBelow 800 e' → TermBelow 800 b' →
        Prov Δ (.eq (.var 711) (consO e' b')) → Prov Δ (Add2O (.var 700) e') → Prov Δ (OmegaSqMul (.var 710) b') →
        Prov Δ (Res (.var 700) (.var 710) (.var 711)) := fun {Δ e' b'} he'' hb'' hEqB hAdd hRec => by
      refine exI_below 822 e' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))) he'' ?_
      simp only [Form.ex, Form.and, Form.subst, show (823 : Nat) ≠ 822 by decide, ↓reduceIte, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩,
        omegaSqMul_subst _ _ 822 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 822 by decide, show (711 : Nat) ≠ 822 by decide]
      refine exI_below 823 b' _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _))) hb'' ?_
      simp only [Form.subst, ↓reduceIte, consO_subst, add2O_subst _ _ 823 ⟨by decide, by decide⟩, omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 823 by decide, show (711 : Nat) ≠ 823 by decide, term_subst_of_not_free e' 823 _ (termBelow_not_mem he'' (by omega))]
      exact andI hEqB (andI hAdd hRec)
    refine orE he' (botE (negE (consO_ne_zero (.var 700) (.var 710)) (andEL (pair_inj assumeHead)))) (orE assumeHead ?_ (orE assumeHead ?_ ?_))
    · -- Clause 2: unpack 800, 801 -> 10, 11
      refine exE2_as 800 801 10 11 assumeHead ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) (by omega) (by omega) (by omega)
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))) (hFr 800 (Or.inr (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))) (hFr 801 (Or.inr (by omega)))))
        (hGNF 800 (Or.inr (by omega))) (hGNF 801 (Or.inr (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
            (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))) (hFr 10 (Or.inl (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
            (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))) (hFr 11 (Or.inl (by omega)))))
        (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP hW : Form.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711)) (pairT (consO zeroO (.var 10)) (consO twoO (.var 11)))) (OmegaSqMul (.var 10) (.var 11)) := by
        simpa only [Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, ↓reduceIte, PAKit.Code.pairT_subst, twoO, oneO, omegaPowO, consO_subst,
          omegaSqMul_subst _ _ 800 (Or.inl (by decide)), omegaSqMul_subst _ _ 801 (Or.inl (by decide)), Term.subst,
          show (700 : Nat) ≠ 800 by decide, show (700 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 801 by decide,
          show (711 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 801 by decide, show (10 : Nat) ≠ 801 by decide] using assumeHead
      haveP hp := pair_inj (andEL hW); haveP hc := consO_inj (andEL hp)
      exact hMkRes (termBelow_twoO 800) (tbv 11) (andER hp)
        (add2O_congr tb0 (termBelow_twoO 800) (tbv 700) (termBelow_twoO 800) (eqSymm (andEL hc)) (eqRefl _) add2O_zero)
        (omegaSqMul_congr (to900v 10) (to900v 11) (to900v 710) (to900v 11) (eqSymm (andER hc)) (eqRefl _) (andER hW))
    · -- Clause 3: unpack 800, 801, 802 -> 10, 11, 12
      refine exE3_as 800 801 802 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) ⟨by omega, by omega, by omega⟩
        ⟨freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _)) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_or (not_mem_freeVars_ex_self 800 _) (not_mem_freeVars_ex_self 800 _))) (hFr 800 (Or.inr (by omega))))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _)))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))))) (hFr 801 (Or.inr (by omega))))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _)))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))) (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))))) (hFr 802 (Or.inr (by omega)))))⟩
        ⟨hGNF 800 (Or.inr (by omega)), hGNF 801 (Or.inr (by omega)), hGNF 802 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
            (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))) (hFr 10 (Or.inl (by omega))))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
            (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))) (hFr 11 (Or.inl (by omega))))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
            (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))))))) (hFr 12 (Or.inl (by omega)))))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))⟩ ?_
      haveP hW : Form.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
          (pairT (consO (consO zeroO (.var 10)) (.var 11)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 10)))) (.var 12))))
          (OmegaSqMul (.var 11) (.var 12)) := by
        simpa only [Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 801 by decide, ↓reduceIte,
          PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 800 (Or.inl (by decide)), omegaSqMul_subst _ _ 801 (Or.inl (by decide)), omegaSqMul_subst _ _ 802 (Or.inl (by decide)),
          Term.subst, show (700 : Nat) ≠ 800 by decide, show (700 : Nat) ≠ 801 by decide, show (700 : Nat) ≠ 802 by decide,
          show (710 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 802 by decide,
          show (711 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 802 by decide,
          show (10 : Nat) ≠ 801 by decide, show (10 : Nat) ≠ 802 by decide, show (11 : Nat) ≠ 802 by decide] using assumeHead
      haveP hp := pair_inj (andEL hW); haveP hc := consO_inj (andEL hp)
      exact hMkRes (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (tbv 12) (andER hp)
        (add2O_congr (termBelow_consO tb0 (tbv 10)) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))))
          (tbv 700) (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))))
          (eqSymm (andEL hc)) (eqRefl _) (add2O_cons0 (tbv 10)))
        (omegaSqMul_congr (to900v 11) (to900v 12) (to900v 710) (to900v 12) (eqSymm (andER hc)) (eqRefl _) (andER hW))
    · -- Clause 4: unpack 800..804 -> 10..14 (via exE_as 800 10 then exE4_as 801..804 11..14)
      have hFrC4 : ∀ u, (10 ≤ u ∧ u ≤ 14) ∨ (800 ≤ u ∧ u ≤ 804) → FreshInCtx u
          [Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))),
           Form.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO zeroO (.var 800)) (.var 801)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))) (OmegaSqMul (.var 801) (.var 802))))))
            (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804)))))))),
           Form.or (.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO zeroO (.var 800)) (consO twoO (.var 801)))) (OmegaSqMul (.var 800) (.var 801)))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
              (pairT (consO (consO zeroO (.var 800)) (.var 801)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))) (OmegaSqMul (.var 801) (.var 802))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
              (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                     (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))))),
           OmegaSqMul (consO (.var 700) (.var 710)) (.var 711)] := fun u hu => by
        have hNF2 : u ∉ (Form.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO zeroO (.var 800)) (consO twoO (.var 801)))) (OmegaSqMul (.var 800) (.var 801))))).freeVars := by
          by_cases h0 : u = 800; exact not_mem_freeVars_ex (Or.inl h0)
          by_cases h1 : u = 801; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h1)))
          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, twoO, oneO, omegaPowO, consO_vars, Term.vars] at hm; omega) (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
        have hNF3 : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO zeroO (.var 800)) (.var 801)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))) (OmegaSqMul (.var 801) (.var 802)))))).freeVars := by
          by_cases h0 : u = 800; exact not_mem_freeVars_ex (Or.inl h0)
          by_cases h1 : u = 801; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h1)))
          by_cases h2 : u = 802; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h2)))))
          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm; omega) (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
        have hNF4 : u ∉ (Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804)))))))).freeVars := by
          by_cases h0 : u = 800; exact not_mem_freeVars_ex (Or.inl h0)
          by_cases h1 : u = 801; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h1)))
          by_cases h2 : u = 802; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h2)))))
          by_cases h3 : u = 803; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h3)))))))
          by_cases h4 : u = 804; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h4)))))))))
          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm; omega) (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))))
        exact freshInCtx_cons hNF4 (freshInCtx_cons (not_mem_freeVars_or hNF3 hNF4) (freshInCtx_cons (not_mem_freeVars_or hNF2 (not_mem_freeVars_or hNF3 hNF4)) (hFr u (by rcases hu with h | h; exact Or.inl (by omega); exact Or.inr h))))
      refine exE_as 800 10 assumeHead
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _))))))
        (by decide) (hFrC4 800 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hFrC4 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))))))))) ?_
      have hSub10 : (Form.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))).subst 800 (.var 10) =
          .ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 10) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 10) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804)))))) := by
        simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, show (803 : Nat) ≠ 800 by decide, show (804 : Nat) ≠ 800 by decide,
          ↓reduceIte, PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 800 (Or.inl (by decide)), Term.subst,
          show (700 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 800 by decide]
      haveP hEx4 : Form.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 10) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 10) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804)))))) := by
        rw [← hSub10]; exact assumeHead
      have hFrC4' : ∀ u, (11 ≤ u ∧ u ≤ 14) ∨ (801 ≤ u ∧ u ≤ 804) → FreshInCtx u
          [((Form.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))).subst 800 (.var 10)),
           Form.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))),
           Form.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO zeroO (.var 800)) (.var 801)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))) (OmegaSqMul (.var 801) (.var 802))))))
            (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                   (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804)))))))),
           Form.or (.ex 800 (.ex 801 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
            (pairT (consO zeroO (.var 800)) (consO twoO (.var 801)))) (OmegaSqMul (.var 800) (.var 801)))))
            (.or (.ex 800 (.ex 801 (.ex 802 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
              (pairT (consO (consO zeroO (.var 800)) (.var 801)) (consO (consO zeroO (consO zeroO (consO zeroO (.var 800)))) (.var 802)))) (OmegaSqMul (.var 801) (.var 802))))))
              (.ex 800 (.ex 801 (.ex 802 (.ex 803 (.ex 804 (.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
              (pairT (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 803))
                     (consO (consO (consO (.var 800) (.var 801)) (.var 802)) (.var 804)))) (OmegaSqMul (.var 803) (.var 804))))))))),
           OmegaSqMul (consO (.var 700) (.var 710)) (.var 711)] := fun u hu => by
        refine freshInCtx_cons (by
          rw [hSub10]
          by_cases h1 : u = 801; exact not_mem_freeVars_ex (Or.inl h1)
          by_cases h2 : u = 802; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h2)))
          by_cases h3 : u = 803; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h3)))))
          by_cases h4 : u = 804; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h4)))))))
          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm; omega) (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))))
          (hFrC4 u (by rcases hu with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      refine exE4_as 801 802 803 804 11 12 13 14 hEx4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (omegaSqMul_boundIn _ _)) ⟨by omega, by omega, by omega, by omega⟩
        ⟨hFrC4' 801 (Or.inr (by omega)), hFrC4' 802 (Or.inr (by omega)), hFrC4' 803 (Or.inr (by omega)), hFrC4' 804 (Or.inr (by omega))⟩
        ⟨hGNF 801 (Or.inr (by omega)), hGNF 802 (Or.inr (by omega)), hGNF 803 (Or.inr (by omega)), hGNF 804 (Or.inr (by omega))⟩
        ⟨hFrC4' 11 (Or.inl (by omega)), hFrC4' 12 (Or.inl (by omega)), hFrC4' 13 (Or.inl (by omega)), hFrC4' 14 (Or.inl (by omega))⟩
        ⟨hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega)), hGNF 14 (Or.inl (by omega))⟩
        ⟨not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, pairT_vars, consO_vars, Term.vars] at hm) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))⟩ ?_
      haveP hW : Form.and (.eq (pairT (consO (.var 700) (.var 710)) (.var 711))
          (pairT (consO (consO (consO (.var 10) (.var 11)) (.var 12)) (.var 13))
                 (consO (consO (consO (.var 10) (.var 11)) (.var 12)) (.var 14)))) (OmegaSqMul (.var 13) (.var 14)) := by
        simpa only [Form.and, Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, show (804 : Nat) ≠ 801 by decide,
          show (803 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 802 by decide, show (804 : Nat) ≠ 803 by decide, ↓reduceIte,
          PAKit.Code.pairT_subst, consO_subst, omegaSqMul_subst _ _ 801 (Or.inl (by decide)), omegaSqMul_subst _ _ 802 (Or.inl (by decide)),
          omegaSqMul_subst _ _ 803 (Or.inl (by decide)), omegaSqMul_subst _ _ 804 (Or.inl (by decide)), Term.subst,
          show (10 : Nat) ≠ 801 by decide, show (10 : Nat) ≠ 802 by decide, show (10 : Nat) ≠ 803 by decide, show (10 : Nat) ≠ 804 by decide,
          show (11 : Nat) ≠ 802 by decide, show (11 : Nat) ≠ 803 by decide, show (11 : Nat) ≠ 804 by decide,
          show (12 : Nat) ≠ 803 by decide, show (12 : Nat) ≠ 804 by decide, show (13 : Nat) ≠ 804 by decide,
          show (700 : Nat) ≠ 801 by decide, show (700 : Nat) ≠ 802 by decide, show (700 : Nat) ≠ 803 by decide, show (700 : Nat) ≠ 804 by decide,
          show (710 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 802 by decide, show (710 : Nat) ≠ 803 by decide, show (710 : Nat) ≠ 804 by decide,
          show (711 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 802 by decide, show (711 : Nat) ≠ 803 by decide, show (711 : Nat) ≠ 804 by decide] using assumeHead
      haveP hp := pair_inj (andEL hW); haveP hc := consO_inj (andEL hp)
      exact hMkRes (tbv 700) (tbv 14)
        (eqTrans (andER hp) (consO_congr (eqSymm (andEL hc)) (eqRefl _)))
        (add2O_congr (termBelow_consO (termBelow_consO (tbv 10) (tbv 11)) (tbv 12)) (termBelow_consO (termBelow_consO (tbv 10) (tbv 11)) (tbv 12))
          (tbv 700) (tbv 700) (eqSymm (andEL hc)) (eqSymm (andEL hc))
          (add2O_cons_pos (termBelow_consO (tbv 10) (tbv 11)) (tbv 12) (consO_ne_zero (.var 10) (.var 11))))
        (omegaSqMul_congr (to900v 13) (to900v 14) (to900v 710) (to900v 14) (eqSymm (andER hc)) (eqRefl _) (andER hW))
  have hI := inst_closed_fn3 (Γ := Γ) (fun e' r' b' => .imp (OmegaSqMul (consO e' r') b') (Res e' r' b'))
    (fun _ _ _ => allBoundIn_imp (omegaSqMul_boundIn _ _) (hResB _ _ _))
    (fun _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne2 : (822 : Nat) ≠ v := by omega
      have hne3 : (823 : Nat) ≠ v := by omega
      simp only [Res, Form.ex, Form.and, Form.subst, hne2, hne3, ↓reduceIte, omegaSqMul_subst _ _ v hv9, add2O_subst _ _ v ⟨by omega, by omega⟩, consO_subst, Term.subst])
    he hr hb hCl
  exact impE hI h

theorem add2O_isRawE0 {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hR : Prov Γ (IsRawE0 e)) (hA : Prov Γ (Add2O e e')) : Prov Γ (IsRawE0 e') := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsRawE0 (.var 700)) (.imp (Add2O (.var 700) (.var 710)) (IsRawE0 (.var 710)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI ?_)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z [Add2O (.var 700) (.var 710), IsRawE0 (.var 700)] := fun z hz =>
      freshInCtx_cons (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (IsRawE0 (.var 710)).freeVars := fun z hz =>
      hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
    refine add2O_cases 10 11 (by omega) (by omega) (by omega) (tbv 700) (tbv 710)
      ⟨hFr 820 (Or.inr (by omega)), hFr 821 (Or.inr (by omega))⟩ ⟨hGNF 820 (Or.inr (by omega)), hGNF 821 (Or.inr (by omega))⟩
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega))⟩ ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_ ?_
    · exact isRawE0_congr (termBelow_twoO 800) (tbv 710) (eqSymm (andER assumeHead)) isRawE0_two
    · haveP hR10 := andER (isRawE0_cons_inv tb0 (tbv 10)
        (isRawE0_congr (tbv 700) (termBelow_consO tb0 (tbv 10)) (andEL assumeHead) (weakHead (weakHead assumeHead))))
      exact isRawE0_congr (termBelow_consO tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10)))) (tbv 710) (eqSymm (andER assumeHead))
        (isRawE0_cons tb0 (termBelow_consO tb0 (termBelow_consO tb0 (tbv 10))) isRawE0_zero
          (isRawE0_cons tb0 (termBelow_consO tb0 (tbv 10)) isRawE0_zero (isRawE0_cons tb0 (tbv 10) isRawE0_zero hR10)))
    · exact isRawE0_congr (tbv 700) (tbv 710) (eqSymm (andER (andER assumeHead))) (weakHead (weakHead assumeHead))
  have hI := inst_closed_fn2 (Γ := Γ) (fun e1 e2 => .imp (IsRawE0 e1) (.imp (Add2O e1 e2) (IsRawE0 e2)))
    (fun _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (add2O_boundIn _ _) (isRawE0_boundIn _)))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, add2O_subst _ _ v ⟨by omega, by omega⟩])
    he he' hCl
  exact impE (impE hI hR) hA

theorem add2O_ne_zero {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hR : Prov Γ (IsRawE0 e)) (hA : Prov Γ (Add2O e e')) : Prov Γ (.neg (.eq e' zeroO)) :=
  negI (negE (ltO_zero_neg (termBelow_oneO 800)) (ltO_congr (termBelow_oneO 800) he' (termBelow_oneO 800) tb0 (eqRefl _) assumeHead (weakHead (add2O_gt_one he he' hR hA))))

theorem appendO_ne_zero_left {Γ : List Form} {a w m : Term}
    (ha : TermBelow 800 a) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hne : Prov Γ (.neg (.eq a zeroO))) (hAp : Prov Γ (AppendO a w m)) : Prov Γ (.neg (.eq m zeroO)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (.neg (.eq (.var 700) zeroO)) (.imp (AppendO (.var 700) (.var 710) (.var 711)) (.neg (.eq (.var 711) zeroO))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_))))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z [AppendO (.var 700) (.var 710) (.var 711), .neg (.eq (.var 700) zeroO)] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (Form.neg (.eq (.var 711) zeroO)).freeVars := fun z hz hm => by
      simp [Form.freeVars, Term.vars] at hm; omega
    refine appendO_cases 10 11 12 (tbv 700) (tbv 710) (tbv 711) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
      (botE (negE (weakHead (weakHead assumeHead)) (andEL assumeHead)))
      (negI (negE (consO_ne_zero (.var 10) (.var 12)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) assumeHead)))
  have hI := inst_closed_fn3 (Γ := Γ) (fun a' w' m' => .imp (.neg (.eq a' zeroO)) (.imp (AppendO a' w' m') (.neg (.eq m' zeroO))))
    (fun _ _ _ => allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))
    (fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, appendO_subst (x := v) hv9, Term.subst])
    ha hw hm hCl
  exact impE (impE hI hne) hAp

theorem appendO_cons_elim {Γ : List Form} {e r w m : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (h : Prov Γ (AppendO (consO e r) w m)) :
    Prov Γ (.ex 825 (.and (.eq m (consO e (.var 825))) (AppendO r w (.var 825)))) := by
  let Res (e' r' w' m' : Term) : Form := .ex 825 (.and (.eq m' (consO e' (.var 825))) (AppendO r' w' (.var 825)))
  have hResB : ∀ e' r' w' m', AllBoundIn 800 906 (Res e' r' w' m') := fun _ _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.imp (AppendO (consO (.var 700) (.var 710)) (.var 711) (.var 712)) (Res (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z [AppendO (consO (.var 700) (.var 710)) (.var 711) (.var 712)] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)) (freshInCtx_nil _)
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (Res (.var 700) (.var 710) (.var 711) (.var 712)).freeVars := fun z hz => by
      by_cases h8 : z = 825
      · exact not_mem_freeVars_ex (Or.inl h8)
      · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
    refine appendO_cases 10 11 12 (termBelow_consO (tbv 700) (tbv 710)) (tbv 711) (tbv 712) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by
        simp only [Res, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
        rcases hz.1 with (h | h) | h
        · simp [Term.vars] at h; omega
        · simp [consO_vars, Term.vars] at h; rcases h with h | h; omega; exact absurd h hz.2
        · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h) with h | h | h <;> simp [Term.vars] at h
          omega; omega; exact absurd h hz.2)
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
      (botE (negE (consO_ne_zero (.var 700) (.var 710)) (andEL assumeHead))) ?_
    haveP hInj := consO_inj (andEL assumeHead)
    refine exI_below 825 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (tbv 12) ?_
    simp only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 825 by decide, show (710 : Nat) ≠ 825 by decide, show (711 : Nat) ≠ 825 by decide, show (712 : Nat) ≠ 825 by decide]
    exact andI (eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL hInj)) (eqRefl _)))
      (appendO_congr (tbv 11) (tbv 711) (tbv 12) (tbv 710) (tbv 711) (tbv 12) (eqSymm (andER hInj)) (eqRefl _) (eqRefl _) (andER (andER assumeHead)))
  have hI := inst_closed_fn4 (Γ := Γ) (fun e' r' w' m' => .imp (AppendO (consO e' r') w' m') (Res e' r' w' m'))
    (fun _ _ _ _ => allBoundIn_imp (appendO_boundIn _ _ _) (hResB _ _ _ _))
    (fun _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne : (825 : Nat) ≠ v := by omega
      simp only [Res, Form.ex, Form.and, Form.subst, hne, ↓reduceIte, appendO_subst (x := v) hv9, consO_subst, Term.subst])
    he hr hw hm hCl
  exact impE hI h

theorem omegaSqMul_total {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hR : Prov Γ (IsRawE0 a)) : Prov Γ (.ex 825 (OmegaSqMul a (.var 825))) := by
  let F : Form := .imp (IsRawE0 (.var 0)) (.ex 825 (OmegaSqMul (.var 0) (.var 825)))
  have hFB : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (omegaSqMul_boundIn _ _)))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hu
    rcases hu with h1 | ⟨h2, hn⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; exact absurd h hn
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (impI ?_)
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z [IsRawE0 (.var 0), ih] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → z ∉ (Form.ex 825 (OmegaSqMul (.var 0) (.var 825))).freeVars := fun z hz => by
      by_cases h8 : z = 825
      · exact not_mem_freeVars_ex (Or.inl h8)
      · exact not_mem_freeVars_ex (Or.inr (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
                      rcases omegaSqMul_freeVars _ _ z hz.1 with h | h <;> simp [Term.vars] at h; omega; exact absurd h hz.2)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · refine exI_below 825 zeroO _ (omegaSqMul_boundIn _ _) tb0 ?_
      simp only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 825 by decide]
      exact omegaSqMul_congr (to900 tb0) (to900 tb0) (to900v 0) (to900 tb0) (eqSymm assumeHead) (eqRefl _) omegaSqMul_zero
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: [IsRawE0 (.var 0), ih]
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 13) ∨ z = 825 → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
      refine exE_as 825 12 (add2O_total (tbv 10) (andEL (andER assumeHead))) (add2O_boundIn _ _) (by decide)
        (hFr1 825 (Or.inr rfl)) (hGNF 825 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
        (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hAdd12 : Add2O (.var 10) (.var 12) := by
        simpa only [add2O_subst _ _ 825 ⟨by decide, by decide⟩, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 825 by decide] using assumeHead
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead assumeHead))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.ex, Form.subst, show (825 : Nat) ≠ 0 by decide, ↓reduceIte, isRawE0_subst (x := 0) (Or.inl (by decide)),
        omegaSqMul_subst _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hExB := impE hIH (andER (andER (weakHead assumeHead)))
      let Δ2 := (Add2O (.var 10) (.var 825)).subst 825 (.var 12) :: Δ1
      have hFr2 : ∀ z, z = 13 ∨ z = 825 → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [add2O_subst _ _ 825 ⟨by decide, by decide⟩, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 825 by decide]
                            exact add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr rfl))
      refine exE_as 825 13 hExB (omegaSqMul_boundIn _ _) (by decide)
        (hFr2 825 (Or.inr rfl)) (hGNF 825 (Or.inr (by omega))) (hFr2 13 (Or.inl rfl)) (hGNF 13 (Or.inl (by omega)))
        (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hRec13 : OmegaSqMul (.var 11) (.var 13) := by
        simpa only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 825 by decide] using assumeHead
      refine exI_below 825 (consO (.var 12) (.var 13)) _ (omegaSqMul_boundIn _ _) (termBelow_consO (tbv 12) (tbv 13)) ?_
      simp only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 825 by decide]
      exact omegaSqMul_congr (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900 (termBelow_consO (tbv 12) (tbv 13)))
        (to900v 0) (to900 (termBelow_consO (tbv 12) (tbv 13))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
        (omegaSqMul_cons (tbv 10) (tbv 11) (tbv 12) (tbv 13) (andEL (andER (weakHead (weakHead assumeHead)))) (weakHead hAdd12) hRec13)
  have hI := inst0 (Γ := Γ) hCl0 (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (omegaSqMul_boundIn _ _))) ha
  simp only [F, Form.ex, Form.subst, show (825 : Nat) ≠ 0 by decide, ↓reduceIte, isRawE0_subst (x := 0) (Or.inl (by decide)),
    omegaSqMul_subst _ _ 0 (Or.inl (by decide)), Term.subst] at hI
  exact impE hI hR

theorem omegaSqMul_unique {Γ : List Form} {a b1 b2 : Term}
    (ha : TermBelow 800 a) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (hR : Prov Γ (IsRawE0 a)) (h1 : Prov Γ (OmegaSqMul a b1)) (h2 : Prov Γ (OmegaSqMul a b2)) :
    Prov Γ (.eq b1 b2) := by
  let inner (a' b1' b2' : Term) : Form := .imp (IsRawE0 a') (.imp (OmegaSqMul a' b1') (.imp (OmegaSqMul a' b2') (.eq b1' b2')))
  have hIB : ∀ x y z, AllBoundIn 800 906 (inner x y z) := fun _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_eq _ _ _ _)))
  have hISub : ∀ x y z v, (v < 800 ∨ 906 ≤ v) → ∀ s, (inner x y z).subst v s = inner (x.subst v s) (y.subst v s) (z.subst v s) :=
    fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9]
  let F : Form := .all 710 (.all 711 (inner (.var 0) (.var 710) (.var 711)))
  have hFB : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _)))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨⟨h1 | h2 | h3 | h4, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases omegaSqMul_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h; exact h; omega
    · simp [Term.vars] at h4; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [OmegaSqMul (.var 0) (.var 711), OmegaSqMul (.var 0) (.var 710), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (Form.eq (.var 710) (.var 711)).freeVars := fun z hz =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead)) ?_ ?_
    · haveP hb10 := omegaSqMul_elim_zero (tbv 710) (omegaSqMul_congr (to900v 0) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hb20 := omegaSqMul_elim_zero (tbv 711) (omegaSqMul_congr (to900v 0) (to900v 711) (to900 tb0) (to900v 711) assumeHead (eqRefl _) (weakHead assumeHead))
      exact eqTrans hb10 (eqSymm hb20)
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ (822 ≤ z ∧ z ≤ 823) → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      haveP hEx1 := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE2_as 822 823 12 13 hEx1 ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
        (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      have hSub1 : ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
          .and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
      haveP hU1 : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        rw [← hSub1]; exact assumeHead
      let Δ2 := ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 15) ∨ (822 ≤ z ∧ z ≤ 823) → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by
          rw [hSub1]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hEx2 := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 711)
        (omegaSqMul_congr (to900v 0) (to900v 711) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 711) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE2_as 822 823 14 15 hEx2 ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr2 822 (Or.inr (by omega))) (hFr2 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hFr2 15 (Or.inl (by omega)))
        (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      haveP hU2 : Form.and (.eq (.var 711) (consO (.var 14) (.var 15))) (.and (Add2O (.var 10) (.var 14)) (OmegaSqMul (.var 11) (.var 15))) := by
        simpa only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (14 : Nat) ≠ 823 by decide, show (711 : Nat) ≠ 822 by decide, show (711 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide] using assumeHead
      haveP hEqE := add2O_unique (tbv 10) (tbv 12) (tbv 14) (andEL (andER (weakHead hU1))) (andEL (andER hU2))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ 710 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE 711 (.var 15) _ (safe_of_boundIn_below (hIB _ _ _) (tbv 15)) hI1
      simp only [hISub _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 711 by decide, show (13 : Nat) ≠ 711 by decide] at hI2
      haveP hEqB := impE (impE (impE hI2 (andER (andER (weakHead (weakHead assumeHead))))) (andER (andER (weakHead hU1)))) (andER (andER hU2))
      exact eqTrans (andEL (weakHead hU1)) (eqTrans (consO_congr hEqE hEqB) (eqSymm (andEL hU2)))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (inner (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) ?_))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: boundVars (inner (.var 0) (.var 710) (.var 711)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h; omega; omega; have := hIB _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 711 _ (allE_self 710 _ h0)
  have hI := inst_closed_fn3 (Γ := Γ) inner hIB hISub ha hb1 hb2 hCl
  exact impE (impE (impE hI hR) h1) h2

theorem omegaSqMul_ne_zero {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hR : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hO : Prov Γ (OmegaSqMul a b)) :
    Prov Γ (.neg (.eq b zeroO)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsRawE0 (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (.imp (OmegaSqMul (.var 700) (.var 710)) (.neg (.eq (.var 710) zeroO))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
    let Δ0 := [OmegaSqMul (.var 700) (.var 710), .neg (.eq (.var 700) zeroO), IsRawE0 (.var 700)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → z ∉ (Form.neg (.eq (.var 710) zeroO)).freeVars := fun z hz hm => by
      simp [Form.freeVars, Term.vars] at hm; omega
    refine isRawE0_cases 10 11 (tbv 700) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))
      (botE (negE (weakHead (weakHead assumeHead)) assumeHead)) ?_
    let Δ1 := Form.and (.eq (.var 700) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 13) ∨ (822 ≤ z ∧ z ≤ 823) → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
          (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
        (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
    haveP hEx := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
      (omegaSqMul_congr (to900v 700) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead assumeHead))
    refine exE2_as 822 823 12 13 hEx ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
      (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
      (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
      (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
    haveP hU : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
      simpa only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
        omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
        show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide] using assumeHead
    exact negI (negE (consO_ne_zero (.var 12) (.var 13)) (eqTrans (eqSymm (andEL (weakHead hU))) assumeHead))
  have hI := inst_closed_fn2 (Γ := Γ) (fun a' b' => .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (.imp (OmegaSqMul a' b') (.neg (.eq b' zeroO)))))
    (fun _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, Term.subst])
    ha hb hCl
  exact impE (impE (impE hI hR) hne) hO

theorem omegaSqMul_isRawE0 {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hR : Prov Γ (IsRawE0 a)) (hO : Prov Γ (OmegaSqMul a b)) : Prov Γ (IsRawE0 b) := by
  let inner (a' b' : Term) : Form := .imp (IsRawE0 a') (.imp (OmegaSqMul a' b') (IsRawE0 b'))
  have hIB : ∀ x y, AllBoundIn 800 906 (inner x y) := fun _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (isRawE0_boundIn _))
  have hISub : ∀ x y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (inner x y).subst v s = inner (x.subst v s) (y.subst v s) :=
    fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9]
  let F : Form := .all 710 (inner (.var 0) (.var 710))
  have hFB : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨h1 | h2 | h3, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h; exact h; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ u h3; simp [Term.vars] at this; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI ?_)))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [OmegaSqMul (.var 0) (.var 710), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → z ∉ (IsRawE0 (.var 710)).freeVars := fun z hz =>
      hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars rawE0Body_valid _ z hz; simp [Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
    · exact isRawE0_congr tb0 (tbv 710) (eqSymm (omegaSqMul_elim_zero (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead assumeHead)))) isRawE0_zero
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 13) ∨ (822 ≤ z ∧ z ≤ 823) → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      haveP hEx := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead assumeHead))
      refine exE2_as 822 823 12 13 hEx ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
        (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      haveP hU : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        simpa only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide] using assumeHead
      haveP hR12 := add2O_isRawE0 (tbv 10) (tbv 12) (andEL (andER (weakHead assumeHead))) (andEL (andER hU))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (hIB _ _) (tbv 13)) hIH
      simp only [hISub _ _ 710 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hR13 := impE (impE hI1 (andER (andER (weakHead assumeHead)))) (andER (andER hU))
      exact isRawE0_congr (termBelow_consO (tbv 12) (tbv 13)) (tbv 710) (eqSymm (andEL hU)) (isRawE0_cons (tbv 12) (tbv 13) hR12 hR13)
  have hCl : Prov [] (.all 700 (.all 710 (inner (.var 700) (.var 710)))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) ?_)
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: boundVars (inner (.var 0) (.var 710)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h; omega; have := hIB _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 710 _ h0
  have hI := inst_closed_fn2 (Γ := Γ) inner hIB hISub ha hb hCl
  exact impE (impE hI hR) hO

theorem omegaSqMul_append_omegaMul_isCNF {Γ : List Form} {a b r w m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hCa : Prov Γ (IsCNF a)) (hO : Prov Γ (OmegaSqMul a b))
    (hRep : Prov Γ (RepeatOmegaO oneO r w)) (hAp : Prov Γ (AppendO b w m)) : Prov Γ (IsCNF m) := by
  let inner (a' b' r' w' m' : Term) : Form :=
    .imp (IsCNF a') (.imp (OmegaSqMul a' b') (.imp (RepeatOmegaO oneO r' w') (.imp (AppendO b' w' m') (IsCNF m'))))
  have hIB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
    allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (appendO_boundIn _ _ _) (isCNF_boundIn _))))
  have hISub : ∀ t0 t1 t2 t3 t4 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isCNF_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, repeatOmegaO_subst (x := v) hv9, appendO_subst (x := v) hv9, oneO, omegaPowO, consO_subst, Term.subst]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _ _ _)))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h3) with h | h | h <;> simp [oneO, omegaPowO, consO_vars, Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h4) with h | h | h <;> simp [Term.vars] at h <;> omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h5; simp [Term.vars] at this; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI ?_))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [AppendO (.var 710) (.var 712) (.var 713), RepeatOmegaO oneO (.var 711) (.var 712), OmegaSqMul (.var 0) (.var 710), IsCNF (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (IsCNF (.var 713)).freeVars := fun z hz =>
      hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by have := hornDerivable_freeVars isCNFBody_valid _ z hz; simp [Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (isCNF_to_raw (tbv 0) (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
    · haveP hb0 := omegaSqMul_elim_zero (tbv 710) (omegaSqMul_congr (to900v 0) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      haveP hmEq := appendO_unique tb0 (tbv 712) (tbv 713) (tbv 712)
        (appendO_congr (tbv 710) (tbv 712) (tbv 713) tb0 (tbv 712) (tbv 713) hb0 (eqRefl _) (eqRefl _) (weakHead assumeHead)) (appendO_zero (tbv 712))
      exact isCNF_congr (tbv 712) (tbv 713) (eqSymm hmEq) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 711) (tbv 712) isCNF_one (weakHead (weakHead assumeHead)))
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hC10_11 := isCNF_cons_inv (tbv 10) (tbv 11) (isCNF_congr (tbv 0) (termBelow_consO (tbv 10) (tbv 11)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hExB := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE2_as 822 823 12 13 hExB ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
        (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      have hSubB : ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
          .and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
      haveP hUB : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        rw [← hSubB]; exact assumeHead
      let Δ2 := ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by
          rw [hSubB]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExM := appendO_cons_elim (tbv 12) (tbv 13) (tbv 712) (tbv 713)
        (appendO_congr (tbv 710) (tbv 712) (tbv 713) (termBelow_consO (tbv 12) (tbv 13)) (tbv 712) (tbv 713) (andEL hUB) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE_as 825 14 hExM (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
        (hFr2 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
      have hSubM : (Form.and (.eq (.var 713) (consO (.var 12) (.var 825))) (AppendO (.var 13) (.var 712) (.var 825))).subst 825 (.var 14) =
          .and (.eq (.var 713) (consO (.var 12) (.var 14))) (AppendO (.var 13) (.var 712) (.var 14)) := by
        simp only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (12 : Nat) ≠ 825 by decide, show (13 : Nat) ≠ 825 by decide, show (712 : Nat) ≠ 825 by decide, show (713 : Nat) ≠ 825 by decide]
      haveP hUM : Form.and (.eq (.var 713) (consO (.var 12) (.var 14))) (AppendO (.var 13) (.var 712) (.var 14)) := by
        rw [← hSubM]; exact assumeHead
      haveP hC12 := add2O_isCNF (tbv 10) (tbv 12) (andEL (weakHead (weakHead hC10_11))) (andEL (andER (weakHead hUB)))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
        ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
        ↓reduceIte, hISub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE_self 711 _ hI1
      haveP hI3 := allE_self 712 _ hI2
      haveP hI4 := allE 713 (.var 14) _ (safe_of_boundIn_below (hIB _ _ _ _ _) (tbv 14)) hI3
      simp only [hISub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 713 by decide, show (13 : Nat) ≠ 713 by decide, show (711 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide] at hI4
      haveP hC14 := impE (impE (impE (impE hI4 (andER (weakHead (weakHead hC10_11)))) (andER (andER (weakHead hUB)))) (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER hUM)
      let Δ3 := (Form.and (.eq (.var 713) (consO (.var 12) (.var 825))) (AppendO (.var 13) (.var 712) (.var 825))).subst 825 (.var 14) :: Δ2
      have hFr3 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by
          rw [hSubM]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      -- Case split on t = var 11: zero vs consO 15 16!
      refine isRawE0_cases 15 16 (tbv 11) (by omega) (by omega) (by omega)
        (fun y hy => hFr3 y (Or.inr hy)) (fun z hz => by have := hornDerivable_freeVars isCNFBody_valid _ z hz; simp [Term.vars] at this; omega)
        (hFr3 15 (Or.inl (by omega))) (hFr3 16 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (andER (andER (weakHead (weakHead assumeHead)))) ?_ ?_
      · -- t = 0 -> b' = 0 -> m' = w = RepeatOmegaO oneO r!
        haveP hb'0 := omegaSqMul_elim_zero (tbv 13) (omegaSqMul_congr (to900v 11) (to900v 13) (to900 tb0) (to900v 13) assumeHead (eqRefl _) (andER (andER (weakHead (weakHead hUB)))))
        haveP hm'w := appendO_unique tb0 (tbv 712) (tbv 14) (tbv 712)
          (appendO_congr (tbv 13) (tbv 712) (tbv 14) tb0 (tbv 712) (tbv 14) hb'0 (eqRefl _) (eqRefl _) (andER (weakHead hUM))) (appendO_zero (tbv 712))
        let Δ4 := Form.eq (.var 11) zeroO :: Δ3
        have hFr4 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine repeatOmegaO_cases 17 18 19 (termBelow_oneO 800) (tbv 711) (tbv 712) ⟨by omega, by omega, by omega⟩
          (fun y hy => hFr4 y (Or.inr hy)) (fun z hz => by have := hornDerivable_freeVars isCNFBody_valid _ z hz; simp [Term.vars] at this; omega)
          ⟨hFr4 17 (Or.inl (by omega)), hFr4 18 (Or.inl (by omega)), hFr4 19 (Or.inl (by omega))⟩
          ⟨hGNF 17 (Or.inl (by omega)), hGNF 18 (Or.inl (by omega)), hGNF 19 (Or.inl (by omega))⟩
          ⟨by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
        · exact isCNF_congr (termBelow_consO (tbv 12) tb0) (tbv 713)
            (eqTrans (consO_congr (eqRefl _) (eqTrans (eqSymm (andER assumeHead)) (eqSymm (weakHead hm'w)))) (eqSymm (andEL (weakHead (weakHead hUM)))))
            (isCNF_omegaPow (tbv 12) (weakHead (weakHead hC12)))
        · haveP h1Lt12 := add2O_gt_one (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (andER (weakHead (weakHead (weakHead hUB)))))
          haveP hC19 := isCNF_congr (tbv 14) (termBelow_consO (termBelow_oneO 800) (tbv 19)) (eqTrans (weakHead hm'w) (andEL (andER assumeHead))) (weakHead (weakHead hC14))
          exact isCNF_congr (termBelow_consO (tbv 12) (termBelow_consO (termBelow_oneO 800) (tbv 19))) (tbv 713)
            (eqTrans (consO_congr (eqRefl _) (eqTrans (eqSymm (andEL (andER assumeHead))) (eqSymm (weakHead hm'w)))) (eqSymm (andEL (weakHead (weakHead hUM)))))
            (isCNF_cons_cons (tbv 12) (termBelow_oneO 800) (tbv 19) (orIR h1Lt12) (weakHead (weakHead hC12)) hC19)
      · -- t = consO 15 16 -> b' = consO 17 18 -> m' = consO 17 19 -> e2' ≤ e'!
        let Δ4 := Form.and (.eq (.var 11) (consO (.var 15) (.var 16))) (.and (IsRawE0 (.var 15)) (IsRawE0 (.var 16))) :: Δ3
        have hFr4 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
          freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
            (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        haveP hExB2 := omegaSqMul_elim_cons (tbv 15) (tbv 16) (tbv 13)
          (omegaSqMul_congr (to900v 11) (to900v 13) (to900 (termBelow_consO (tbv 15) (tbv 16))) (to900v 13) (andEL assumeHead) (eqRefl _) (andER (andER (weakHead (weakHead hUB)))))
        refine exE2_as 822 823 17 18 hExB2 ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
          (by omega) (by omega) (by omega) (hFr4 822 (Or.inr (by omega))) (hFr4 823 (Or.inr (by omega)))
          (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr4 17 (Or.inl (by omega))) (hFr4 18 (Or.inl (by omega)))
          (hGNF 17 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
        have hSubB2 : ((Form.and (.eq (.var 13) (consO (.var 822) (.var 823))) (.and (Add2O (.var 15) (.var 822)) (OmegaSqMul (.var 16) (.var 823)))).subst 822 (.var 17)).subst 823 (.var 18) =
            .and (.eq (.var 13) (consO (.var 17) (.var 18))) (.and (Add2O (.var 15) (.var 17)) (OmegaSqMul (.var 16) (.var 18))) := by
          simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
            omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (15 : Nat) ≠ 822 by decide, show (15 : Nat) ≠ 823 by decide, show (16 : Nat) ≠ 822 by decide, show (16 : Nat) ≠ 823 by decide,
            show (17 : Nat) ≠ 823 by decide, show (13 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
        haveP hUB2 : Form.and (.eq (.var 13) (consO (.var 17) (.var 18))) (.and (Add2O (.var 15) (.var 17)) (OmegaSqMul (.var 16) (.var 18))) := by
          rw [← hSubB2]; exact assumeHead
        let Δ5 := ((Form.and (.eq (.var 13) (consO (.var 822) (.var 823))) (.and (Add2O (.var 15) (.var 822)) (OmegaSqMul (.var 16) (.var 823)))).subst 822 (.var 17)).subst 823 (.var 18) :: Δ4
        have hFr5 : ∀ z, (19 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
          freshInCtx_cons (by
            rw [hSubB2]
            exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
              (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        haveP hExM2 := appendO_cons_elim (tbv 17) (tbv 18) (tbv 712) (tbv 14)
          (appendO_congr (tbv 13) (tbv 712) (tbv 14) (termBelow_consO (tbv 17) (tbv 18)) (tbv 712) (tbv 14) (andEL hUB2) (eqRefl _) (eqRefl _) (andER (weakHead (weakHead hUM))))
        refine exE_as 825 19 hExM2 (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
          (hFr5 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr5 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
        haveP hUM2 : Form.and (.eq (.var 14) (consO (.var 17) (.var 19))) (AppendO (.var 18) (.var 712) (.var 19)) := by
          simpa only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (17 : Nat) ≠ 825 by decide, show (18 : Nat) ≠ 825 by decide, show (712 : Nat) ≠ 825 by decide, show (14 : Nat) ≠ 825 by decide] using assumeHead
        haveP hOrd := isCNF_cons_cons_inv (tbv 10) (tbv 15) (tbv 16)
          (isCNF_congr (tbv 0) (termBelow_consO (tbv 10) (termBelow_consO (tbv 15) (tbv 16)))
            (eqTrans (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_congr (eqRefl _) (andEL (weakHead (weakHead assumeHead)))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        haveP hOrd' : Form.or (.eq (.var 12) (.var 17)) (LtO (.var 17) (.var 12)) :=
          orE hOrd
            (orIL (add2O_unique (tbv 10) (tbv 12) (tbv 17) (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead hUB)))))))
              (add2O_congr (tbv 15) (tbv 17) (tbv 10) (tbv 17) (eqSymm assumeHead) (eqRefl _) (andEL (andER (weakHead (weakHead hUB2)))))))
            (orIR (add2O_strictMono (tbv 15) (tbv 10) (tbv 17) (tbv 12)
              (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              assumeHead (andEL (andER (weakHead (weakHead hUB2)))) (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead hUB)))))))))
        haveP hC17_19 := isCNF_congr (tbv 14) (termBelow_consO (tbv 17) (tbv 19)) (andEL hUM2) (weakHead (weakHead (weakHead hC14)))
        exact isCNF_congr (termBelow_consO (tbv 12) (termBelow_consO (tbv 17) (tbv 19))) (tbv 713)
          (eqTrans (consO_congr (eqRefl _) (eqSymm (andEL hUM2))) (eqSymm (andEL (weakHead (weakHead (weakHead hUM))))))
          (isCNF_cons_cons (tbv 12) (tbv 17) (tbv 19) hOrd' (weakHead (weakHead (weakHead hC12))) hC17_19)
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) ?_))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h; omega; omega; omega; omega; have := hIB _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0)))
  have hI := inst_closed_fn5 (Γ := Γ) inner hIB hISub ha hb hr hw hm hCl
  exact impE (impE (impE (impE hI hCa) hO) hRep) hAp

theorem omegaSqMul_isCNF {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hCa : Prov Γ (IsCNF a)) (hO : Prov Γ (OmegaSqMul a b)) : Prov Γ (IsCNF b) :=
  omegaSqMul_append_omegaMul_isCNF ha hb tb0 tb0 hb hCa hO (repeatOmegaO_zero (termBelow_oneO 800))
    (appendO_zero_right_intro hb (omegaSqMul_isRawE0 ha hb (isCNF_to_raw ha hCa) hO))

theorem not_isSuccO_cons_of_ne_zero {Γ : List Form} {e t : Term} (he : TermBelow 800 e) (ht : TermBelow 800 t)
    (hne : Prov Γ (.neg (.eq e zeroO))) (hnt : Prov Γ (.neg (IsSuccO t))) :
    Prov Γ (.neg (IsSuccO (consO e t))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (.neg (.eq (.var 700) zeroO)) (.imp (.neg (IsSuccO (.var 710))) (.neg (IsSuccO (consO (.var 700) (.var 710)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (negI ?_))))
    let Δ0 := [IsSuccO (consO (.var 700) (.var 710)), .neg (IsSuccO (.var 710)), .neg (.eq (.var 700) zeroO)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm)
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ Form.bot.freeVars := fun _ _ hm => by
      simp [Form.bot, Form.freeVars, Term.vars] at hm
    refine isSuccO_cases 10 11 12 (termBelow_consO (tbv 700) (tbv 710)) ⟨by omega, by omega, by omega⟩
      (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.bot, Form.freeVars, Term.vars] at hz)
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩ assumeHead
      (negE (weakHead (weakHead (weakHead assumeHead))) (andEL (consO_inj assumeHead)))
      (negE (weakHead (weakHead assumeHead)) (isSuccO_congr (termBelow_consO (tbv 11) (tbv 12)) (tbv 710) (eqSymm (andER (consO_inj (andEL assumeHead)))) (andER assumeHead)))
  have hI := inst_closed_fn2 (Γ := Γ) (fun e' t' => .imp (.neg (.eq e' zeroO)) (.imp (.neg (IsSuccO t')) (.neg (IsSuccO (consO e' t')))))
    (fun _ _ => allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (allBoundIn_neg (isSuccO_boundIn _)) (allBoundIn_neg (isSuccO_boundIn _))))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isSuccO_subst (x := v) hv9, consO_subst, Term.subst])
    he ht hCl
  exact impE (impE hI hne) hnt

theorem repeatOmegaO_oneO_not_isSucc {Γ : List Form} {r w : Term} (hr : TermBelow 800 r) (hw : TermBelow 800 w)
    (h : Prov Γ (RepeatOmegaO oneO r w)) : Prov Γ (.neg (IsSuccO w)) := by
  let inner (r' w' : Term) : Form := .imp (RepeatOmegaO oneO r' w') (.neg (IsSuccO w'))
  have hIB : ∀ x y, AllBoundIn 800 906 (inner x y) := fun _ _ =>
    allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_neg (isSuccO_boundIn _))
  have hISub : ∀ x y v, (v < 800 ∨ 906 ≤ v) → ∀ s, (inner x y).subst v s = inner (x.subst v s) (y.subst v s) :=
    fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [inner, Form.subst, repeatOmegaO_subst (x := v) hv9, isSuccO_subst (x := v) hv9, oneO, omegaPowO, consO_subst, Term.subst]
  let F : Form := .all 710 (inner (.var 700) (.var 710))
  have hFSub : ∀ s, F.subst 700 s = .all 710 (inner s (.var 710)) := fun s => by
    simp only [F, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte, hISub _ _ 700 (Or.inl (by decide)), Term.subst]
  have hCl0 : Prov [] (.all 700 F) := by
    refine indOn 700 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub .zero]
      refine allI 710 (freshInCtx_nil _) (impI ?_)
      haveP hw0 := repeatOmegaO_unique (termBelow_oneO 800) tb0 (tbv 710) tb0 assumeHead (repeatOmegaO_zero (termBelow_oneO 800))
      exact negI (negE isSuccO_not_zero (isSuccO_congr (tbv 710) tb0 (weakHead hw0) assumeHead))
    · rw [hFSub (.succ (.var 700))]
      refine allI 710 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      let Δ0 := [RepeatOmegaO oneO (.succ (.var 700)) (.var 710), F]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
          (by intro hm; simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm)))) (freshInCtx_nil _))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (Form.neg (IsSuccO (.var 710))).freeVars := fun z hz hm => by
        simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm
      refine repeatOmegaO_cases 10 11 12 (termBelow_oneO 800) (termBelow_succ (tbv 700)) (tbv 710) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr y (Or.inr hy))
        (fun z hz => by simp [Form.freeVars] at hz; have := hornDerivable_freeVars isSuccBody_valid _ z hz; simp [Term.vars] at this; omega)
        ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (succNeZero (.var 700)) (andEL assumeHead))) ?_
      haveP hI := allE 710 (.var 12) _ (safe_of_boundIn_below (hIB _ _) (tbv 12)) (weakHead (weakHead assumeHead))
      simp only [hISub _ _ 710 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 710 by decide] at hI
      haveP hNS12 := impE hI (repeatOmegaO_congr (termBelow_oneO 800) (tbv 11) (tbv 12) (termBelow_oneO 800) (tbv 700) (tbv 12)
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead)))
      haveP hNSCons := not_isSuccO_cons_of_ne_zero (termBelow_oneO 800) (tbv 12) (consO_ne_zero zeroO zeroO) hNS12
      exact negI (negE (weakHead hNSCons) (isSuccO_congr (tbv 710) (termBelow_consO (termBelow_oneO 800) (tbv 12)) (andEL (andER (weakHead assumeHead))) assumeHead))
  have hI := inst_closed_fn2 (Γ := Γ) inner hIB hISub hr hw hCl0
  exact impE hI h

theorem omegaSqMul_append_omegaMul_not_isSucc {Γ : List Form} {a b r w m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hRa : Prov Γ (IsRawE0 a)) (hO : Prov Γ (OmegaSqMul a b))
    (hRep : Prov Γ (RepeatOmegaO oneO r w)) (hAp : Prov Γ (AppendO b w m)) : Prov Γ (.neg (IsSuccO m)) := by
  let inner (a' b' r' w' m' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (OmegaSqMul a' b') (.imp (RepeatOmegaO oneO r' w') (.imp (AppendO b' w' m') (.neg (IsSuccO m')))))
  have hIB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_neg (isSuccO_boundIn _)))))
  have hISub : ∀ t0 t1 t2 t3 t4 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, repeatOmegaO_subst (x := v) hv9, appendO_subst (x := v) hv9, isSuccO_subst (x := v) hv9, oneO, omegaPowO, consO_subst, Term.subst]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _ _ _)))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h3) with h | h | h <;> simp [oneO, omegaPowO, consO_vars, Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h4) with h | h | h <;> simp [Term.vars] at h <;> omega
    · have := hornDerivable_freeVars isSuccBody_valid _ z h5; simp [Term.vars] at this; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI ?_))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [AppendO (.var 710) (.var 712) (.var 713), RepeatOmegaO oneO (.var 711) (.var 712), OmegaSqMul (.var 0) (.var 710), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (Form.neg (IsSuccO (.var 713))).freeVars := fun z hz hm => by
      simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by simp [Form.freeVars] at hz; have := hornDerivable_freeVars isSuccBody_valid _ z hz; simp [Term.vars] at this; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · haveP hb0 := omegaSqMul_elim_zero (tbv 710) (omegaSqMul_congr (to900v 0) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      haveP hmEq := appendO_unique tb0 (tbv 712) (tbv 713) (tbv 712)
        (appendO_congr (tbv 710) (tbv 712) (tbv 713) tb0 (tbv 712) (tbv 713) hb0 (eqRefl _) (eqRefl _) (weakHead assumeHead)) (appendO_zero (tbv 712))
      exact negI (negE (repeatOmegaO_oneO_not_isSucc (tbv 711) (tbv 712) (weakHead (weakHead (weakHead assumeHead))))
        (isSuccO_congr (tbv 713) (tbv 712) (weakHead hmEq) assumeHead))
    · let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExB := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE2_as 822 823 12 13 hExB ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
        (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      have hSubB : ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
          .and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
      haveP hUB : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        rw [← hSubB]; exact assumeHead
      let Δ2 := ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by
          rw [hSubB]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExM := appendO_cons_elim (tbv 12) (tbv 13) (tbv 712) (tbv 713)
        (appendO_congr (tbv 710) (tbv 712) (tbv 713) (termBelow_consO (tbv 12) (tbv 13)) (tbv 712) (tbv 713) (andEL hUB) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      refine exE_as 825 14 hExM (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
        (hFr2 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
      haveP hUM : Form.and (.eq (.var 713) (consO (.var 12) (.var 14))) (AppendO (.var 13) (.var 712) (.var 14)) := by
        simpa only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (12 : Nat) ≠ 825 by decide, show (13 : Nat) ≠ 825 by decide, show (712 : Nat) ≠ 825 by decide, show (713 : Nat) ≠ 825 by decide] using assumeHead
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (a := .var 11) (tbv7 11)
        (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
        ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
        ↓reduceIte, hISub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE_self 711 _ hI1
      haveP hI3 := allE_self 712 _ hI2
      haveP hI4 := allE 713 (.var 14) _ (safe_of_boundIn_below (hIB _ _ _ _ _) (tbv 14)) hI3
      simp only [hISub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 713 by decide, show (13 : Nat) ≠ 713 by decide, show (711 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide] at hI4
      haveP hNS14 := impE (impE (impE (impE hI4 (andER (andER (weakHead (weakHead assumeHead))))) (andER (andER (weakHead hUB)))) (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER hUM)
      haveP hNe12 := add2O_ne_zero (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead assumeHead)))) (andEL (andER (weakHead hUB)))
      exact negI (negE (weakHead (not_isSuccO_cons_of_ne_zero (tbv 12) (tbv 14) hNe12 hNS14))
        (isSuccO_congr (tbv 713) (termBelow_consO (tbv 12) (tbv 14)) (andEL (weakHead hUM)) assumeHead))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) ?_))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h; omega; omega; omega; omega; have := hIB _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide, show (713 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0)))
  have hI := inst_closed_fn5 (Γ := Γ) inner hIB hISub ha hb hr hw hm hCl
  exact impE (impE (impE (impE hI hRa) hO) hRep) hAp

theorem omegaSqMul_append_omegaMul_isLimit {Γ : List Form} {a b r w m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hRa : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hO : Prov Γ (OmegaSqMul a b))
    (hRep : Prov Γ (RepeatOmegaO oneO r w)) (hAp : Prov Γ (AppendO b w m)) : Prov Γ (IsLimitO m) :=
  andI (appendO_ne_zero_left hb hw hm (omegaSqMul_ne_zero ha hb hRa hne hO) hAp)
    (omegaSqMul_append_omegaMul_not_isSucc ha hb hr hw hm hRa hO hRep hAp)

theorem omegaSqMul_append_lt_omegaSqMul {Γ : List Form} {a1 a2 b1 b2 r1 w1 m1 : Term}
    (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (hr1 : TermBelow 800 r1) (hw1 : TermBelow 800 w1) (hm1 : TermBelow 800 m1)
    (hR1 : Prov Γ (IsRawE0 a1)) (hR2 : Prov Γ (IsRawE0 a2)) (hLt : Prov Γ (LtO a1 a2))
    (hO1 : Prov Γ (OmegaSqMul a1 b1)) (hO2 : Prov Γ (OmegaSqMul a2 b2))
    (hRep : Prov Γ (RepeatOmegaO oneO r1 w1)) (hAp : Prov Γ (AppendO b1 w1 m1)) :
    Prov Γ (LtO m1 b2) := by
  let inner (a1' a2' b1' b2' r1' w1' m1' : Term) : Form :=
    .imp (IsRawE0 a1') (.imp (IsRawE0 a2') (.imp (LtO a1' a2') (.imp (OmegaSqMul a1' b1') (.imp (OmegaSqMul a2' b2')
      (.imp (RepeatOmegaO oneO r1' w1') (.imp (AppendO b1' w1' m1') (LtO m1' b2')))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6) := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
    (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (omegaSqMul_boundIn _ _)
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) :=
    fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, ltO_subst hv9, omegaSqMul_subst _ _ v hv9, repeatOmegaO_subst (x := v) hv9, appendO_subst (x := v) hv9, oneO, omegaPowO, consO_subst, Term.subst]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (.all 714 (.all 715 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714) (.var 715)))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (hIB _ _ _ _ _ _ _)))))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8, n6⟩, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact this
    · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h3) with h | h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases omegaSqMul_freeVars _ _ z h4 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases omegaSqMul_freeVars _ _ z h5 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h6) with h | h | h <;> simp [oneO, omegaPowO, consO_vars, Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h7) with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h8) with h | h | h <;> simp [Term.vars] at h <;> omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 714 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 715 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [AppendO (.var 711) (.var 714) (.var 715), RepeatOmegaO oneO (.var 713) (.var 714),
      OmegaSqMul (.var 710) (.var 712), OmegaSqMul (.var 0) (.var 711), LtO (.var 0) (.var 710), IsRawE0 (.var 710), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (LtO (.var 715) (.var 712)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    -- First unpack a2 = consO 10 11 (since a1 < a2 -> a2 ≠ 0)!
    refine isRawE0_cases 10 11 (tbv 710) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy))
      (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (botE (negE (ltO_zero_neg (tbv 0)) (ltO_congr (tbv 0) (tbv 710) (tbv 0) tb0 (eqRefl _) assumeHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) ?_
    let Δ1 := Form.and (.eq (.var 710) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
          (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
        (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack b2 = consO 12 13
    haveP hExB2 := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 712)
      (omegaSqMul_congr (to900v 710) (to900v 712) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 712) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
    refine exE2_as 822 823 12 13 hExB2 ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
      (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
      (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
      (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
    have hSubB2 : ((Form.and (.eq (.var 712) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
        .and (.eq (.var 712) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
      simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
        omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
        show (12 : Nat) ≠ 823 by decide, show (712 : Nat) ≠ 822 by decide, show (712 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
    haveP hUB2 : Form.and (.eq (.var 712) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
      rw [← hSubB2]; exact assumeHead
    let Δ2 := ((Form.and (.eq (.var 712) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
    have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubB2]
        exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Now split on a1 = var 0: zero vs consO 14 15!
    refine isRawE0_cases 14 15 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr2 y (Or.inr hy))
      (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr2 14 (Or.inl (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) ?_ ?_
    · -- a1 = 0 -> b1 = 0 -> m1 = w1 < consO 12 13 = b2 (since 1 < 12)!
      haveP hb10 := omegaSqMul_elim_zero (tbv 711)
        (omegaSqMul_congr (to900v 0) (to900v 711) (to900 tb0) (to900v 711) assumeHead (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hm1w := appendO_unique tb0 (tbv 714) (tbv 715) (tbv 714)
        (appendO_congr (tbv 711) (tbv 714) (tbv 715) tb0 (tbv 714) (tbv 715) hb10 (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))) (appendO_zero (tbv 714))
      let Δ3 := Form.eq (.var 0) zeroO :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine repeatOmegaO_cases 16 17 18 (termBelow_oneO 800) (tbv 713) (tbv 714) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr3 y (Or.inr hy))
        (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
        ⟨hFr3 16 (Or.inl (by omega)), hFr3 17 (Or.inl (by omega)), hFr3 18 (Or.inl (by omega))⟩
        ⟨hGNF 16 (Or.inl (by omega)), hGNF 17 (Or.inl (by omega)), hGNF 18 (Or.inl (by omega))⟩
        ⟨by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars], by simp [oneO, omegaPowO, consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · exact ltO_congr tb0 (termBelow_consO (tbv 12) (tbv 13)) (tbv 715) (tbv 712)
          (eqTrans (eqSymm (andER assumeHead)) (eqSymm (weakHead hm1w))) (eqSymm (andEL (weakHead (weakHead hUB2)))) (cmpO_zero_cons (tbv 12) (tbv 13))
      · haveP h1Lt12 := add2O_gt_one (tbv 10) (tbv 12) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead (weakHead hUB2))))
        exact ltO_congr (termBelow_consO (termBelow_oneO 800) (tbv 18)) (termBelow_consO (tbv 12) (tbv 13)) (tbv 715) (tbv 712)
          (eqTrans (eqSymm (andEL (andER assumeHead))) (eqSymm (weakHead hm1w))) (eqSymm (andEL (weakHead (weakHead hUB2))))
          (ltO_cons_intro_head (termBelow_oneO 800) (tbv 18) (tbv 12) (tbv 13) h1Lt12)
    · -- a1 = consO 14 15 -> b1 = consO 16 17 -> m1 = consO 16 18!
      let Δ3 := Form.and (.eq (.var 0) (consO (.var 14) (.var 15))) (.and (IsRawE0 (.var 14)) (IsRawE0 (.var 15))) :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExB1 := omegaSqMul_elim_cons (tbv 14) (tbv 15) (tbv 711)
        (omegaSqMul_congr (to900v 0) (to900v 711) (to900 (termBelow_consO (tbv 14) (tbv 15))) (to900v 711) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      refine exE2_as 822 823 16 17 hExB1 ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr3 822 (Or.inr (by omega))) (hFr3 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr3 16 (Or.inl (by omega))) (hFr3 17 (Or.inl (by omega)))
        (hGNF 16 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      have hSubB1 : ((Form.and (.eq (.var 711) (consO (.var 822) (.var 823))) (.and (Add2O (.var 14) (.var 822)) (OmegaSqMul (.var 15) (.var 823)))).subst 822 (.var 16)).subst 823 (.var 17) =
          .and (.eq (.var 711) (consO (.var 16) (.var 17))) (.and (Add2O (.var 14) (.var 16)) (OmegaSqMul (.var 15) (.var 17))) := by
        simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (14 : Nat) ≠ 822 by decide, show (14 : Nat) ≠ 823 by decide, show (15 : Nat) ≠ 822 by decide, show (15 : Nat) ≠ 823 by decide,
          show (16 : Nat) ≠ 823 by decide, show (711 : Nat) ≠ 822 by decide, show (711 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
      haveP hUB1 : Form.and (.eq (.var 711) (consO (.var 16) (.var 17))) (.and (Add2O (.var 14) (.var 16)) (OmegaSqMul (.var 15) (.var 17))) := by
        rw [← hSubB1]; exact assumeHead
      let Δ4 := ((Form.and (.eq (.var 711) (consO (.var 822) (.var 823))) (.and (Add2O (.var 14) (.var 822)) (OmegaSqMul (.var 15) (.var 823)))).subst 822 (.var 16)).subst 823 (.var 17) :: Δ3
      have hFr4 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
        freshInCtx_cons (by
          rw [hSubB1]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExM1 := appendO_cons_elim (tbv 16) (tbv 17) (tbv 714) (tbv 715)
        (appendO_congr (tbv 711) (tbv 714) (tbv 715) (termBelow_consO (tbv 16) (tbv 17)) (tbv 714) (tbv 715) (andEL hUB1) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      refine exE_as 825 18 hExM1 (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
        (hFr4 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr4 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
      haveP hUM1 : Form.and (.eq (.var 715) (consO (.var 16) (.var 18))) (AppendO (.var 17) (.var 714) (.var 18)) := by
        simpa only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (16 : Nat) ≠ 825 by decide, show (17 : Nat) ≠ 825 by decide, show (714 : Nat) ≠ 825 by decide, show (715 : Nat) ≠ 825 by decide] using assumeHead
      haveP hElim := ltO_cons_elim (tbv 14) (tbv 15) (tbv 10) (tbv 11)
        (ltO_congr (tbv 0) (tbv 710) (termBelow_consO (tbv 14) (tbv 15)) (termBelow_consO (tbv 10) (tbv 11))
          (andEL (weakHead (weakHead assumeHead))) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      refine orE hElim ?_ ?_
      · -- 14 < 10 -> 16 < 12!
        haveP h16Lt12 := add2O_strictMono (tbv 14) (tbv 10) (tbv 16) (tbv 12)
          (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          assumeHead (andEL (andER (weakHead (weakHead hUB1)))) (andEL (andER (weakHead (weakHead (weakHead (weakHead hUB2))))))
        exact ltO_congr (termBelow_consO (tbv 16) (tbv 18)) (termBelow_consO (tbv 12) (tbv 13)) (tbv 715) (tbv 712)
          (eqSymm (andEL (weakHead hUM1))) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead hUB2))))))
          (ltO_cons_intro_head (tbv 16) (tbv 18) (tbv 12) (tbv 13) h16Lt12)
      · -- 14 = 10 ∧ 15 < 11 -> 16 = 12 and 18 < 13 by IH!
        haveP h16Eq12 := add2O_unique (tbv 14) (tbv 16) (tbv 12) (andEL (andER (weakHead (weakHead hUB1))))
          (add2O_congr (tbv 10) (tbv 12) (tbv 14) (tbv 12) (eqSymm (andEL assumeHead)) (eqRefl _) (andEL (andER (weakHead (weakHead (weakHead (weakHead hUB2)))))))
        haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
          (a := .var 15) (tbv7 15) (ltRwR (.var 15) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (consO_tail_lt (.var 14) (.var 15)))
        simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
          show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, show (715 : Nat) ≠ 0 by decide,
          ↓reduceIte, hISub _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
        haveP hI1 := allE 710 (.var 11) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))))
          (fun z hz => by simp [Term.vars] at hz; omega)) hIH
        simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
          show (714 : Nat) ≠ 710 by decide, show (715 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 710 (Or.inl (by decide)),
          Term.subst, show (15 : Nat) ≠ 710 by decide] at hI1
        haveP hI2 := allE 711 (.var 17) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))))
          (fun z hz => by simp [Term.vars] at hz; omega)) hI1
        simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
          show (715 : Nat) ≠ 711 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst, show (15 : Nat) ≠ 711 by decide, show (11 : Nat) ≠ 711 by decide] at hI2
        haveP hI3 := allE 712 (.var 13) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))
          (fun z hz => by simp [Term.vars] at hz; omega)) hI2
        simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, show (715 : Nat) ≠ 712 by decide,
          ↓reduceIte, hISub _ _ _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst, show (15 : Nat) ≠ 712 by decide, show (11 : Nat) ≠ 712 by decide, show (17 : Nat) ≠ 712 by decide] at hI3
        haveP hI4 := allE_self 713 _ hI3
        haveP hI5 := allE_self 714 _ hI4
        haveP hI6 := allE 715 (.var 18) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _) (tbv 18)) hI5
        simp only [hISub _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (15 : Nat) ≠ 715 by decide, show (11 : Nat) ≠ 715 by decide, show (17 : Nat) ≠ 715 by decide,
          show (13 : Nat) ≠ 715 by decide, show (713 : Nat) ≠ 715 by decide, show (714 : Nat) ≠ 715 by decide] at hI6
        haveP h18Lt13 := impE (impE (impE (impE (impE (impE (impE hI6
          (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (andER assumeHead))
          (andER (andER (weakHead (weakHead hUB1)))))
          (andER (andER (weakHead (weakHead (weakHead (weakHead hUB2)))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (andER (weakHead hUM1))
        haveP hR16 := add2O_isRawE0 (tbv 14) (tbv 16) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead (weakHead hUB1))))
        exact ltO_congr (termBelow_consO (tbv 16) (tbv 18)) (termBelow_consO (tbv 16) (tbv 13)) (tbv 715) (tbv 712)
          (eqSymm (andEL (weakHead hUM1))) (eqTrans (consO_congr h16Eq12 (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead hUB2)))))))
          (ltO_cons_intro_tail (tbv 16) (tbv 18) (tbv 13) hR16 h18Lt13)
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) ?_))))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: 714 :: 715 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714) (.var 715)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h | h | h; omega; omega; omega; omega; omega; omega; have := hIB _ _ _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
      show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, show (715 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    have h1 := allE 710 (.var 701) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h0
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
      show (714 : Nat) ≠ 710 by decide, show (715 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 710 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 710 by decide] at h1
    have h2 := allE 711 (.var 702) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
      show (715 : Nat) ≠ 711 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 711 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 711 by decide, show (701 : Nat) ≠ 711 by decide] at h2
    have h3 := allE 712 (.var 703) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, show (715 : Nat) ≠ 712 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ 712 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 712 by decide, show (701 : Nat) ≠ 712 by decide, show (702 : Nat) ≠ 712 by decide] at h3
    have h4 := allE 713 (.var 704) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h3
    simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, show (715 : Nat) ≠ 713 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 713 by decide, show (701 : Nat) ≠ 713 by decide,
      show (702 : Nat) ≠ 713 by decide, show (703 : Nat) ≠ 713 by decide] at h4
    have h5 := allE 714 (.var 705) _ (safe_of_boundIn_below (lo := 715) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))
      (fun z hz => by simp [Term.vars] at hz; omega)) h4
    simp only [Form.subst, show (715 : Nat) ≠ 714 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst,
      show (700 : Nat) ≠ 714 by decide, show (701 : Nat) ≠ 714 by decide, show (702 : Nat) ≠ 714 by decide,
      show (703 : Nat) ≠ 714 by decide, show (704 : Nat) ≠ 714 by decide] at h5
    have h6 := allE 715 (.var 706) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _) (tbv 706)) h5
    simp only [hISub _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 715 by decide, show (701 : Nat) ≠ 715 by decide, show (702 : Nat) ≠ 715 by decide,
      show (703 : Nat) ≠ 715 by decide, show (704 : Nat) ≠ 715 by decide, show (705 : Nat) ≠ 715 by decide] at h6
    exact h6
  have hI := inst_closed_fn7 (Γ := Γ) inner hIB hISub ha1 ha2 hb1 hb2 hr1 hw1 hm1 hCl
  exact impE (impE (impE (impE (impE (impE (impE hI hR1) hR2) hLt) hO1) hO2) hRep) hAp

theorem omegaSqMul_append_omegaMul_lt {Γ : List Form} {a1 a2 b1 b2 r1 r2 w1 w2 m1 m2 : Term}
    (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2) (hw1 : TermBelow 800 w1) (hw2 : TermBelow 800 w2)
    (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hR1 : Prov Γ (IsRawE0 a1)) (hR2 : Prov Γ (IsRawE0 a2)) (hLt : Prov Γ (LtO a1 a2))
    (hO1 : Prov Γ (OmegaSqMul a1 b1)) (hO2 : Prov Γ (OmegaSqMul a2 b2))
    (hRep1 : Prov Γ (RepeatOmegaO oneO r1 w1)) (hRep2 : Prov Γ (RepeatOmegaO oneO r2 w2))
    (hAp1 : Prov Γ (AppendO b1 w1 m1)) (hAp2 : Prov Γ (AppendO b2 w2 m2)) :
    Prov Γ (LtO m1 m2) := by
  have hLtB2 := omegaSqMul_append_lt_omegaSqMul ha1 ha2 hb1 hb2 hr1 hw1 hm1 hR1 hR2 hLt hO1 hO2 hRep1 hAp1
  have hRb2 := omegaSqMul_isRawE0 ha2 hb2 hR2 hO2
  have hRw2 := isCNF_to_raw hw2 (repeatOmegaO_isCNF (termBelow_oneO 800) hr2 hw2 isCNF_one hRep2)
  have h0LeW2 : Prov Γ (LeO zeroO w2) :=
    orE (em (.eq w2 zeroO)) (orIR (eqSymm assumeHead)) (orIL (ltO_zero_of_ne_zero hw2 (weakHead hRw2) assumeHead))
  have hB2LeM2 := appendO_le_right hb2 tb0 hw2 hb2 hm2 hRb2 (appendO_zero_right_intro hb2 hRb2) hAp2 h0LeW2
  exact ltO_leO_trans hm1 hb2 hm2 hLtB2 hB2LeM2

/-! ### Norm Bounds for `OmegaSqMul` and `OmegaSqMul + ω * r` -/

theorem add4_le_mul5_of_ge2 {Γ : List Form} {x : Term} (hGe2 : Prov Γ (.le (.num 2) x)) :
    Prov Γ (.le (.add x (.num 4)) (.mul (.num 5) x)) := by
  have h4 : Prov Γ (.eq (.add (.num 2) (.num 2)) (.num 4)) :=
    eqTrans (addSucc _ _) (congrSucc (eqTrans (addSucc _ _) (congrSucc (addZero _))))
  have hLe1 : Prov Γ (.le (.add x (.num 4)) (.add x (.add x x))) :=
    WormMarkerPA.addLeAdd (leRefl x) (leRwL (.add x x) h4 (WormMarkerPA.addLeAdd hGe2 hGe2))
  have hEq5 : Prov Γ (.eq (.mul (.num 5) x) (.add (.add x (.add x x)) (.add x x))) := by
    have h1 : Prov Γ (.eq (.mul x (.num 5)) (.add (.add (.add (.add (.add .zero x) x) x) x) x)) :=
      eqTrans (mulSucc _ _) (congrAddL _ (eqTrans (mulSucc _ _) (congrAddL _ (eqTrans (mulSucc _ _)
        (congrAddL _ (eqTrans (mulSucc _ _) (congrAddL _ (eqTrans (mulSucc _ _) (congrAddL _ (mulZero _))))))))))
    have h2 : Prov Γ (.eq (.add (.add (.add (.add (.add .zero x) x) x) x) x) (.add (.add x (.add x x)) (.add x x))) :=
      eqTrans (congrAddL _ (congrAddL _ (congrAddL _ (congrAddL _ (zeroAdd x)))))
        (eqTrans (addAssoc _ _ _) (congrAddL _ (addAssoc _ _ _)))
    exact eqTrans (mulComm (.num 5) x) (eqTrans h1 h2)
  exact leRwR _ (eqSymm hEq5) (leTransCtx hLe1 (leftLeAdd (.add x (.add x x)) (.add x x)))

theorem mul5_add1_ge {Γ : List Form} {x : Term} :
    Prov Γ (.le (.add x (.num 5)) (.mul (.num 5) (.succ x))) := by
  have hLe5x : Prov Γ (.le x (.mul (.num 5) x)) := le_mul_succ (.num 4) x
  have hEq : Prov Γ (.eq (.mul (.num 5) (.succ x)) (.add (.mul (.num 5) x) (.num 5))) := mulSucc (.num 5) x
  exact leRwR _ (eqSymm hEq) (WormMarkerPA.addLeAdd hLe5x (leRefl (.num 5)))

theorem omegaSqMul_norm_le {Γ : List Form} {a b wa wb na nb : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hwa : TermBelow 800 wa) (hwb : TermBelow 800 wb)
    (hna : TermBelow 800 na) (hnb : TermBelow 800 nb)
    (hRa : Prov Γ (IsRawE0 a)) (hO : Prov Γ (OmegaSqMul a b))
    (hWa : Prov Γ (RawCanonWorm a wa)) (hWb : Prov Γ (RawCanonWorm b wb))
    (hSa : Prov Γ (SumSizeJ wa .zero na)) (hSb : Prov Γ (SumSizeJ wb .zero nb)) :
    Prov Γ (.le nb (.mul (.num 5) na)) := by
  let inner (a' b' wa' wb' na' nb' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (OmegaSqMul a' b') (.imp (RawCanonWorm a' wa') (.imp (RawCanonWorm b' wb')
      (.imp (SumSizeJ wa' .zero na') (.imp (SumSizeJ wb' .zero nb') (.le nb' (.mul (.num 5) na')))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_le _ _ _ _))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) :=
    fun _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.le, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, rawCanonWorm_subst _ _ v hv9,
        sumSizeJ_subst _ _ _ v hv9, Term.subst, term_subst_num]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (.all 714 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _ _ _ _))))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact this
    · rcases omegaSqMul_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases rawCanonWorm_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases rawCanonWorm_freeVars _ _ z h4 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ z h5 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ z h6 with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars, Term.num] at h7; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 714 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI (impI (impI ?_)))))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [SumSizeJ (.var 712) .zero (.var 714), SumSizeJ (.var 711) .zero (.var 713),
      RawCanonWorm (.var 710) (.var 712), RawCanonWorm (.var 0) (.var 711), OmegaSqMul (.var 0) (.var 710), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → z ∉ (Form.le (.var 714) (.mul (.num 5) (.var 713))).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars, Term.num] at hm; omega
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.le, Form.freeVars, Term.vars, Term.num] at hz; omega)
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
    · -- a = 0 -> b = 0 -> nb = 0 ≤ 5 * na!
      haveP hb0 := omegaSqMul_elim_zero (tbv 710) (omegaSqMul_congr (to900v 0) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hwb0 := rawCanonWorm_unique tb0 (tbv 712) tb0 isRawE0_zero
        (rawCanonWorm_congr (to900v 710) (to900v 712) (to900 tb0) (to900v 712) hb0 (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))) rawCanonWorm_zero
      haveP hnb0 := sumSizeJ_unique tb0 tb0 (tbv 714) tb0 isWord_nil
        (sumSizeJ_congr (to900v 712) (to900 tb0) (to900v 714) (to900 tb0) (to900 tb0) (to900v 714) hwb0 (eqRefl _) (eqRefl _) (weakHead assumeHead)) (sumSizeJ_nil tb0)
      exact leRwL _ (eqSymm hnb0) (zeroLe _)
    · -- a = consO 10 11 -> b = consO 12 13
      let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hExB := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
        (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      refine exE2_as 822 823 12 13 hExB ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
        (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
        (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
        (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      have hSubB : ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
          .and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
          omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
          show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
      haveP hUB : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
        rw [← hSubB]; exact assumeHead
      let Δ2 := ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by
          rw [hSubB]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      -- Materialize rawCanonWorm & SumSizeJ(j=1) for e=10 (14,15), e'=12 (16,17), and SumSizeJ(j=0) for t=11 (18,19), b'=13 (20,21)!
      haveP hR10 := andEL (andER (weakHead assumeHead))
      haveP hR11 := andER (andER (weakHead assumeHead))
      haveP hR12 := add2O_isRawE0 (tbv 10) (tbv 12) hR10 (andEL (andER hUB))
      haveP hR13 := omegaSqMul_isRawE0 (tbv 11) (tbv 13) hR11 (andER (andER hUB))
      haveP hNe12 := add2O_ne_zero (tbv 10) (tbv 12) hR10 (andEL (andER hUB))
      refine exE_as 820 14 (rawCanonWorm_total (tbv 10) hR10) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hW14 : RawCanonWorm (.var 10) (.var 14) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide] using assumeHead
      let Δ3 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 14) :: Δ2
      have hFr3 : ∀ z, (15 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 15 (sumSizeJ_total (tbv 14) (termBelow_succ tb0) (rawCanonWorm_isWord (tbv 10) (tbv 14) (weakHead hR10) hW14)) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr3 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr3 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS15 : SumSizeJ (.var 14) (.succ .zero) (.var 15) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide] using assumeHead
      let Δ4 := (SumSizeJ (.var 14) (.succ .zero) (.var 820)).subst 820 (.var 15) :: Δ3
      have hFr4 : ∀ z, (16 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 16 (rawCanonWorm_total (tbv 12) (weakHead (weakHead hR12))) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr4 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hW16 : RawCanonWorm (.var 12) (.var 16) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
      let Δ5 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 16) :: Δ4
      have hFr5 : ∀ z, (17 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 17 (sumSizeJ_total (tbv 16) (termBelow_succ tb0) (rawCanonWorm_isWord (tbv 12) (tbv 16) (weakHead (weakHead (weakHead hR12))) hW16)) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS17 : SumSizeJ (.var 16) (.succ .zero) (.var 17) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide] using assumeHead
      let Δ6 := (SumSizeJ (.var 16) (.succ .zero) (.var 820)).subst 820 (.var 17) :: Δ5
      have hFr6 : ∀ z, (18 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 18 (rawCanonWorm_total (tbv 11) (weakHead (weakHead (weakHead (weakHead hR11))))) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr6 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hW18 : RawCanonWorm (.var 11) (.var 18) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide] using assumeHead
      let Δ7 := (RawCanonWorm (.var 11) (.var 820)).subst 820 (.var 18) :: Δ6
      have hFr7 : ∀ z, (19 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ7 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr6 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 19 (sumSizeJ_total (tbv 18) tb0 (rawCanonWorm_isWord (tbv 11) (tbv 18) (weakHead (weakHead (weakHead (weakHead (weakHead hR11))))) hW18)) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr7 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr7 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS19 : SumSizeJ (.var 18) .zero (.var 19) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide] using assumeHead
      let Δ8 := (SumSizeJ (.var 18) .zero (.var 820)).subst 820 (.var 19) :: Δ7
      have hFr8 : ∀ z, (20 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ8 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (hFr7 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 20 (rawCanonWorm_total (tbv 13) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hR13))))))) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr8 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr8 20 (Or.inl (by omega))) (hGNF 20 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hW20 : RawCanonWorm (.var 13) (.var 20) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide] using assumeHead
      let Δ9 := (RawCanonWorm (.var 13) (.var 820)).subst 820 (.var 20) :: Δ8
      have hFr9 : ∀ z, (21 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ9 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr8 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 21 (sumSizeJ_total (tbv 20) tb0 (rawCanonWorm_isWord (tbv 13) (tbv 20) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hR13))))))) hW20)) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr9 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr9 21 (Or.inl (by omega))) (hGNF 21 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS21 : SumSizeJ (.var 20) .zero (.var 21) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (20 : Nat) ≠ 820 by decide] using assumeHead
      -- Lift the needed facts to current context (depth +8 from Δ2)
      let Δcur := (SumSizeJ (.var 20) .zero (.var 820)).subst 820 (.var 21) :: Δ9
      let hLift : ∀ {f : Form}, Prov Δ2 f → Prov Δcur f := fun p =>
        weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead p)))))))
      haveP hEqA : Form.eq (.var 0) (consO (.var 10) (.var 11)) := hLift (andEL (weakHead assumeHead))
      haveP hR10' := hLift hR10; haveP hR11' := hLift hR11; haveP hR12' := hLift hR12; haveP hR13' := hLift hR13; haveP hNe12' := hLift hNe12
      haveP hUB' := hLift hUB
      haveP hW14' := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hW14))))))
      haveP hS15' := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hS15)))))
      haveP hW16' := weakHead (weakHead (weakHead (weakHead (weakHead hW16))))
      haveP hS17' := weakHead (weakHead (weakHead (weakHead hS17)))
      haveP hW18' := weakHead (weakHead (weakHead hW18))
      haveP hS19' := weakHead (weakHead hS19)
      haveP hW20' := weakHead hW20
      haveP hWaCons := rawCanonWorm_congr (to900v 0) (to900v 711) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 711) hEqA (eqRefl _)
        (hLift (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hWbCons := rawCanonWorm_congr (to900v 710) (to900v 712) (to900 (termBelow_consO (tbv 12) (tbv 13))) (to900v 712) (andEL hUB') (eqRefl _)
        (hLift (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hSa' : SumSizeJ (.var 711) .zero (.var 713) := hLift (weakHead (weakHead (weakHead assumeHead)))
      haveP hSb' : SumSizeJ (.var 712) .zero (.var 714) := hLift (weakHead (weakHead assumeHead))
      -- Get IH: nb' (var 21) ≤ 5 * nt (var 19)!
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0) (hLift (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (a := .var 11) (tbv7 11) (ltRwR (.var 11) (eqSymm hEqA) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
        show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _))))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
        show (714 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE 711 (.var 18) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI1
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
        ↓reduceIte, hISub _ _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 711 by decide, show (13 : Nat) ≠ 711 by decide] at hI2
      haveP hI3 := allE 712 (.var 20) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI2
      simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, ↓reduceIte,
        hISub _ _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 712 by decide, show (13 : Nat) ≠ 712 by decide, show (18 : Nat) ≠ 712 by decide] at hI3
      haveP hI4 := allE 713 (.var 19) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI3
      simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, ↓reduceIte, hISub _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst,
        show (11 : Nat) ≠ 713 by decide, show (13 : Nat) ≠ 713 by decide, show (18 : Nat) ≠ 713 by decide, show (20 : Nat) ≠ 713 by decide] at hI4
      haveP hI5 := allE 714 (.var 21) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _) (tbv 21)) hI4
      simp only [hISub _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 714 by decide, show (13 : Nat) ≠ 714 by decide, show (18 : Nat) ≠ 714 by decide,
        show (20 : Nat) ≠ 714 by decide, show (19 : Nat) ≠ 714 by decide] at hI5
      haveP hLeTail := impE (impE (impE (impE (impE (impE hI5 hR11') (andER (andER hUB'))) hW18') hW20') hS19') hS21
      -- Also get ne' (var 17) ≤ ne (var 15) + 4!
      haveP hLeExp := add2O_norm1_le (tbv 10) (tbv 12) (tbv 14) (tbv 16) (tbv 15) (tbv 17) hR10' (andEL (andER hUB')) hW14' hW16' hS15' hS17'
      -- Now 2x2 split on e = 0 vs e ≠ 0, and t = 0 vs t ≠ 0!
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · -- e = 0 -> e' = twoO -> ne = 0 -> ne' ≤ 4!
        haveP hNa10 : Form.eq (.var 15) .zero := by
          haveP hW0 := rawCanonWorm_unique tb0 (tbv 14) tb0 isRawE0_zero
            (rawCanonWorm_congr (to900v 10) (to900v 14) (to900 tb0) (to900v 14) assumeHead (eqRefl _) (weakHead hW14')) rawCanonWorm_zero
          exact sumSizeJ_unique tb0 (termBelow_succ tb0) (tbv 15) tb0 isWord_nil
            (sumSizeJ_congr (to900v 14) (to900 (termBelow_succ tb0)) (to900v 15) (to900 tb0) (to900 (termBelow_succ tb0)) (to900v 15) hW0 (eqRefl _) (eqRefl _) (weakHead hS15'))
            (sumSizeJ_nil (termBelow_succ tb0))
        haveP h17Le4 : Form.le (.var 17) (.num 4) :=
          leRwR (.var 17) (eqTrans (congrAddL (.num 4) hNa10) (zeroAdd (.num 4))) (weakHead hLeExp)
        haveP hNaEq := normJ_cons0 (tbv 11) (tbv 711) (tbv 18) tb0 (tbv 713) (tbv 19) (weakHead hR11')
          (rawCanonWorm_congr (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 711) (to900 (termBelow_consO tb0 (tbv 11))) (to900v 711)
            (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hWaCons))
          (weakHead hW18') (weakHead hS19') (weakHead hSa')
        refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · -- e = 0, t = 0 -> b' = 0 -> nb = 17 ≤ 4 ≤ 5 = 5 * 1 = 5 * na!
          haveP hb'0 := omegaSqMul_elim_zero (tbv 13) (omegaSqMul_congr (to900v 11) (to900v 13) (to900 tb0) (to900v 13) assumeHead (eqRefl _) (andER (andER (weakHead (weakHead hUB')))))
          haveP hNbEq := normJ_omegaPow_pos (tbv 12) (tbv 16) (tbv 712) tb0 (tbv 17) (tbv 714) (weakHead (weakHead hR12')) (weakHead (weakHead hNe12'))
            (weakHead (weakHead hW16'))
            (rawCanonWorm_congr (to900 (termBelow_consO (tbv 12) (tbv 13))) (to900v 712) (to900 (termBelow_consO (tbv 12) tb0)) (to900v 712)
              (consO_congr (eqRefl _) hb'0) (eqRefl _) (weakHead (weakHead hWbCons)))
            (weakHead (weakHead hS17')) (weakHead (weakHead hSb'))
          haveP h19Zero : Form.eq (.var 19) .zero := by
            haveP hW0 := rawCanonWorm_unique tb0 (tbv 18) tb0 isRawE0_zero
              (rawCanonWorm_congr (to900v 11) (to900v 18) (to900 tb0) (to900v 18) assumeHead (eqRefl _) (weakHead (weakHead hW18'))) rawCanonWorm_zero
            exact sumSizeJ_unique tb0 tb0 (tbv 19) tb0 isWord_nil
              (sumSizeJ_congr (to900v 18) (to900 tb0) (to900v 19) (to900 tb0) (to900 tb0) (to900v 19) hW0 (eqRefl _) (eqRefl _) (weakHead (weakHead hS19'))) (sumSizeJ_nil tb0)
          haveP h713One : Form.eq (.var 713) (.succ .zero) :=
            eqTrans (weakHead hNaEq) (eqTrans (congrAddR _ h19Zero) (addZero _))
          haveP h4Le5 : Form.le (.num 4) (.mul (.num 5) (.succ .zero)) :=
            leRwR (.num 4) (eqSymm (eqTrans (mulSucc (.num 5) .zero) (eqTrans (congrAddL _ (mulZero _)) (zeroAdd _)))) (leOfLt (leRefl (.num 4)))
          exact leRwL _ (eqSymm hNbEq) (leRwR _ (congrMulR (.num 5) (eqSymm h713One)) (leTransCtx (weakHead h17Le4) h4Le5))
        · -- e = 0, t ≠ 0 -> b' ≠ 0 -> nb = 17 + 1 + 21 ≤ 5 + 5 * 19 = 5 * (1 + 19) = 5 * na!
          haveP hNe13 := omegaSqMul_ne_zero (tbv 11) (tbv 13) (weakHead (weakHead hR11')) assumeHead (andER (andER (weakHead (weakHead hUB'))))
          haveP hNbEq := normJ_cons_pos_pos (tbv 12) (tbv 13) (tbv 16) (tbv 20) (tbv 712) tb0 (tbv 17) (tbv 21) (tbv 714)
            (weakHead (weakHead hR12')) (weakHead (weakHead hR13')) (weakHead (weakHead hNe12')) hNe13
            (weakHead (weakHead hW16')) (weakHead (weakHead hW20')) (weakHead (weakHead hWbCons))
            (weakHead (weakHead hS17')) (weakHead (weakHead hS21)) (weakHead (weakHead hSb'))
          haveP h17p1Le5 : Form.le (.add (.var 17) (.succ .zero)) (.num 5) :=
            leRwR _ (addSucc (.num 4) .zero |> fun h => eqTrans h (congrSucc (addZero _))) (WormMarkerPA.addLeAdd (weakHead h17Le4) (leRefl (.succ .zero)))
          haveP hSum : Form.le (.add (.add (.var 17) (.succ .zero)) (.var 21)) (.add (.num 5) (.mul (.num 5) (.var 19))) :=
            WormMarkerPA.addLeAdd h17p1Le5 (weakHead (weakHead hLeTail))
          haveP hRhsEq : Form.eq (.add (.num 5) (.mul (.num 5) (.var 19))) (.mul (.num 5) (.var 713)) :=
            eqTrans (addComm _ _) (eqTrans (eqSymm (mulSucc (.num 5) (.var 19)))
              (congrMulR (.num 5) (eqTrans (eqSymm (eqTrans (succAdd .zero (.var 19)) (congrSucc (zeroAdd (.var 19))))) (eqSymm (weakHead hNaEq)))))
          exact leRwL _ (eqSymm (eqTrans hNbEq (eqSymm (addAssoc (.var 17) (.succ .zero) (.var 21))))) (leRwR _ hRhsEq hSum)
      · -- e ≠ 0!
        refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · -- e ≠ 0, t = 0 -> b' = 0 -> na = 15 (≥ 2), nb = 17 ≤ 15 + 4 ≤ 5 * 15!
          haveP hb'0 := omegaSqMul_elim_zero (tbv 13) (omegaSqMul_congr (to900v 11) (to900v 13) (to900 tb0) (to900v 13) assumeHead (eqRefl _) (andER (andER (weakHead (weakHead hUB')))))
          haveP hNaEq := normJ_omegaPow_pos (tbv 10) (tbv 14) (tbv 711) tb0 (tbv 15) (tbv 713) (weakHead (weakHead hR10')) (weakHead assumeHead)
            (weakHead (weakHead hW14'))
            (rawCanonWorm_congr (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 711) (to900 (termBelow_consO (tbv 10) tb0)) (to900v 711)
              (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hWaCons)))
            (weakHead (weakHead hS15')) (weakHead (weakHead hSa'))
          haveP hNbEq := normJ_omegaPow_pos (tbv 12) (tbv 16) (tbv 712) tb0 (tbv 17) (tbv 714) (weakHead (weakHead hR12')) (weakHead (weakHead hNe12'))
            (weakHead (weakHead hW16'))
            (rawCanonWorm_congr (to900 (termBelow_consO (tbv 12) (tbv 13))) (to900v 712) (to900 (termBelow_consO (tbv 12) tb0)) (to900v 712)
              (consO_congr (eqRefl _) hb'0) (eqRefl _) (weakHead (weakHead hWbCons)))
            (weakHead (weakHead hS17')) (weakHead (weakHead hSb'))
          haveP hGe2 : Form.le (.num 2) (.var 15) :=
            sumSizeJ_ge_succ_of_ne_nil (tbv 14) (termBelow_succ tb0) (tbv 15)
              (rawCanonWorm_isWord (tbv 10) (tbv 14) (weakHead (weakHead hR10')) (weakHead (weakHead hW14')))
              (rawCanonWorm_ne_zero (tbv 10) (tbv 14) (weakHead (weakHead hR10')) (weakHead assumeHead) (weakHead (weakHead hW14')))
              (weakHead (weakHead hS15'))
          exact leRwL _ (eqSymm hNbEq) (leRwR _ (congrMulR (.num 5) (eqSymm hNaEq))
            (leTransCtx (weakHead (weakHead hLeExp)) (add4_le_mul5_of_ge2 hGe2)))
        · -- e ≠ 0, t ≠ 0 -> b' ≠ 0 -> na = (15 + 1) + 19, nb = (17 + 1) + 21 ≤ 5 * (15 + 1) + 5 * 19 = 5 * na!
          haveP hNe13 := omegaSqMul_ne_zero (tbv 11) (tbv 13) (weakHead (weakHead hR11')) assumeHead (andER (andER (weakHead (weakHead hUB'))))
          haveP hNaEq := normJ_cons_pos_pos (tbv 10) (tbv 11) (tbv 14) (tbv 18) (tbv 711) tb0 (tbv 15) (tbv 19) (tbv 713)
            (weakHead (weakHead hR10')) (weakHead (weakHead hR11')) (weakHead assumeHead) assumeHead
            (weakHead (weakHead hW14')) (weakHead (weakHead hW18')) (weakHead (weakHead hWaCons))
            (weakHead (weakHead hS15')) (weakHead (weakHead hS19')) (weakHead (weakHead hSa'))
          haveP hNbEq := normJ_cons_pos_pos (tbv 12) (tbv 13) (tbv 16) (tbv 20) (tbv 712) tb0 (tbv 17) (tbv 21) (tbv 714)
            (weakHead (weakHead hR12')) (weakHead (weakHead hR13')) (weakHead (weakHead hNe12')) hNe13
            (weakHead (weakHead hW16')) (weakHead (weakHead hW20')) (weakHead (weakHead hWbCons))
            (weakHead (weakHead hS17')) (weakHead (weakHead hS21)) (weakHead (weakHead hSb'))
          haveP h17p1 : Form.le (.add (.var 17) (.succ .zero)) (.mul (.num 5) (.add (.var 15) (.succ .zero))) :=
            leTransCtx (leRwR _ (eqTrans (addAssoc _ _ _) (congrAddR _ (eqTrans (addSucc (.num 4) .zero) (congrSucc (addZero _)))))
              (WormMarkerPA.addLeAdd (weakHead (weakHead hLeExp)) (leRefl (.succ .zero))))
              (leRwR _ (congrMulR (.num 5) (eqSymm (eqTrans (addSucc (.var 15) .zero) (congrSucc (addZero _))))) mul5_add1_ge)
          haveP hSum := WormMarkerPA.addLeAdd h17p1 (weakHead (weakHead hLeTail))
          haveP hRhsEq : Form.eq (.add (.mul (.num 5) (.add (.var 15) (.succ .zero))) (.mul (.num 5) (.var 19))) (.mul (.num 5) (.var 713)) :=
            eqTrans (eqSymm (mulAddL (.num 5) (.add (.var 15) (.succ .zero)) (.var 19)))
              (congrMulR (.num 5) (eqTrans (addAssoc (.var 15) (.succ .zero) (.var 19)) (eqSymm hNaEq)))
          exact leRwL _ (eqSymm (eqTrans hNbEq (eqSymm (addAssoc (.var 17) (.succ .zero) (.var 21))))) (leRwR _ hRhsEq hSum)
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) ?_)))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: 714 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h | h; omega; omega; omega; omega; omega; have := hIB _ _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
      show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, ↓reduceIte, hISub _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    exact allE_self 714 _ (allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0))))
  have hI := inst_closed_fn6 (Γ := Γ) inner hIB hISub ha hb hwa hwb hna hnb hCl
  exact impE (impE (impE (impE (impE (impE hI hRa) hO) hWa) hWb) hSa) hSb

theorem normJ0_repeatOmegaO_oneO {Γ : List Form} {k w ww nw : Term}
    (hk : TermBelow 800 k) (hw : TermBelow 800 w) (hww : TermBelow 800 ww) (hnw : TermBelow 800 nw)
    (hRep : Prov Γ (RepeatOmegaO oneO (.succ k) w))
    (hW : Prov Γ (RawCanonWorm w ww)) (hS : Prov Γ (SumSizeJ ww .zero nw)) :
    Prov Γ (.eq (.add nw (.succ .zero)) (.mul (.num 3) (.succ k))) := by
  have hRw1 : Prov Γ (RawCanonWorm oneO (consT .zero .zero)) := rawCanonWorm_cons0 tb0 tb0 rawCanonWorm_zero
  have hS1 : Prov Γ (SumSizeJ (consT .zero .zero) (.succ .zero) (.num 2)) := sumSizeJ_singleton_zero (termBelow_succ tb0)
  have hMain := normJ_repeatOmegaO_pos hk (termBelow_oneO 800) (termBelow_consT tb0 tb0) hw hww tb0 (termBelow_num 800 2) hnw
    isCNF_one (consO_ne_zero zeroO zeroO) hRep hRw1 hS1 hW hS
  have h2p1 : Prov Γ (.eq (.add (.num 2) (.succ .zero)) (.num 3)) := eqTrans (addSucc (.num 2) .zero) (congrSucc (addZero _))
  exact eqTrans hMain (eqTrans (congrMulR (.succ k) h2p1) (mulComm (.succ k) (.num 3)))

theorem omegaSqMul_append_omegaMul_norm_succ {Γ : List Form} {a b k w m wb wm nb nm : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hk : TermBelow 800 k) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hwb : TermBelow 800 wb) (hwm : TermBelow 800 wm) (hnb : TermBelow 800 nb) (hnm : TermBelow 800 nm)
    (hRa : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO)))
    (hO : Prov Γ (OmegaSqMul a b)) (hRep : Prov Γ (RepeatOmegaO oneO (.succ k) w)) (hAp : Prov Γ (AppendO b w m))
    (hWb : Prov Γ (RawCanonWorm b wb)) (hWm : Prov Γ (RawCanonWorm m wm))
    (hSb : Prov Γ (SumSizeJ wb .zero nb)) (hSm : Prov Γ (SumSizeJ wm .zero nm)) :
    Prov Γ (.eq nm (.add nb (.mul (.num 3) (.succ k)))) := by
  -- Use inner of 8 args? Even better: quantify (a, b, w, m, wb, wm, nb, nm) and keep k via rawCanonWorm/SumSizeJ of w!
  -- Wait: `nw + 1 = 3 * succ k` holds once outside! Prove `nm = nb + (nw + 1)` for ANY `w ≠ 0` (8 args)!
  -- Even cleaner: prove `omegaSqMul_append_pos_norm` for ANY `w ≠ 0` with `RawCanonWorm w ww`, `SumSizeJ ww 0 nw`: `nm = nb + (nw + 1)`!
  -- Let's check arg count: (a, b, w, m, wb, wm, nb, nm) = 8 args, wait: we also have `nw` = 9 args, or quantify `w, ww, nw` outside the induction as 3 more vars!
  -- Actually `strongInd1` on `a` inside `allI` for `710..717` + `inst_closed_fn8`? Let's check how many args:
  -- We only need `w, nw` fixed! Wait: `w` and `nw` NEVER CHANGE during the recursion on `a`!!
  -- Even `b, m, wb, wm, nb, nm` change; `w, ww, nw` stay CONSTANT!
  -- Wait: inside `strongInd1` we only need `F` to depend on `0` (for `a`), so `b, m, wb, wm, nb, nm` are 6 `∀`s and `w, ww, nw` can ALSO be `∀`s OR `w, ww, nw` can be free? No, `strongInd1` requires `F` to have ONLY var `0` free, so `w, ww, nw` must be bound too!
  --Wait: we can pack `(w, nw)`? No, just pack `pairT w (pairT ww nw)` or keep `k` out by proving `nm = nb + 3 * succ k` directly (9 vars, wait: `k` + `w` + `b,m,wb,wm,nb,nm` = 8 vars + `a` = 9, or `a, b, k, w, m, wb, wm, nb, nm` = 9)!
  -- WAIT A SECOND!! We don't even need `wb, wm` as arguments to `inner`!!
  -- Look: inside `inner (a', b', k', w', m', nb', nm')` (ONLY **7** args = `inst_closed_fn7`!!),
  -- write `∃ 828, RawCanonWorm b' (.var 828) ∧ SumSizeJ (.var 828) .zero nb'`!!
  -- OH!! GENIUS!! THAT DROPS THE ARITY FROM 9 TO **7** (`inst_closed_fn7` ALREADY EXISTS in `WormMarkerPA.lean`!!)!
  let Norm0 (x n : Term) : Form := .ex 828 (.and (RawCanonWorm x (.var 828)) (SumSizeJ (.var 828) .zero n))
  have hN0B : ∀ x n, AllBoundIn 800 906 (Norm0 x n) := fun _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _))
  have hN0Sub : ∀ x n v, (v < 800 ∨ 906 ≤ v) → ∀ s, (Norm0 x n).subst v s = Norm0 (x.subst v s) (n.subst v s) :=
    fun _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne : (828 : Nat) ≠ v := by omega
      simp only [Norm0, Form.ex, Form.and, Form.subst, hne, ↓reduceIte, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  have hN0FV : ∀ x n z, z ∈ (Norm0 x n).freeVars → z ∈ x.vars ∨ z ∈ n.vars := fun x n z hz => by
    simp only [Norm0, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz.1 with h1 | h2
    · rcases rawCanonWorm_freeVars _ _ z h1 with h | h; exact Or.inl h; simp [Term.vars] at h; exact absurd h hz.2
    · rcases sumSizeJ_freeVars _ _ _ z h2 with h | h | h
      · simp [Term.vars] at h; exact absurd h hz.2
      · simp [Term.vars] at h
      · exact Or.inr h
  have hN0NF : ∀ {x n : Term} {z : Nat}, z ∉ x.vars → z ∉ n.vars → z ∉ (Norm0 x n).freeVars := fun h1 h2 hm => (hN0FV _ _ _ hm).elim h1 h2
  have hN0Intro : ∀ {Δ : List Form} {x wx n : Term}, TermBelow 800 x → TermBelow 800 wx → TermBelow 800 n →
      Prov Δ (RawCanonWorm x wx) → Prov Δ (SumSizeJ wx .zero n) → Prov Δ (Norm0 x n) := fun {Δ x wx n} hx hwx hn hW hS => by
    refine exI_below 828 wx _ (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) hwx ?_
    simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
      Term.subst, ↓reduceIte, term_subst_of_not_free x 828 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 828 _ (termBelow_not_mem hn (by omega))]
    exact andI hW hS
  let inner (a' b' k' w' m' nb' nm' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (.imp (OmegaSqMul a' b') (.imp (RepeatOmegaO oneO (.succ k') w')
      (.imp (AppendO b' w' m') (.imp (Norm0 b' nb') (.imp (Norm0 m' nm') (.eq nm' (.add nb' (.mul (.num 3) (.succ k'))))))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6) := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_eq _ _ _ _)))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) :=
    fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, repeatOmegaO_subst (x := v) hv9,
        appendO_subst (x := v) hv9, hN0Sub _ _ v hv, oneO, omegaPowO, consO_subst, Term.subst, term_subst_num]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (.all 714 (.all 715 (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714) (.var 715)))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (hIB _ _ _ _ _ _ _)))))))
  have hF0 : ∀ z ∈ F.freeVars, z = 0 := fun z hz => by
    simp only [F, inner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8, n6⟩, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact this
    · simp [Term.vars] at h2; exact h2
    · rcases omegaSqMul_freeVars _ _ z h3 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h4) with h | h | h <;> simp [oneO, omegaPowO, consO_vars, Term.vars] at h <;> omega
    · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h5) with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases hN0FV _ _ z h6 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases hN0FV _ _ z h7 with h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars, Term.num] at h8; omega
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB (allI 710 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 711 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 712 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 713 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 714 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 715 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [Norm0 (.var 713) (.var 715), Norm0 (.var 710) (.var 714), AppendO (.var 710) (.var 712) (.var 713),
      RepeatOmegaO oneO (.succ (.var 711)) (.var 712), OmegaSqMul (.var 0) (.var 710), .neg (.eq (.var 0) zeroO), IsRawE0 (.var 0), ih]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → z ∉ (Form.eq (.var 715) (.add (.var 714) (.mul (.num 3) (.succ (.var 711))))).freeVars := fun z hz hm => by
      simp [Form.freeVars, Term.vars, Term.num] at hm; omega
    -- Unpack Norm0 b nb (var 24) and Norm0 m nm (var 25) first!
    refine exE_as 828 24 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr 828 (Or.inr (by omega))) (hGNF 828 (Or.inr (by omega))) (hFr 24 (Or.inl (by omega))) (hGNF 24 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hSub24 : (Form.and (RawCanonWorm (.var 710) (.var 828)) (SumSizeJ (.var 828) .zero (.var 714))).subst 828 (.var 24) =
        .and (RawCanonWorm (.var 710) (.var 24)) (SumSizeJ (.var 24) .zero (.var 714)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (710 : Nat) ≠ 828 by decide, show (714 : Nat) ≠ 828 by decide]
    haveP hU24 : Form.and (RawCanonWorm (.var 710) (.var 24)) (SumSizeJ (.var 24) .zero (.var 714)) := by rw [← hSub24]; exact assumeHead
    let Δ01 := (Form.and (RawCanonWorm (.var 710) (.var 828)) (SumSizeJ (.var 828) .zero (.var 714))).subst 828 (.var 24) :: Δ0
    have hFr01 : ∀ z, (10 ≤ z ∧ z ≤ 23) ∨ z = 25 ∨ z = 26 ∨ 800 ≤ z → FreshInCtx z Δ01 := fun z hz =>
      freshInCtx_cons (by
        rw [hSub24]
        exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr z (by rcases hz with h | rfl | rfl | h; exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 828 25 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr01 828 (Or.inr (Or.inr (Or.inr (by omega))))) (hGNF 828 (Or.inr (by omega)))
      (hFr01 25 (Or.inr (Or.inl rfl))) (hGNF 25 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hSub25 : (Form.and (RawCanonWorm (.var 713) (.var 828)) (SumSizeJ (.var 828) .zero (.var 715))).subst 828 (.var 25) =
        .and (RawCanonWorm (.var 713) (.var 25)) (SumSizeJ (.var 25) .zero (.var 715)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (713 : Nat) ≠ 828 by decide, show (715 : Nat) ≠ 828 by decide]
    haveP hU25 : Form.and (RawCanonWorm (.var 713) (.var 25)) (SumSizeJ (.var 25) .zero (.var 715)) := by rw [← hSub25]; exact assumeHead
    let Δ02 := (Form.and (RawCanonWorm (.var 713) (.var 828)) (SumSizeJ (.var 828) .zero (.var 715))).subst 828 (.var 25) :: Δ01
    have hFr02 : ∀ z, (10 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ02 := fun z hz =>
      freshInCtx_cons (by
        rw [hSub25]
        exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr01 z (by rcases hz with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))))
    -- Unpack a = consO 10 11 (since a ≠ 0)
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr02 y (Or.inr hy)) (fun z hz => by simp [Form.freeVars, Term.vars, Term.num] at hz; omega)
      (hFr02 10 (Or.inl (by omega))) (hFr02 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      (botE (negE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) assumeHead)) ?_
    let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ02
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
          (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
        (hFr02 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack b = consO 12 13, m = consO 12 14
    haveP hExB := omegaSqMul_elim_cons (tbv 10) (tbv 11) (tbv 710)
      (omegaSqMul_congr (to900v 0) (to900v 710) (to900 (termBelow_consO (tbv 10) (tbv 11))) (to900v 710) (andEL assumeHead) (eqRefl _)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    refine exE2_as 822 823 12 13 hExB ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
      (by omega) (by omega) (by omega) (hFr1 822 (Or.inr (by omega))) (hFr1 823 (Or.inr (by omega)))
      (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega)))
      (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
    have hSubB : ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) =
        .and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by
      simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
        omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ 822 by decide, show (10 : Nat) ≠ 823 by decide, show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide,
        show (12 : Nat) ≠ 823 by decide, show (710 : Nat) ≠ 822 by decide, show (710 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
    haveP hUB : Form.and (.eq (.var 710) (consO (.var 12) (.var 13))) (.and (Add2O (.var 10) (.var 12)) (OmegaSqMul (.var 11) (.var 13))) := by rw [← hSubB]; exact assumeHead
    let Δ2 := ((Form.and (.eq (.var 710) (consO (.var 822) (.var 823))) (.and (Add2O (.var 10) (.var 822)) (OmegaSqMul (.var 11) (.var 823)))).subst 822 (.var 12)).subst 823 (.var 13) :: Δ1
    have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubB]
        exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hExM := appendO_cons_elim (tbv 12) (tbv 13) (tbv 712) (tbv 713)
      (appendO_congr (tbv 710) (tbv 712) (tbv 713) (termBelow_consO (tbv 12) (tbv 13)) (tbv 712) (tbv 713) (andEL hUB) (eqRefl _) (eqRefl _)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    refine exE_as 825 14 hExM (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
      (hFr2 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
    have hSubM : (Form.and (.eq (.var 713) (consO (.var 12) (.var 825))) (AppendO (.var 13) (.var 712) (.var 825))).subst 825 (.var 14) =
        .and (.eq (.var 713) (consO (.var 12) (.var 14))) (AppendO (.var 13) (.var 712) (.var 14)) := by
      simp only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (12 : Nat) ≠ 825 by decide, show (13 : Nat) ≠ 825 by decide, show (712 : Nat) ≠ 825 by decide, show (713 : Nat) ≠ 825 by decide]
    haveP hUM : Form.and (.eq (.var 713) (consO (.var 12) (.var 14))) (AppendO (.var 13) (.var 712) (.var 14)) := by rw [← hSubM]; exact assumeHead
    let Δ3 := (Form.and (.eq (.var 713) (consO (.var 12) (.var 825))) (AppendO (.var 13) (.var 712) (.var 825))).subst 825 (.var 14) :: Δ2
    have hFr3 : ∀ z, (15 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubM]
        exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Materialize RawCanonWorm & SumSizeJ(j=1) for e'=12 (15,16) and j=0 for b'=13 (17,18), m'=14 (19,20)!
    haveP hR10 := andEL (andER (weakHead (weakHead assumeHead)))
    haveP hR11 := andER (andER (weakHead (weakHead assumeHead)))
    haveP hR12 := add2O_isRawE0 (tbv 10) (tbv 12) hR10 (andEL (andER (weakHead hUB)))
    haveP hR13 := omegaSqMul_isRawE0 (tbv 11) (tbv 13) hR11 (andER (andER (weakHead hUB)))
    haveP hRw712 := isCNF_to_raw (tbv 712) (repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_succ (tbv 711)) (tbv 712) isCNF_one
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    haveP hR14 := appendO_isRawE0 (tbv 13) (tbv 712) (tbv 14) hR13 hRw712 (andER hUM)
    haveP hNe12 := add2O_ne_zero (tbv 10) (tbv 12) hR10 (andEL (andER (weakHead hUB)))
    refine exE_as 820 15 (rawCanonWorm_total (tbv 12) hR12) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr3 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr3 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW15 : RawCanonWorm (.var 12) (.var 15) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
    let Δ4 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 15) :: Δ3
    have hFr4 : ∀ z, (16 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 16 (sumSizeJ_total (tbv 15) (termBelow_succ tb0) (rawCanonWorm_isWord (tbv 12) (tbv 15) (weakHead hR12) hW15)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr4 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS16 : SumSizeJ (.var 15) (.succ .zero) (.var 16) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (15 : Nat) ≠ 820 by decide] using assumeHead
    let Δ5 := (SumSizeJ (.var 15) (.succ .zero) (.var 820)).subst 820 (.var 16) :: Δ4
    have hFr5 : ∀ z, (17 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
      freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (15 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 17 (rawCanonWorm_total (tbv 13) (weakHead (weakHead hR13))) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW17 : RawCanonWorm (.var 13) (.var 17) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide] using assumeHead
    let Δ6 := (RawCanonWorm (.var 13) (.var 820)).subst 820 (.var 17) :: Δ5
    have hFr6 : ∀ z, (18 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 18 (sumSizeJ_total (tbv 17) tb0 (rawCanonWorm_isWord (tbv 13) (tbv 17) (weakHead (weakHead (weakHead hR13))) hW17)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr6 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS18 : SumSizeJ (.var 17) .zero (.var 18) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide] using assumeHead
    let Δ7 := (SumSizeJ (.var 17) .zero (.var 820)).subst 820 (.var 18) :: Δ6
    have hFr7 : ∀ z, (19 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ7 := fun z hz =>
      freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (hFr6 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 19 (rawCanonWorm_total (tbv 14) (weakHead (weakHead (weakHead (weakHead hR14))))) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr7 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr7 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW19 : RawCanonWorm (.var 14) (.var 19) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide] using assumeHead
    let Δ8 := (RawCanonWorm (.var 14) (.var 820)).subst 820 (.var 19) :: Δ7
    have hFr8 : ∀ z, (20 ≤ z ∧ z ≤ 23) ∨ 800 ≤ z → FreshInCtx z Δ8 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr7 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 20 (sumSizeJ_total (tbv 19) tb0 (rawCanonWorm_isWord (tbv 14) (tbv 19) (weakHead (weakHead (weakHead (weakHead (weakHead hR14))))) hW19)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr8 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr8 20 (Or.inl (by omega))) (hGNF 20 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS20 : SumSizeJ (.var 19) .zero (.var 20) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (19 : Nat) ≠ 820 by decide] using assumeHead
    -- Lift needed facts from Δ3 (depth +6)
    let Δcur := (SumSizeJ (.var 19) .zero (.var 820)).subst 820 (.var 20) :: Δ8
    let hL3 : ∀ {f : Form}, Prov Δ3 f → Prov Δcur f := fun p =>
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead p)))))
    haveP hR11' := hL3 hR11; haveP hR12' := hL3 hR12; haveP hR13' := hL3 hR13; haveP hR14' := hL3 hR14; haveP hNe12' := hL3 hNe12
    haveP hEqA : Form.eq (.var 0) (consO (.var 10) (.var 11)) := hL3 (andEL (weakHead (weakHead assumeHead)))
    haveP hUB' := hL3 (weakHead hUB); haveP hUM' := hL3 hUM
    haveP hU24' := hL3 (weakHead (weakHead (weakHead (weakHead hU24))))
    haveP hU25' := hL3 (weakHead (weakHead (weakHead hU25)))
    haveP hRep' : RepeatOmegaO oneO (.succ (.var 711)) (.var 712) := hL3 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hW15' := weakHead (weakHead (weakHead (weakHead (weakHead hW15))))
    haveP hS16' := weakHead (weakHead (weakHead (weakHead hS16)))
    haveP hW17' := weakHead (weakHead (weakHead hW17))
    haveP hS18' := weakHead (weakHead hS18)
    haveP hW19' := weakHead hW19
    haveP hWbCons := rawCanonWorm_congr (to900v 710) (to900v 24) (to900 (termBelow_consO (tbv 12) (tbv 13))) (to900v 24) (andEL hUB') (eqRefl _) (andEL hU24')
    haveP hWmCons := rawCanonWorm_congr (to900v 713) (to900v 25) (to900 (termBelow_consO (tbv 12) (tbv 14))) (to900v 25) (andEL hUM') (eqRefl _) (andEL hU25')
    -- Prove w = var 712 ≠ 0 using repeatOmegaO_strictMono (0 < succ k -> 0 < w -> w ≠ 0)!
    haveP h0LtW := repeatOmegaO_strictMono (termBelow_oneO 800) tb0 (termBelow_succ (tbv 711)) tb0 (tbv 712)
      isRawE0_one (zeroLtSucc (.var 711)) (repeatOmegaO_zero (termBelow_oneO 800)) hRep'
    haveP hNe712 : Form.neg (.eq (.var 712) zeroO) :=
      negI (negE (ltO_zero_neg tb0) (ltO_congr tb0 (tbv 712) tb0 tb0 (eqRefl _) assumeHead (weakHead h0LtW)))
    -- Now split t = var 11: zero vs ≠ 0!
    refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
    · -- t = 0 -> b' = 0 -> m' = w ≠ 0 -> nb = 16, nm = 16 + 1 + 20, and 20 + 1 = 3 * succ k!
      haveP hb'0 := omegaSqMul_elim_zero (tbv 13) (omegaSqMul_congr (to900v 11) (to900v 13) (to900 tb0) (to900v 13) assumeHead (eqRefl _) (andER (andER (weakHead hUB'))))
      haveP hm'w := appendO_unique tb0 (tbv 712) (tbv 14) (tbv 712)
        (appendO_congr (tbv 13) (tbv 712) (tbv 14) tb0 (tbv 712) (tbv 14) hb'0 (eqRefl _) (eqRefl _) (andER (weakHead hUM'))) (appendO_zero (tbv 712))
      haveP hNe14 : Form.neg (.eq (.var 14) zeroO) := negI (negE (weakHead (weakHead hNe712)) (eqTrans (eqSymm (weakHead hm'w)) assumeHead))
      haveP hNbEq := normJ_omegaPow_pos (tbv 12) (tbv 15) (tbv 24) tb0 (tbv 16) (tbv 714) (weakHead hR12') (weakHead hNe12')
        (weakHead hW15')
        (rawCanonWorm_congr (to900 (termBelow_consO (tbv 12) (tbv 13))) (to900v 24) (to900 (termBelow_consO (tbv 12) tb0)) (to900v 24) (consO_congr (eqRefl _) hb'0) (eqRefl _) (weakHead hWbCons))
        (weakHead hS16') (andER (weakHead hU24'))
      haveP hNmEq := normJ_cons_pos_pos (tbv 12) (tbv 14) (tbv 15) (tbv 19) (tbv 25) tb0 (tbv 16) (tbv 20) (tbv 715)
        (weakHead hR12') (weakHead hR14') (weakHead hNe12') hNe14
        (weakHead hW15') (weakHead hW19') (weakHead hWmCons) (weakHead hS16') (weakHead hS20) (andER (weakHead hU25'))
      haveP h20p1 := normJ0_repeatOmegaO_oneO (tbv 711) (tbv 712) (tbv 19) (tbv 20) (weakHead hRep')
        (rawCanonWorm_congr (to900v 14) (to900v 19) (to900v 712) (to900v 19) hm'w (eqRefl _) (weakHead hW19')) (weakHead hS20)
      exact eqTrans hNmEq (eqTrans (congrAddL _ (eqSymm hNbEq)) (congrAddR _ (eqTrans (addComm (.succ .zero) (.var 20)) h20p1)))
    · -- t ≠ 0 -> b' ≠ 0, m' ≠ 0 -> nb = 16 + 1 + 18, nm = 16 + 1 + 20, IH gives 20 = 18 + 3 * succ k!
      haveP hNe13 := omegaSqMul_ne_zero (tbv 11) (tbv 13) (weakHead hR11') assumeHead (andER (andER (weakHead hUB')))
      haveP hNe14 := appendO_ne_zero_left (tbv 13) (tbv 712) (tbv 14) hNe13 (andER (weakHead hUM'))
      haveP hNbEq := normJ_cons_pos_pos (tbv 12) (tbv 13) (tbv 15) (tbv 17) (tbv 24) tb0 (tbv 16) (tbv 18) (tbv 714)
        (weakHead hR12') (weakHead hR13') (weakHead hNe12') hNe13
        (weakHead hW15') (weakHead hW17') (weakHead hWbCons) (weakHead hS16') (weakHead hS18') (andER (weakHead hU24'))
      haveP hNmEq := normJ_cons_pos_pos (tbv 12) (tbv 14) (tbv 15) (tbv 19) (tbv 25) tb0 (tbv 16) (tbv 20) (tbv 715)
        (weakHead hR12') (weakHead hR14') (weakHead hNe12') hNe14
        (weakHead hW15') (weakHead hW19') (weakHead hWmCons) (weakHead hS16') (weakHead hS20) (andER (weakHead hU25'))
      haveP hIH := useIH1 hFB (allFreeBelow_of_only0 hF0)
        (weakHead (hL3 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
        (a := .var 11) (tbv7 11) (ltRwR (.var 11) (eqSymm (weakHead hEqA)) (consO_tail_lt (.var 10) (.var 11)))
      simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
        show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, show (715 : Nat) ≠ 0 by decide,
        ↓reduceIte, hISub _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at hIH
      haveP hI1 := allE 710 (.var 13) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
        show (714 : Nat) ≠ 710 by decide, show (715 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 710 (Or.inl (by decide)),
        Term.subst, show (11 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE_self 711 _ hI1
      haveP hI3 := allE_self 712 _ hI2
      haveP hI4 := allE 713 (.var 14) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI3
      simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, show (715 : Nat) ≠ 713 by decide, ↓reduceIte,
        hISub _ _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, show (11 : Nat) ≠ 713 by decide, show (13 : Nat) ≠ 713 by decide,
        show (711 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide] at hI4
      haveP hI5 := allE 714 (.var 18) _ (safe_of_boundIn_below (lo := 715) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI4
      simp only [Form.subst, show (715 : Nat) ≠ 714 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst,
        show (11 : Nat) ≠ 714 by decide, show (13 : Nat) ≠ 714 by decide, show (711 : Nat) ≠ 714 by decide,
        show (712 : Nat) ≠ 714 by decide, show (14 : Nat) ≠ 714 by decide] at hI5
      haveP hI6 := allE 715 (.var 20) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _) (tbv 20)) hI5
      simp only [hISub _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 715 by decide, show (13 : Nat) ≠ 715 by decide, show (711 : Nat) ≠ 715 by decide,
        show (712 : Nat) ≠ 715 by decide, show (14 : Nat) ≠ 715 by decide, show (18 : Nat) ≠ 715 by decide] at hI6
      haveP hEqTail := impE (impE (impE (impE (impE (impE (impE hI6 (weakHead hR11')) assumeHead) (andER (andER (weakHead hUB'))))
        (weakHead hRep')) (andER (weakHead hUM')))
        (hN0Intro (tbv 13) (tbv 17) (tbv 18) (weakHead hW17') (weakHead hS18')))
        (hN0Intro (tbv 14) (tbv 19) (tbv 20) (weakHead hW19') (weakHead hS20))
      exact eqTrans hNmEq (eqTrans (congrAddR _ (eqTrans (congrAddR _ hEqTail) (eqSymm (addAssoc (.succ .zero) (.var 18) _))))
        (eqTrans (eqSymm (addAssoc (.var 16) (.add (.succ .zero) (.var 18)) _)) (congrAddL _ (eqSymm hNbEq))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) ?_))))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 710 :: 711 :: 712 :: 713 :: 714 :: 715 :: boundVars (inner (.var 0) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714) (.var 715)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h | h | h; omega; omega; omega; omega; omega; omega; have := hIB _ _ _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    simp only [F, Form.subst, show (710 : Nat) ≠ 0 by decide, show (711 : Nat) ≠ 0 by decide, show (712 : Nat) ≠ 0 by decide,
      show (713 : Nat) ≠ 0 by decide, show (714 : Nat) ≠ 0 by decide, show (715 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst] at h0
    have h1 := allE 710 (.var 701) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h0
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
      show (714 : Nat) ≠ 710 by decide, show (715 : Nat) ≠ 710 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 710 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 710 by decide] at h1
    have h2 := allE 711 (.var 702) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
      show (715 : Nat) ≠ 711 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 711 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 711 by decide, show (701 : Nat) ≠ 711 by decide] at h2
    have h3 := allE 712 (.var 703) _ (safe_of_boundIn_below (lo := 713) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, show (715 : Nat) ≠ 712 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ 712 (Or.inl (by decide)),
      Term.subst, show (700 : Nat) ≠ 712 by decide, show (701 : Nat) ≠ 712 by decide, show (702 : Nat) ≠ 712 by decide] at h3
    have h4 := allE 713 (.var 704) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))
      (fun z hz => by simp [Term.vars] at hz; omega)) h3
    simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, show (715 : Nat) ≠ 713 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 713 by decide, show (701 : Nat) ≠ 713 by decide,
      show (702 : Nat) ≠ 713 by decide, show (703 : Nat) ≠ 713 by decide] at h4
    have h5 := allE 714 (.var 705) _ (safe_of_boundIn_below (lo := 715) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))
      (fun z hz => by simp [Term.vars] at hz; omega)) h4
    simp only [Form.subst, show (715 : Nat) ≠ 714 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst,
      show (700 : Nat) ≠ 714 by decide, show (701 : Nat) ≠ 714 by decide, show (702 : Nat) ≠ 714 by decide,
      show (703 : Nat) ≠ 714 by decide, show (704 : Nat) ≠ 714 by decide] at h5
    have h6 := allE 715 (.var 706) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _) (tbv 706)) h5
    simp only [hISub _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 715 by decide, show (701 : Nat) ≠ 715 by decide, show (702 : Nat) ≠ 715 by decide,
      show (703 : Nat) ≠ 715 by decide, show (704 : Nat) ≠ 715 by decide, show (705 : Nat) ≠ 715 by decide] at h6
    exact h6
  have hI := inst_closed_fn7 (Γ := Γ) inner hIB hISub ha hb hk hw hm hnb hnm hCl
  exact impE (impE (impE (impE (impE (impE (impE hI hRa) hne) hO) hRep) hAp) (hN0Intro hb hwb hnb hWb hSb)) (hN0Intro hm hwm hnm hWm hSm)

theorem omegaSqMul_append_omegaMul_norm {Γ : List Form} {a b r w m wb wm nb nm : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r) (hw : TermBelow 800 w) (hm : TermBelow 800 m)
    (hwb : TermBelow 800 wb) (hwm : TermBelow 800 wm) (hnb : TermBelow 800 nb) (hnm : TermBelow 800 nm)
    (hRa : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO)))
    (hO : Prov Γ (OmegaSqMul a b)) (hRep : Prov Γ (RepeatOmegaO oneO r w)) (hAp : Prov Γ (AppendO b w m))
    (hWb : Prov Γ (RawCanonWorm b wb)) (hWm : Prov Γ (RawCanonWorm m wm))
    (hSb : Prov Γ (SumSizeJ wb .zero nb)) (hSm : Prov Γ (SumSizeJ wm .zero nm)) :
    Prov Γ (.eq nm (.add nb (.mul (.num 3) r))) := by
  -- Use inst_closed_fn7 with Norm0 + split r = 0 vs ∃ k, r = succ k!
  let Norm0 (x n : Term) : Form := .ex 828 (.and (RawCanonWorm x (.var 828)) (SumSizeJ (.var 828) .zero n))
  have hN0B : ∀ x n, AllBoundIn 800 906 (Norm0 x n) := fun _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _))
  have hN0Sub : ∀ x n v, (v < 800 ∨ 906 ≤ v) → ∀ s, (Norm0 x n).subst v s = Norm0 (x.subst v s) (n.subst v s) :=
    fun _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne : (828 : Nat) ≠ v := by omega
      simp only [Norm0, Form.ex, Form.and, Form.subst, hne, ↓reduceIte, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  have hN0NF : ∀ {x n : Term} {z : Nat}, z ∉ x.vars → z ∉ n.vars → z ∉ (Norm0 x n).freeVars := fun h1 h2 hm => by
    simp only [Norm0, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm.1 with hA | hB
    · rcases rawCanonWorm_freeVars _ _ _ hA with h | h; exact h1 h; simp [Term.vars] at h; exact hm.2 h
    · rcases sumSizeJ_freeVars _ _ _ _ hB with h | h | h; simp [Term.vars] at h; exact hm.2 h; simp [Term.vars] at h; exact h2 h
  have hN0Intro : ∀ {Δ : List Form} {x wx n : Term}, TermBelow 800 x → TermBelow 800 wx → TermBelow 800 n →
      Prov Δ (RawCanonWorm x wx) → Prov Δ (SumSizeJ wx .zero n) → Prov Δ (Norm0 x n) := fun {Δ x wx n} hx hwx hn hW hS => by
    refine exI_below 828 wx _ (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) hwx ?_
    simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
      Term.subst, ↓reduceIte, term_subst_of_not_free x 828 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 828 _ (termBelow_not_mem hn (by omega))]
    exact andI hW hS
  let inner (a' b' r' w' m' nb' nm' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (.imp (OmegaSqMul a' b') (.imp (RepeatOmegaO oneO r' w')
      (.imp (AppendO b' w' m') (.imp (Norm0 b' nb') (.imp (Norm0 m' nm') (.eq nm' (.add nb' (.mul (.num 3) r')))))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6) := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (omegaSqMul_boundIn _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_eq _ _ _ _)))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) :=
    fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isRawE0_subst (x := v) hv9, omegaSqMul_subst _ _ v hv9, repeatOmegaO_subst (x := v) hv9,
        appendO_subst (x := v) hv9, hN0Sub _ _ v hv, oneO, omegaPowO, consO_subst, Term.subst, term_subst_num]
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
    let Δ0 := [Norm0 (.var 704) (.var 706), Norm0 (.var 701) (.var 705), AppendO (.var 701) (.var 703) (.var 704),
      RepeatOmegaO oneO (.var 702) (.var 703), OmegaSqMul (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ z = 828 ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars]; omega))
      (freshInCtx_cons (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ z = 828 ∨ z = 820 → z ∉ (Form.eq (.var 706) (.add (.var 705) (.mul (.num 3) (.var 702)))).freeVars := fun z hz hm => by
      simp [Form.freeVars, Term.vars, Term.num] at hm; omega
    refine exE_as 828 10 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr0 828 (Or.inr (Or.inl rfl))) (hGNF 828 (Or.inr (Or.inl rfl))) (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hS10 : (Form.and (RawCanonWorm (.var 701) (.var 828)) (SumSizeJ (.var 828) .zero (.var 705))).subst 828 (.var 10) =
        .and (RawCanonWorm (.var 701) (.var 10)) (SumSizeJ (.var 10) .zero (.var 705)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (701 : Nat) ≠ 828 by decide, show (705 : Nat) ≠ 828 by decide]
    haveP hU10 : Form.and (RawCanonWorm (.var 701) (.var 10)) (SumSizeJ (.var 10) .zero (.var 705)) := by rw [← hS10]; exact assumeHead
    let Δ1 := (Form.and (RawCanonWorm (.var 701) (.var 828)) (SumSizeJ (.var 828) .zero (.var 705))).subst 828 (.var 10) :: Δ0
    have hFr1 : ∀ z, (11 ≤ z ∧ z ≤ 14) ∨ z = 828 ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        rw [hS10]
        exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr0 z (by rcases hz with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)))
    refine exE_as 828 11 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr1 828 (Or.inr (Or.inl rfl))) (hGNF 828 (Or.inr (Or.inl rfl))) (hFr1 11 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hS11 : (Form.and (RawCanonWorm (.var 704) (.var 828)) (SumSizeJ (.var 828) .zero (.var 706))).subst 828 (.var 11) =
        .and (RawCanonWorm (.var 704) (.var 11)) (SumSizeJ (.var 11) .zero (.var 706)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (704 : Nat) ≠ 828 by decide, show (706 : Nat) ≠ 828 by decide]
    haveP hU11 : Form.and (RawCanonWorm (.var 704) (.var 11)) (SumSizeJ (.var 11) .zero (.var 706)) := by rw [← hS11]; exact assumeHead
    let Δ2 := (Form.and (RawCanonWorm (.var 704) (.var 828)) (SumSizeJ (.var 828) .zero (.var 706))).subst 828 (.var 11) :: Δ1
    have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 14) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by
        rw [hS11]
        exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr1 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr rfl)))
    refine orE (zero_or_ex_succ (.var 702) (tbv 702)) ?_ ?_
    · -- r = 0 -> w = 0 -> m = b -> nm = nb = nb + 3 * 0!
      haveP hw0 := repeatOmegaO_unique (termBelow_oneO 800) tb0 (tbv 703) tb0
        (repeatOmegaO_congr (termBelow_oneO 800) (tbv 702) (tbv 703) (termBelow_oneO 800) tb0 (tbv 703) (eqRefl _) assumeHead (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (repeatOmegaO_zero (termBelow_oneO 800))
      haveP hRb := omegaSqMul_isRawE0 (tbv 700) (tbv 701)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hmb := appendO_zero_right (tbv 701) (tbv 704) hRb
        (appendO_congr (tbv 701) (tbv 703) (tbv 704) (tbv 701) tb0 (tbv 704) (eqRefl _) hw0 (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      haveP hEqW := rawCanonWorm_unique (tbv 701) (tbv 11) (tbv 10) hRb
        (rawCanonWorm_congr (to900v 704) (to900v 11) (to900v 701) (to900v 11) hmb (eqRefl _) (andEL (weakHead hU11)))
        (andEL (weakHead (weakHead hU10)))
      haveP hEqN := sumSizeJ_unique (tbv 10) tb0 (tbv 706) (tbv 705) (rawCanonWorm_isWord (tbv 701) (tbv 10) hRb (andEL (weakHead (weakHead hU10))))
        (sumSizeJ_congr (to900v 11) (to900 tb0) (to900v 706) (to900v 10) (to900 tb0) (to900v 706) hEqW (eqRefl _) (eqRefl _) (andER (weakHead hU11)))
        (andER (weakHead (weakHead hU10)))
      exact eqTrans hEqN (eqTrans (eqSymm (addZero _)) (congrAddR _ (eqSymm (eqTrans (congrMulR (.num 3) assumeHead) (mulZero (.num 3))))))
    · -- r = succ k -> use omegaSqMul_append_omegaMul_norm_succ!
      refine exE_as 820 12 assumeHead (allBoundIn_eq _ _ _ _) (by decide)
        (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr2 820 (Or.inr rfl))) (hGNF 820 (Or.inr (Or.inr rfl)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (by intro hm; simp [Form.freeVars, Term.vars] at hm))) (hFr2 12 (Or.inl (by omega))))
        (hGNF 12 (Or.inl (by omega))) (by intro hm; simp [Form.freeVars, Term.vars] at hm) ?_
      haveP hEqR : Form.eq (.var 702) (.succ (.var 12)) := by
        simpa only [Form.subst, Term.subst, ↓reduceIte, show (702 : Nat) ≠ 820 by decide] using assumeHead
      haveP hRes := omegaSqMul_append_omegaMul_norm_succ (tbv 700) (tbv 701) (tbv 12) (tbv 703) (tbv 704) (tbv 10) (tbv 11) (tbv 705) (tbv 706)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (repeatOmegaO_congr (termBelow_oneO 800) (tbv 702) (tbv 703) (termBelow_oneO 800) (termBelow_succ (tbv 12)) (tbv 703) (eqRefl _) hEqR (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andEL (weakHead (weakHead (weakHead hU10)))) (andEL (weakHead (weakHead hU11)))
        (andER (weakHead (weakHead (weakHead hU10)))) (andER (weakHead (weakHead hU11)))
      exact eqTrans hRes (congrAddR _ (congrMulR (.num 3) (eqSymm hEqR)))
  have hI := inst_closed_fn7 (Γ := Γ) inner hIB hISub ha hb hr hw hm hnb hnm hCl
  exact impE (impE (impE (impE (impE (impE (impE hI hRa) hne) hO) hRep) hAp) (hN0Intro hb hwb hnb hWb hSb)) (hN0Intro hm hwm hnm hWm hSm)

/-! ## 4. Numeral Arithmetic Helpers and `MarkerO(a, r, t, m)` -/

theorem numAddEq {Γ : List Form} (a : Nat) : ∀ b : Nat, Prov Γ (.eq (.add (.num a) (.num b)) (.num (a + b)))
  | 0 => addZero (.num a)
  | b + 1 => eqTrans (addSucc (.num a) (.num b)) (congrSucc (numAddEq a b))

theorem numMulEq {Γ : List Form} (a : Nat) : ∀ b : Nat, Prov Γ (.eq (.mul (.num a) (.num b)) (.num (a * b)))
  | 0 => mulZero (.num a)
  | b + 1 => eqTrans (mulSucc (.num a) (.num b)) (eqTrans (congrAddL (.num a) (numMulEq a b)) (numAddEq (a * b) a))

theorem numLeOfLe {Γ : List Form} : ∀ {a b : Nat}, a ≤ b → Prov Γ (.le (.num a) (.num b))
  | a, b, h => by
    induction h with
    | refl => exact leRefl (.num a)
    | @step m _ ih => exact leTransCtx ih (leOfLt (leRefl (.num m)))

/-- Unpacked body of `MarkerO a r t m` for witnesses `b1, w1, u, b2, w2`. -/
def markerOBody (a r t m b1 w1 u b2 w2 : Term) : Form :=
  .and (OmegaSqMul a b1)
  (.and (RepeatOmegaO oneO r w1)
  (.and (AppendO b1 w1 u)
  (.and (OmegaSqMul u b2)
  (.and (RepeatOmegaO oneO t w2)
        (AppendO b2 w2 m)))))

/-- `MarkerO a r t m`: `m = ω^2 * (ω^2 * a + ω * r) + ω * t` (binders `840..844`). -/
def MarkerO (a r t m : Term) : Form :=
  .ex 840 (.ex 841 (.ex 842 (.ex 843 (.ex 844
    (markerOBody a r t m (.var 840) (.var 841) (.var 842) (.var 843) (.var 844))))))

theorem markerOBody_boundIn (a r t m b1 w1 u b2 w2 : Term) :
    AllBoundIn 800 906 (markerOBody a r t m b1 w1 u b2 w2) :=
  allBoundIn_and (omegaSqMul_boundIn _ _)
  (allBoundIn_and (repeatOmegaO_boundIn _ _ _)
  (allBoundIn_and (appendO_boundIn _ _ _)
  (allBoundIn_and (omegaSqMul_boundIn _ _)
  (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (appendO_boundIn _ _ _)))))

theorem markerO_boundIn (a r t m : Term) : AllBoundIn 800 906 (MarkerO a r t m) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _)))))

theorem markerOBody_not_free {a r t m b1 w1 u b2 w2 : Term} {z : Nat}
    (ha : z ∉ a.vars) (hr : z ∉ r.vars) (ht : z ∉ t.vars) (hm : z ∉ m.vars)
    (hb1 : z ∉ b1.vars) (hw1 : z ∉ w1.vars) (hu : z ∉ u.vars) (hb2 : z ∉ b2.vars) (hw2 : z ∉ w2.vars) :
    z ∉ (markerOBody a r t m b1 w1 u b2 w2).freeVars :=
  not_mem_freeVars_and (omegaSqMul_not_free ha hb1)
  (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars, hr, hw1]))
  (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, hb1, hw1, hu]))
  (not_mem_freeVars_and (omegaSqMul_not_free hu hb2)
  (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars, ht, hw2]))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, hb2, hw2, hm]))))))

theorem markerO_freeVars (a r t m : Term) (z : Nat) (h : z ∈ (MarkerO a r t m).freeVars) :
    z ∈ a.vars ∨ z ∈ r.vars ∨ z ∈ t.vars ∨ z ∈ m.vars := by
  simp only [MarkerO, markerOBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6, n4⟩, n3⟩, n2⟩, n1⟩, n0⟩
  · rcases omegaSqMul_freeVars _ _ z h1 with h | h; exact Or.inl h; simp [Term.vars] at h; exact absurd h n0
  · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h2) with h | h | h
    · simp [oneO, omegaPowO, consO_vars, Term.vars] at h
    · exact Or.inr (Or.inl h)
    · simp [Term.vars] at h; exact absurd h n1
  · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3) with h | h | h <;> simp [Term.vars] at h
    exact absurd h n0; exact absurd h n1; exact absurd h n2
  · rcases omegaSqMul_freeVars _ _ z h4 with h | h <;> simp [Term.vars] at h
    exact absurd h n2; exact absurd h n3
  · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h5) with h | h | h
    · simp [oneO, omegaPowO, consO_vars, Term.vars] at h
    · exact Or.inr (Or.inr (Or.inl h))
    · simp [Term.vars] at h; exact absurd h n4
  · rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h6) with h | h | h
    · simp [Term.vars] at h; exact absurd h n3
    · simp [Term.vars] at h; exact absurd h n4
    · exact Or.inr (Or.inr (Or.inr h))

theorem markerO_not_free {a r t m : Term} {z : Nat}
    (ha : z ∉ a.vars) (hr : z ∉ r.vars) (ht : z ∉ t.vars) (hm : z ∉ m.vars) :
    z ∉ (MarkerO a r t m).freeVars := fun h => by
  rcases markerO_freeVars a r t m z h with h1 | h2 | h3 | h4
  · exact ha h1
  · exact hr h2
  · exact ht h3
  · exact hm h4

theorem markerOBody_subst (a r t m b1 w1 u b2 w2 : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (markerOBody a r t m b1 w1 u b2 w2).subst x s =
    markerOBody (a.subst x s) (r.subst x s) (t.subst x s) (m.subst x s)
      (b1.subst x s) (w1.subst x s) (u.subst x s) (b2.subst x s) (w2.subst x s) := by
  simp only [markerOBody, Form.and, Form.subst, omegaSqMul_subst _ _ x hx, repeatOmegaO_subst (x := x) hx,
    appendO_subst (x := x) hx, oneO, omegaPowO, consO_subst, Term.subst]

theorem markerO_subst (a r t m : Term) (x : Nat) (hx : (x < 900 ∨ 906 ≤ x) ∧ (x < 840 ∨ 845 ≤ x)) (s : Term) :
    (MarkerO a r t m).subst x s = MarkerO (a.subst x s) (r.subst x s) (t.subst x s) (m.subst x s) := by
  have n0 : (840 : Nat) ≠ x := by omega
  have n1 : (841 : Nat) ≠ x := by omega
  have n2 : (842 : Nat) ≠ x := by omega
  have n3 : (843 : Nat) ≠ x := by omega
  have n4 : (844 : Nat) ≠ x := by omega
  simp only [MarkerO, Form.ex, Form.subst, n0, n1, n2, n3, n4, ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ x hx.1, Term.subst]

theorem markerO_congr {Γ : List Form} {a1 r1 t1 m1 a2 r2 t2 m2 : Term}
    (ha1 : TermBelow 800 a1) (hr1 : TermBelow 800 r1) (ht1 : TermBelow 800 t1) (hm1 : TermBelow 800 m1)
    (ha2 : TermBelow 800 a2) (hr2 : TermBelow 800 r2) (ht2 : TermBelow 800 t2) (hm2 : TermBelow 800 m2)
    (ea : Prov Γ (.eq a1 a2)) (er : Prov Γ (.eq r1 r2)) (et : Prov Γ (.eq t1 t2)) (em' : Prov Γ (.eq m1 m2))
    (h : Prov Γ (MarkerO a1 r1 t1 m1)) : Prov Γ (MarkerO a2 r2 t2 m2) := by
  have h1 : Prov Γ (MarkerO a2 r1 t1 m1) := by
    have hs := eqSubstCtx 906 a1 a2 (MarkerO (.var 906) r1 t1 m1)
      (safe_of_boundIn_below (markerO_boundIn _ _ _ _) ha1) (safe_of_boundIn_below (markerO_boundIn _ _ _ _) ha2) ea
      (by simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
        term_subst_of_not_free r1 906 _ (termBelow_not_mem hr1 (by omega)),
        term_subst_of_not_free t1 906 _ (termBelow_not_mem ht1 (by omega)),
        term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using h)
    simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
      term_subst_of_not_free r1 906 _ (termBelow_not_mem hr1 (by omega)),
      term_subst_of_not_free t1 906 _ (termBelow_not_mem ht1 (by omega)),
      term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using hs
  have h2 : Prov Γ (MarkerO a2 r2 t1 m1) := by
    have hs := eqSubstCtx 906 r1 r2 (MarkerO a2 (.var 906) t1 m1)
      (safe_of_boundIn_below (markerO_boundIn _ _ _ _) hr1) (safe_of_boundIn_below (markerO_boundIn _ _ _ _) hr2) er
      (by simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
        term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
        term_subst_of_not_free t1 906 _ (termBelow_not_mem ht1 (by omega)),
        term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using h1)
    simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free t1 906 _ (termBelow_not_mem ht1 (by omega)),
      term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using hs
  have h3 : Prov Γ (MarkerO a2 r2 t2 m1) := by
    have hs := eqSubstCtx 906 t1 t2 (MarkerO a2 r2 (.var 906) m1)
      (safe_of_boundIn_below (markerO_boundIn _ _ _ _) ht1) (safe_of_boundIn_below (markerO_boundIn _ _ _ _) ht2) et
      (by simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
        term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
        term_subst_of_not_free r2 906 _ (termBelow_not_mem hr2 (by omega)),
        term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using h2)
    simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free r2 906 _ (termBelow_not_mem hr2 (by omega)),
      term_subst_of_not_free m1 906 _ (termBelow_not_mem hm1 (by omega))] using hs
  have hs := eqSubstCtx 906 m1 m2 (MarkerO a2 r2 t2 (.var 906))
    (safe_of_boundIn_below (markerO_boundIn _ _ _ _) hm1) (safe_of_boundIn_below (markerO_boundIn _ _ _ _) hm2) em'
    (by simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free r2 906 _ (termBelow_not_mem hr2 (by omega)),
      term_subst_of_not_free t2 906 _ (termBelow_not_mem ht2 (by omega))] using h3)
  simpa [markerO_subst _ _ _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide)⟩, Term.subst,
    term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free r2 906 _ (termBelow_not_mem hr2 (by omega)),
    term_subst_of_not_free t2 906 _ (termBelow_not_mem ht2 (by omega))] using hs

theorem markerO_intro {Γ : List Form} {a r t m b1 w1 u b2 w2 : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hb1 : TermBelow 800 b1) (hw1 : TermBelow 800 w1) (hu : TermBelow 800 u) (hb2 : TermBelow 800 b2) (hw2 : TermBelow 800 w2)
    (hBody : Prov Γ (markerOBody a r t m b1 w1 u b2 w2)) : Prov Γ (MarkerO a r t m) := by
  refine exI_below 840 b1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _))))) hb1 ?_
  simp only [Form.ex, Form.subst, show (841 : Nat) ≠ 840 by decide, show (842 : Nat) ≠ 840 by decide, show (843 : Nat) ≠ 840 by decide, show (844 : Nat) ≠ 840 by decide,
    ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ 840 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 840 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 840 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free t 840 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 840 _ (termBelow_not_mem hm (by omega))]
  refine exI_below 841 w1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _)))) hw1 ?_
  simp only [Form.subst, show (842 : Nat) ≠ 841 by decide, show (843 : Nat) ≠ 841 by decide, show (844 : Nat) ≠ 841 by decide,
    ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ 841 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 841 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 841 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free t 841 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 841 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free b1 841 _ (termBelow_not_mem hb1 (by omega))]
  refine exI_below 842 u _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _))) hu ?_
  simp only [Form.subst, show (843 : Nat) ≠ 842 by decide, show (844 : Nat) ≠ 842 by decide,
    ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ 842 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 842 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 842 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free t 842 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 842 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free b1 842 _ (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free w1 842 _ (termBelow_not_mem hw1 (by omega))]
  refine exI_below 843 b2 _ (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _)) hb2 ?_
  simp only [Form.subst, show (844 : Nat) ≠ 843 by decide, ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ 843 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 843 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 843 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free t 843 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 843 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free b1 843 _ (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free w1 843 _ (termBelow_not_mem hw1 (by omega)),
    term_subst_of_not_free u 843 _ (termBelow_not_mem hu (by omega))]
  refine exI_below 844 w2 _ (markerOBody_boundIn _ _ _ _ _ _ _ _ _) hw2 ?_
  simp only [markerOBody_subst _ _ _ _ _ _ _ _ _ 844 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a 844 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 844 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free t 844 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 844 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free b1 844 _ (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free w1 844 _ (termBelow_not_mem hw1 (by omega)),
    term_subst_of_not_free u 844 _ (termBelow_not_mem hu (by omega)), term_subst_of_not_free b2 844 _ (termBelow_not_mem hb2 (by omega))]
  exact hBody

/-- Reusable eliminator unpacking `MarkerO a r t m` into 5 fresh consecutive vars `v..v+4 < 800`. -/
theorem markerO_elim {Γ : List Form} (v : Nat) (hv : v + 4 < 800) {a r t m : Term} {q : Form}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hFr : ∀ z, (v ≤ z ∧ z ≤ v + 4) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Γ)
    (hqNF : ∀ z, (v ≤ z ∧ z ≤ v + 4) ∨ (840 ≤ z ∧ z ≤ 844) → z ∉ q.freeVars)
    (hA : ∀ k, k ≤ 4 → v + k ∉ a.vars) (hR : ∀ k, k ≤ 4 → v + k ∉ r.vars)
    (hT : ∀ k, k ≤ 4 → v + k ∉ t.vars) (hM : ∀ k, k ≤ 4 → v + k ∉ m.vars)
    (h : Prov Γ (MarkerO a r t m))
    (hStep : Prov (markerOBody a r t m (.var v) (.var (v + 1)) (.var (v + 2)) (.var (v + 3)) (.var (v + 4)) :: Γ) q) :
    Prov Γ q := by
  refine exE_as 840 v h (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (markerOBody_boundIn _ _ _ _ _ _ _ _ _)))))
    (by omega) (hFr 840 (Or.inr (by omega))) (hqNF 840 (Or.inr (by omega)))
    (hFr v (Or.inl (by omega))) (hqNF v (Or.inl (by omega)))
    (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (markerOBody_not_free (hA 0 (by omega)) (hR 0 (by omega)) (hT 0 (by omega)) (hM 0 (by omega))
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))) ?_
  have hSub0 : (Form.ex 841 (.ex 842 (.ex 843 (.ex 844 (markerOBody a r t m (.var 840) (.var 841) (.var 842) (.var 843) (.var 844)))))).subst 840 (.var v) =
      .ex 841 (.ex 842 (.ex 843 (.ex 844 (markerOBody a r t m (.var v) (.var 841) (.var 842) (.var 843) (.var 844))))) := by
    simp only [Form.ex, Form.subst, show (841 : Nat) ≠ 840 by decide, show (842 : Nat) ≠ 840 by decide, show (843 : Nat) ≠ 840 by decide, show (844 : Nat) ≠ 840 by decide,
      ↓reduceIte, markerOBody_subst _ _ _ _ _ _ _ _ _ 840 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free a 840 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free r 840 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free t 840 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free m 840 _ (termBelow_not_mem hm (by omega))]
  haveP hEx4 : Form.ex 841 (.ex 842 (.ex 843 (.ex 844 (markerOBody a r t m (.var v) (.var 841) (.var 842) (.var 843) (.var 844))))) := by
    rw [← hSub0]; exact assumeHead
  let Δ1 := (Form.ex 841 (.ex 842 (.ex 843 (.ex 844 (markerOBody a r t m (.var 840) (.var 841) (.var 842) (.var 843) (.var 844)))))).subst 840 (.var v) :: Γ
  have hFr1 : ∀ z, (v + 1 ≤ z ∧ z ≤ v + 4) ∨ (841 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ1 := fun z hz => by
    refine freshInCtx_cons (by
      rw [hSub0]
      by_cases c1 : z = 841; exact not_mem_freeVars_ex (Or.inl c1)
      by_cases c2 : z = 842; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl c2)))
      by_cases c3 : z = 843; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl c3)))))
      by_cases c4 : z = 844; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl c4)))))))
      have hzV : v + 1 ≤ z ∧ z ≤ v + 4 := by omega
      have hk : z - v ≤ 4 := by omega
      have hzv : v + (z - v) = z := by omega
      exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (markerOBody_not_free (hzv ▸ hA (z - v) hk) (hzv ▸ hR (z - v) hk) (hzv ▸ hT (z - v) hk) (hzv ▸ hM (z - v) hk)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
      (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
  refine exE4_as 841 842 843 844 (v + 1) (v + 2) (v + 3) (v + 4) hEx4
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (markerOBody_boundIn _ _ _ _ _ _ _ _ _) ⟨by omega, by omega, by omega, by omega⟩
    ⟨hFr1 841 (Or.inr (by omega)), hFr1 842 (Or.inr (by omega)), hFr1 843 (Or.inr (by omega)), hFr1 844 (Or.inr (by omega))⟩
    ⟨hqNF 841 (Or.inr (by omega)), hqNF 842 (Or.inr (by omega)), hqNF 843 (Or.inr (by omega)), hqNF 844 (Or.inr (by omega))⟩
    ⟨hFr1 (v + 1) (Or.inl (by omega)), hFr1 (v + 2) (Or.inl (by omega)), hFr1 (v + 3) (Or.inl (by omega)), hFr1 (v + 4) (Or.inl (by omega))⟩
    ⟨hqNF (v + 1) (Or.inl (by omega)), hqNF (v + 2) (Or.inl (by omega)), hqNF (v + 3) (Or.inl (by omega)), hqNF (v + 4) (Or.inl (by omega))⟩
    ⟨markerOBody_not_free (hA 1 (by omega)) (hR 1 (by omega)) (hT 1 (by omega)) (hM 1 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega),
     markerOBody_not_free (hA 2 (by omega)) (hR 2 (by omega)) (hT 2 (by omega)) (hM 2 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega),
     markerOBody_not_free (hA 3 (by omega)) (hR 3 (by omega)) (hT 3 (by omega)) (hM 3 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega),
     markerOBody_not_free (hA 4 (by omega)) (hR 4 (by omega)) (hT 4 (by omega)) (hM 4 (by omega)) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)⟩ ?_
  haveP hB : markerOBody a r t m (.var v) (.var (v + 1)) (.var (v + 2)) (.var (v + 3)) (.var (v + 4)) := by
    simpa only [markerOBody_subst _ _ _ _ _ _ _ _ _ 841 (Or.inl (by decide)), markerOBody_subst _ _ _ _ _ _ _ _ _ 842 (Or.inl (by decide)),
      markerOBody_subst _ _ _ _ _ _ _ _ _ 843 (Or.inl (by decide)), markerOBody_subst _ _ _ _ _ _ _ _ _ 844 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (842 : Nat) ≠ 841 by decide, show (843 : Nat) ≠ 841 by decide, show (844 : Nat) ≠ 841 by decide,
      show (843 : Nat) ≠ 842 by decide, show (844 : Nat) ≠ 842 by decide, show (844 : Nat) ≠ 843 by decide,
      show v ≠ 841 by omega, show v ≠ 842 by omega, show v ≠ 843 by omega, show v ≠ 844 by omega,
      show v + 1 ≠ 842 by omega, show v + 1 ≠ 843 by omega, show v + 1 ≠ 844 by omega,
      show v + 2 ≠ 843 by omega, show v + 2 ≠ 844 by omega, show v + 3 ≠ 844 by omega,
      term_subst_of_not_free a 841 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 842 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a 843 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 844 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free r 841 _ (termBelow_not_mem hr (by omega)), term_subst_of_not_free r 842 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free r 843 _ (termBelow_not_mem hr (by omega)), term_subst_of_not_free r 844 _ (termBelow_not_mem hr (by omega)),
      term_subst_of_not_free t 841 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 842 _ (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free t 843 _ (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 844 _ (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free m 841 _ (termBelow_not_mem hm (by omega)), term_subst_of_not_free m 842 _ (termBelow_not_mem hm (by omega)),
      term_subst_of_not_free m 843 _ (termBelow_not_mem hm (by omega)), term_subst_of_not_free m 844 _ (termBelow_not_mem hm (by omega))] using assumeHead
  exact cut hB (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm'; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))) hStep)

theorem markerO_total {Γ : List Form} {a r t : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t)
    (hRa : Prov Γ (IsRawE0 a)) : Prov Γ (.ex 845 (MarkerO a r t (.var 845))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.imp (IsRawE0 (.var 700)) (.ex 845 (MarkerO (.var 700) (.var 710) (.var 711) (.var 845))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z [IsRawE0 (.var 700)] := fun z hz =>
      freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (Form.ex 845 (MarkerO (.var 700) (.var 710) (.var 711) (.var 845))).freeVars := fun z hz => by
      by_cases h8 : z = 845; exact not_mem_freeVars_ex (Or.inl h8)
      exact not_mem_freeVars_ex (Or.inr (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE_as 825 10 (omegaSqMul_total (tbv 700) assumeHead) (omegaSqMul_boundIn _ _) (by decide)
      (hFr0 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
      (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hO1 : OmegaSqMul (.var 700) (.var 10) := by simpa only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 825 by decide] using assumeHead
    let Δ1 := (OmegaSqMul (.var 700) (.var 825)).subst 825 (.var 10) :: [IsRawE0 (.var 700)]
    have hFr1 : ∀ z, (11 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by simp only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 825 by decide]; exact omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 800 11 (repeatOmegaO_total (termBelow_oneO 800) (tbv 710)) (repeatOmegaO_boundIn _ _ _) (by decide)
      (hFr1 800 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hFr1 11 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars])) ?_
    haveP hRep1 : RepeatOmegaO oneO (.var 710) (.var 11) := by simpa only [repeatOmegaO_subst (x := 800) (Or.inl (by decide)), oneO, omegaPowO, consO_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ 800 by decide] using assumeHead
    let Δ2 := (RepeatOmegaO oneO (.var 710) (.var 800)).subst 800 (.var 11) :: Δ1
    have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by simp only [repeatOmegaO_subst (x := 800) (Or.inl (by decide)), oneO, omegaPowO, consO_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ 800 by decide]; exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hR10 := omegaSqMul_isRawE0 (tbv 700) (tbv 10) (weakHead (weakHead assumeHead)) (weakHead hO1)
    refine exE_as 800 12 (appendO_total (tbv 10) (tbv 11) hR10) (appendO_boundIn _ _ _) (by decide)
      (hFr2 800 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hFr2 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
      (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
    haveP hAp1 : AppendO (.var 10) (.var 11) (.var 12) := by simpa only [appendO_subst (x := 800) (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 800 by decide, show (11 : Nat) ≠ 800 by decide] using assumeHead
    let Δ3 := (AppendO (.var 10) (.var 11) (.var 800)).subst 800 (.var 12) :: Δ2
    have hFr3 : ∀ z, (13 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (by simp only [appendO_subst (x := 800) (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 800 by decide, show (11 : Nat) ≠ 800 by decide]; exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hR12 := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) (weakHead hR10) (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 710) (tbv 11) isCNF_one (weakHead hRep1))) hAp1
    refine exE_as 825 13 (omegaSqMul_total (tbv 12) hR12) (omegaSqMul_boundIn _ _) (by decide)
      (hFr3 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr3 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hO2 : OmegaSqMul (.var 12) (.var 13) := by simpa only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 825 by decide] using assumeHead
    let Δ4 := (OmegaSqMul (.var 12) (.var 825)).subst 825 (.var 13) :: Δ3
    have hFr4 : ∀ z, (14 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (by simp only [omegaSqMul_subst _ _ 825 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 825 by decide]; exact omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 800 14 (repeatOmegaO_total (termBelow_oneO 800) (tbv 711)) (repeatOmegaO_boundIn _ _ _) (by decide)
      (hFr4 800 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hFr4 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
      (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, oneO, omegaPowO, consO_vars, Term.vars])) ?_
    haveP hRep2 : RepeatOmegaO oneO (.var 711) (.var 14) := by simpa only [repeatOmegaO_subst (x := 800) (Or.inl (by decide)), oneO, omegaPowO, consO_subst, Term.subst, ↓reduceIte, show (711 : Nat) ≠ 800 by decide] using assumeHead
    let Δ5 := (RepeatOmegaO oneO (.var 711) (.var 800)).subst 800 (.var 14) :: Δ4
    have hFr5 : ∀ z, z = 15 ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
      freshInCtx_cons (by simp only [repeatOmegaO_subst (x := 800) (Or.inl (by decide)), oneO, omegaPowO, consO_subst, Term.subst, ↓reduceIte, show (711 : Nat) ≠ 800 by decide]; exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
        (hFr4 z (by rcases hz with rfl | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hR13 := omegaSqMul_isRawE0 (tbv 12) (tbv 13) (weakHead (weakHead hR12)) (weakHead hO2)
    refine exE_as 800 15 (appendO_total (tbv 13) (tbv 14) hR13) (appendO_boundIn _ _ _) (by decide)
      (hFr5 800 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hFr5 15 (Or.inl rfl)) (hGNF 15 (Or.inl (by omega)))
      (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
    haveP hAp2 : AppendO (.var 13) (.var 14) (.var 15) := by simpa only [appendO_subst (x := 800) (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 800 by decide, show (14 : Nat) ≠ 800 by decide] using assumeHead
    refine exI_below 845 (.var 15) _ (markerO_boundIn _ _ _ _) (tbv 15) ?_
    simp only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 845 by decide, show (710 : Nat) ≠ 845 by decide, show (711 : Nat) ≠ 845 by decide]
    exact markerO_intro (tbv 700) (tbv 710) (tbv 711) (tbv 15) (tbv 10) (tbv 11) (tbv 12) (tbv 13) (tbv 14)
      (andI (weakHead (weakHead (weakHead (weakHead (weakHead hO1)))))
      (andI (weakHead (weakHead (weakHead (weakHead hRep1))))
      (andI (weakHead (weakHead (weakHead hAp1)))
      (andI (weakHead (weakHead hO2))
      (andI (weakHead hRep2) hAp2)))))
  have hI := inst_closed_fn3 (Γ := Γ) (fun a' r' t' => .imp (IsRawE0 a') (.ex 845 (MarkerO a' r' t' (.var 845))))
    (fun _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (markerO_boundIn _ _ _ _)))
    (fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); have hne : (845 : Nat) ≠ v := (by omega); simp only [Form.ex, Form.subst, hne, ↓reduceIte, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, Term.subst])
    ha hr ht hCl
  exact impE hI hRa

theorem markerO_unique {Γ : List Form} {a r t m1 m2 : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hRa : Prov Γ (IsRawE0 a)) (h1 : Prov Γ (MarkerO a r t m1)) (h2 : Prov Γ (MarkerO a r t m2)) :
    Prov Γ (.eq m1 m2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713
      (.imp (IsRawE0 (.var 700)) (.imp (MarkerO (.var 700) (.var 710) (.var 711) (.var 712))
      (.imp (MarkerO (.var 700) (.var 710) (.var 711) (.var 713)) (.eq (.var 712) (.var 713)))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI ?_)))))))
    let Δ0 := [MarkerO (.var 700) (.var 710) (.var 711) (.var 713), MarkerO (.var 700) (.var 710) (.var 711) (.var 712), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → z ∉ (Form.eq (.var 712) (.var 713)).freeVars := fun z hz =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 712)
      (fun z hz => hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    let Δ1 := markerOBody (.var 700) (.var 710) (.var 711) (.var 712) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) :: Δ0
    have hFr1 : ∀ z, (15 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine markerO_elim 15 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 713) hFr1
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    haveP hB1 := weakHead assumeHead; haveP hB2 := assumeHead
    haveP hRa' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    haveP hEqB1 := omegaSqMul_unique (tbv 700) (tbv 10) (tbv 15) hRa' (andEL hB1) (andEL hB2)
    haveP hEqW1 := repeatOmegaO_unique (termBelow_oneO 800) (tbv 710) (tbv 11) (tbv 16) (andEL (andER hB1)) (andEL (andER hB2))
    haveP hEqU := appendO_unique (tbv 10) (tbv 11) (tbv 12) (tbv 17) (andEL (andER (andER hB1)))
      (appendO_congr (tbv 15) (tbv 16) (tbv 17) (tbv 10) (tbv 11) (tbv 17) (eqSymm hEqB1) (eqSymm hEqW1) (eqRefl _) (andEL (andER (andER hB2))))
    haveP hRU := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) (omegaSqMul_isRawE0 (tbv 700) (tbv 10) hRa' (andEL hB1))
      (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 710) (tbv 11) isCNF_one (andEL (andER hB1)))) (andEL (andER (andER hB1)))
    haveP hEqB2 := omegaSqMul_unique (tbv 12) (tbv 13) (tbv 18) hRU (andEL (andER (andER (andER hB1))))
      (omegaSqMul_congr (to900v 17) (to900v 18) (to900v 12) (to900v 18) (eqSymm hEqU) (eqRefl _) (andEL (andER (andER (andER hB2)))))
    haveP hEqW2 := repeatOmegaO_unique (termBelow_oneO 800) (tbv 711) (tbv 14) (tbv 19) (andEL (andER (andER (andER (andER hB1))))) (andEL (andER (andER (andER (andER hB2)))))
    exact appendO_unique (tbv 13) (tbv 14) (tbv 712) (tbv 713) (andER (andER (andER (andER (andER hB1)))))
      (appendO_congr (tbv 18) (tbv 19) (tbv 713) (tbv 13) (tbv 14) (tbv 713) (eqSymm hEqB2) (eqSymm hEqW2) (eqRefl _) (andER (andER (andER (andER (andER hB2))))))
  have hI := inst_closed_fn5 (Γ := Γ) (fun a' r' t' m1' m2' => .imp (IsRawE0 a') (.imp (MarkerO a' r' t' m1') (.imp (MarkerO a' r' t' m2') (.eq m1' m2'))))
    (fun _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))))
    (fun _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩])
    ha hr ht hm1 hm2 hCl
  exact impE (impE (impE hI hRa) h1) h2

theorem markerO_isCNF {Γ : List Form} {a r t m : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hCa : Prov Γ (IsCNF a)) (hM : Prov Γ (MarkerO a r t m)) : Prov Γ (IsCNF m) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.imp (IsCNF (.var 700)) (.imp (MarkerO (.var 700) (.var 710) (.var 711) (.var 712)) (IsCNF (.var 712)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI ?_)))))
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 712)
      (fun z hz => freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
      (fun z hz => hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) assumeHead ?_
    haveP hCu := omegaSqMul_append_omegaMul_isCNF (tbv 700) (tbv 10) (tbv 710) (tbv 11) (tbv 12)
      (weakHead (weakHead assumeHead)) (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead)))
    exact omegaSqMul_append_omegaMul_isCNF (tbv 12) (tbv 13) (tbv 711) (tbv 14) (tbv 712)
      hCu (andEL (andER (andER (andER assumeHead)))) (andEL (andER (andER (andER (andER assumeHead))))) (andER (andER (andER (andER (andER assumeHead)))))
  have hI := inst_closed_fn4 (Γ := Γ) (fun a' r' t' m' => .imp (IsCNF a') (.imp (MarkerO a' r' t' m') (IsCNF m')))
    (fun _ _ _ _ => allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (isCNF_boundIn _)))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isCNF_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩])
    ha hr ht hm hCl
  exact impE (impE hI hCa) hM

theorem markerO_isLimit {Γ : List Form} {a r t m : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hRa : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hM : Prov Γ (MarkerO a r t m)) : Prov Γ (IsLimitO m) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.imp (IsRawE0 (.var 700)) (.imp (.neg (.eq (.var 700) zeroO)) (.imp (MarkerO (.var 700) (.var 710) (.var 711) (.var 712)) (IsLimitO (.var 712))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 712)
      (fun z hz => freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      (fun z hz => not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (by intro hm; simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) assumeHead ?_
    haveP hRa' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead assumeHead))
    haveP hNe' : Form.neg (.eq (.var 700) zeroO) := weakHead (weakHead assumeHead)
    haveP hRu := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) (omegaSqMul_isRawE0 (tbv 700) (tbv 10) hRa' (andEL assumeHead))
      (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 710) (tbv 11) isCNF_one (andEL (andER assumeHead)))) (andEL (andER (andER assumeHead)))
    haveP hNeU := appendO_ne_zero_left (tbv 10) (tbv 11) (tbv 12) (omegaSqMul_ne_zero (tbv 700) (tbv 10) hRa' hNe' (andEL assumeHead)) (andEL (andER (andER assumeHead)))
    exact omegaSqMul_append_omegaMul_isLimit (tbv 12) (tbv 13) (tbv 711) (tbv 14) (tbv 712) hRu hNeU
      (andEL (andER (andER (andER assumeHead)))) (andEL (andER (andER (andER (andER assumeHead))))) (andER (andER (andER (andER (andER assumeHead)))))
  have hI := inst_closed_fn4 (Γ := Γ) (fun a' r' t' m' => .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (.imp (MarkerO a' r' t' m') (IsLimitO m'))))
    (fun _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_neg (isSuccO_boundIn _))))))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [IsLimitO, Form.and, Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, isSuccO_subst (x := v) hv9, Term.subst])
    ha hr ht hm hCl
  exact impE (impE (impE hI hRa) hne) hM

theorem markerO_norm_le {Γ : List Form} {a r t m wa wm na nm : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hwa : TermBelow 800 wa) (hwm : TermBelow 800 wm) (hna : TermBelow 800 na) (hnm : TermBelow 800 nm)
    (hRa : Prov Γ (IsRawE0 a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hM : Prov Γ (MarkerO a r t m))
    (hWa : Prov Γ (RawCanonWorm a wa)) (hWm : Prov Γ (RawCanonWorm m wm))
    (hSa : Prov Γ (SumSizeJ wa .zero na)) (hSm : Prov Γ (SumSizeJ wm .zero nm)) :
    Prov Γ (.le nm (.add (.add (.mul (.num 25) na) (.mul (.num 15) r)) (.mul (.num 3) t))) := by
  let Norm0 (x n : Term) : Form := .ex 828 (.and (RawCanonWorm x (.var 828)) (SumSizeJ (.var 828) .zero n))
  have hN0B : ∀ x n, AllBoundIn 800 906 (Norm0 x n) := fun _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _))
  have hN0Sub : ∀ x n v, (v < 800 ∨ 906 ≤ v) → ∀ s, (Norm0 x n).subst v s = Norm0 (x.subst v s) (n.subst v s) :=
    fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); have hne : (828 : Nat) ≠ v := (by omega); simp only [Norm0, Form.ex, Form.and, Form.subst, hne, ↓reduceIte, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  have hN0NF : ∀ {x n : Term} {z : Nat}, z ∉ x.vars → z ∉ n.vars → z ∉ (Norm0 x n).freeVars := fun h1 h2 hm => by
    simp only [Norm0, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm.1 with hA | hB
    · rcases rawCanonWorm_freeVars _ _ _ hA with h | h; exact h1 h; simp [Term.vars] at h; exact hm.2 h
    · rcases sumSizeJ_freeVars _ _ _ _ hB with h | h | h; simp [Term.vars] at h; exact hm.2 h; simp [Term.vars] at h; exact h2 h
  have hN0Intro : ∀ {Δ : List Form} {x wx n : Term}, TermBelow 800 x → TermBelow 800 wx → TermBelow 800 n →
      Prov Δ (RawCanonWorm x wx) → Prov Δ (SumSizeJ wx .zero n) → Prov Δ (Norm0 x n) := fun {Δ x wx n} hx hwx hn hW hS => by
    refine exI_below 828 wx _ (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) hwx ?_
    simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
      Term.subst, ↓reduceIte, term_subst_of_not_free x 828 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free n 828 _ (termBelow_not_mem hn (by omega))]
    exact andI hW hS
  let inner (a' r' t' m' na' nm' : Term) : Form :=
    .imp (IsRawE0 a') (.imp (.neg (.eq a' zeroO)) (.imp (MarkerO a' r' t' m')
      (.imp (Norm0 a' na') (.imp (Norm0 m' nm') (.le nm' (.add (.add (.mul (.num 25) na') (.mul (.num 15) r')) (.mul (.num 3) t')))))))
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))))
    let Δ0 := [Norm0 (.var 712) (.var 714), Norm0 (.var 700) (.var 713), MarkerO (.var 700) (.var 710) (.var 711) (.var 712), .neg (.eq (.var 700) zeroO), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hN0NF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → z ∉ (Form.le (.var 714) (.add (.add (.mul (.num 25) (.var 713)) (.mul (.num 15) (.var 710))) (.mul (.num 3) (.var 711)))).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars, Term.num] at hm; omega
    -- Unpack Norm0 a na (var 10) and Norm0 m nm (var 11)
    refine exE_as 828 10 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr0 828 (Or.inr (by omega))) (hGNF 828 (Or.inr (by omega))) (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hS10 : (Form.and (RawCanonWorm (.var 700) (.var 828)) (SumSizeJ (.var 828) .zero (.var 713))).subst 828 (.var 10) =
        .and (RawCanonWorm (.var 700) (.var 10)) (SumSizeJ (.var 10) .zero (.var 713)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 828 by decide, show (713 : Nat) ≠ 828 by decide]
    haveP hU10 : Form.and (RawCanonWorm (.var 700) (.var 10)) (SumSizeJ (.var 10) .zero (.var 713)) := by rw [← hS10]; exact assumeHead
    let Δ1 := (Form.and (RawCanonWorm (.var 700) (.var 828)) (SumSizeJ (.var 828) .zero (.var 713))).subst 828 (.var 10) :: Δ0
    have hFr1 : ∀ z, (11 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by rw [hS10]; exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 828 11 (weakHead assumeHead) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr1 828 (Or.inr (by omega))) (hGNF 828 (Or.inr (by omega))) (hFr1 11 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hS11 : (Form.and (RawCanonWorm (.var 712) (.var 828)) (SumSizeJ (.var 828) .zero (.var 714))).subst 828 (.var 11) =
        .and (RawCanonWorm (.var 712) (.var 11)) (SumSizeJ (.var 11) .zero (.var 714)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (712 : Nat) ≠ 828 by decide, show (714 : Nat) ≠ 828 by decide]
    haveP hU11 : Form.and (RawCanonWorm (.var 712) (.var 11)) (SumSizeJ (.var 11) .zero (.var 714)) := by rw [← hS11]; exact assumeHead
    let Δ2 := (Form.and (RawCanonWorm (.var 712) (.var 828)) (SumSizeJ (.var 828) .zero (.var 714))).subst 828 (.var 11) :: Δ1
    have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by rw [hS11]; exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack MarkerO into vars 12..16 (b1=12, w1=13, u=14, b2=15, w2=16)!
    refine markerO_elim 12 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 712)
      (fun z hz => hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_
    let Δ3 := markerOBody (.var 700) (.var 710) (.var 711) (.var 712) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) :: Δ2
    have hFr3 : ∀ z, (17 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hRa' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    haveP hNe' : Form.neg (.eq (.var 700) zeroO) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    haveP hR12 := omegaSqMul_isRawE0 (tbv 700) (tbv 12) hRa' (andEL assumeHead)
    haveP hR14 := appendO_isRawE0 (tbv 12) (tbv 13) (tbv 14) hR12
      (isCNF_to_raw (tbv 13) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 710) (tbv 13) isCNF_one (andEL (andER assumeHead)))) (andEL (andER (andER assumeHead)))
    haveP hR15 := omegaSqMul_isRawE0 (tbv 14) (tbv 15) hR14 (andEL (andER (andER (andER assumeHead))))
    -- Materialize RawCanonWorm & SumSizeJ(0) for b1=12 (17,18), u=14 (19,20), b2=15 (21,22)!
    refine exE_as 820 17 (rawCanonWorm_total (tbv 12) hR12) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr3 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr3 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW17 : RawCanonWorm (.var 12) (.var 17) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
    let Δ4 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 17) :: Δ3
    have hFr4 : ∀ z, (18 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 18 (sumSizeJ_total (tbv 17) tb0 (rawCanonWorm_isWord (tbv 12) (tbv 17) (weakHead hR12) hW17)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr4 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS18 : SumSizeJ (.var 17) .zero (.var 18) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide] using assumeHead
    let Δ5 := (SumSizeJ (.var 17) .zero (.var 820)).subst 820 (.var 18) :: Δ4
    have hFr5 : ∀ z, (19 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
      freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 19 (rawCanonWorm_total (tbv 14) (weakHead (weakHead hR14))) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW19 : RawCanonWorm (.var 14) (.var 19) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide] using assumeHead
    let Δ6 := (RawCanonWorm (.var 14) (.var 820)).subst 820 (.var 19) :: Δ5
    have hFr6 : ∀ z, (20 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 20 (sumSizeJ_total (tbv 19) tb0 (rawCanonWorm_isWord (tbv 14) (tbv 19) (weakHead (weakHead (weakHead hR14))) hW19)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr6 20 (Or.inl (by omega))) (hGNF 20 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS20 : SumSizeJ (.var 19) .zero (.var 20) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (19 : Nat) ≠ 820 by decide] using assumeHead
    let Δ7 := (SumSizeJ (.var 19) .zero (.var 820)).subst 820 (.var 20) :: Δ6
    have hFr7 : ∀ z, (21 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ7 := fun z hz =>
      freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (19 : Nat) ≠ 820 by decide]; exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (hFr6 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 21 (rawCanonWorm_total (tbv 15) (weakHead (weakHead (weakHead (weakHead hR15))))) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr7 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr7 21 (Or.inl (by omega))) (hGNF 21 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW21 : RawCanonWorm (.var 15) (.var 21) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (15 : Nat) ≠ 820 by decide] using assumeHead
    let Δ8 := (RawCanonWorm (.var 15) (.var 820)).subst 820 (.var 21) :: Δ7
    have hFr8 : ∀ z, (22 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ8 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (15 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr7 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 22 (sumSizeJ_total (tbv 21) tb0 (rawCanonWorm_isWord (tbv 15) (tbv 21) (weakHead (weakHead (weakHead (weakHead (weakHead hR15))))) hW21)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr8 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr8 22 (Or.inl (by omega))) (hGNF 22 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS22 : SumSizeJ (.var 21) .zero (.var 22) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (21 : Nat) ≠ 820 by decide] using assumeHead
    let Δcur := (SumSizeJ (.var 21) .zero (.var 820)).subst 820 (.var 22) :: Δ8
    let hL3 : ∀ {f : Form}, Prov Δ3 f → Prov Δcur f := fun p => weakHead (weakHead (weakHead (weakHead (weakHead (weakHead p)))))
    haveP hB := hL3 assumeHead
    haveP hRa'' := hL3 hRa'; haveP hNe'' := hL3 hNe'; haveP hR14'' := hL3 hR14
    haveP hNe14 := appendO_ne_zero_left (tbv 12) (tbv 13) (tbv 14) (omegaSqMul_ne_zero (tbv 700) (tbv 12) hRa'' hNe'' (andEL hB)) (andEL (andER (andER hB)))
    haveP hU10' := hL3 (weakHead (weakHead hU10)); haveP hU11' := hL3 (weakHead hU11)
    haveP hW17' := weakHead (weakHead (weakHead (weakHead (weakHead hW17)))); haveP hS18' := weakHead (weakHead (weakHead (weakHead hS18)))
    haveP hW19' := weakHead (weakHead (weakHead hW19)); haveP hS20' := weakHead (weakHead hS20)
    haveP hW21' := weakHead hW21
    -- Chain the 4 bounds: 18 ≤ 5 * 713; 20 = 18 + 3 * 710; 22 ≤ 5 * 20; 714 = 22 + 3 * 711!
    haveP hB1Le := omegaSqMul_norm_le (tbv 700) (tbv 12) (tbv 10) (tbv 17) (tbv 713) (tbv 18) hRa'' (andEL hB) (andEL hU10') hW17' (andER hU10') hS18'
    haveP hUEq := omegaSqMul_append_omegaMul_norm (tbv 700) (tbv 12) (tbv 710) (tbv 13) (tbv 14) (tbv 17) (tbv 19) (tbv 18) (tbv 20)
      hRa'' hNe'' (andEL hB) (andEL (andER hB)) (andEL (andER (andER hB))) hW17' hW19' hS18' hS20'
    haveP hB2Le := omegaSqMul_norm_le (tbv 14) (tbv 15) (tbv 19) (tbv 21) (tbv 20) (tbv 22) hR14'' (andEL (andER (andER (andER hB)))) hW19' hW21' hS20' hS22
    haveP hMEq := omegaSqMul_append_omegaMul_norm (tbv 14) (tbv 15) (tbv 711) (tbv 16) (tbv 712) (tbv 21) (tbv 11) (tbv 22) (tbv 714)
      hR14'' hNe14 (andEL (andER (andER (andER hB)))) (andEL (andER (andER (andER (andER hB))))) (andER (andER (andER (andER (andER hB))))) hW21' (andEL hU11') hS22 (andER hU11')
    haveP hULe : Form.le (.var 20) (.add (.mul (.num 5) (.var 713)) (.mul (.num 3) (.var 710))) :=
      leRwL _ (eqSymm hUEq) (WormMarkerPA.addLeAdd hB1Le (leRefl _))
    haveP h5ULe : Form.le (.var 22) (.mul (.num 5) (.add (.mul (.num 5) (.var 713)) (.mul (.num 3) (.var 710)))) :=
      leTransCtx hB2Le (mulLeMulL (.num 5) hULe)
    haveP hDist : Form.eq (.mul (.num 5) (.add (.mul (.num 5) (.var 713)) (.mul (.num 3) (.var 710))))
        (.add (.mul (.num 25) (.var 713)) (.mul (.num 15) (.var 710))) :=
      eqTrans (mulAddL (.num 5) _ _) (congrAdd
        (eqTrans (eqSymm (mulAssoc (.num 5) (.num 5) (.var 713))) (congrMulL (.var 713) (numMulEq 5 5)))
        (eqTrans (eqSymm (mulAssoc (.num 5) (.num 3) (.var 710))) (congrMulL (.var 710) (numMulEq 5 3))))
    exact leRwL _ (eqSymm hMEq) (WormMarkerPA.addLeAdd (leRwR _ hDist h5ULe) (leRefl _))
  have hI := inst_closed_fn6 (Γ := Γ) inner
    (fun _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_imp (hN0B _ _) (allBoundIn_le _ _ _ _))))))
    (fun _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.le, Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, hN0Sub _ _ v hv, Term.subst, term_subst_num])
    ha hr ht hm hna hnm hCl
  exact impE (impE (impE (impE (impE hI hRa) hne) hM) (hN0Intro ha hwa hna hWa hSa)) (hN0Intro hm hwm hnm hWm hSm)

theorem markerO_fast {Γ : List Form} {a r t1 t2 m1 m2 : Term}
    (ha : TermBelow 800 a) (hr : TermBelow 800 r) (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hRa : Prov Γ (IsRawE0 a)) (hLt : Prov Γ (.lt t1 t2))
    (h1 : Prov Γ (MarkerO a r t1 m1)) (h2 : Prov Γ (MarkerO a r t2 m2)) : Prov Γ (LtO m1 m2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsRawE0 (.var 700)) (.imp (.lt (.var 711) (.var 712))
      (.imp (MarkerO (.var 700) (.var 710) (.var 711) (.var 713))
      (.imp (MarkerO (.var 700) (.var 710) (.var 712) (.var 714)) (LtO (.var 713) (.var 714)))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))
    let Δ0 := [MarkerO (.var 700) (.var 710) (.var 712) (.var 714), MarkerO (.var 700) (.var 710) (.var 711) (.var 713), .lt (.var 711) (.var 712), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → z ∉ (LtO (.var 713) (.var 714)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 710) (tbv 711) (tbv 713)
      (fun z hz => hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    let Δ1 := markerOBody (.var 700) (.var 710) (.var 711) (.var 713) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) :: Δ0
    have hFr1 : ∀ z, (15 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine markerO_elim 15 (by omega) (tbv 700) (tbv 710) (tbv 712) (tbv 714) hFr1
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    haveP hB1 := weakHead assumeHead; haveP hB2 := assumeHead
    haveP hRa' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hLt' : Form.lt (.var 711) (.var 712) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    haveP hEqB1 := omegaSqMul_unique (tbv 700) (tbv 10) (tbv 15) hRa' (andEL hB1) (andEL hB2)
    haveP hEqW1 := repeatOmegaO_unique (termBelow_oneO 800) (tbv 710) (tbv 11) (tbv 16) (andEL (andER hB1)) (andEL (andER hB2))
    haveP hEqU := appendO_unique (tbv 10) (tbv 11) (tbv 12) (tbv 17) (andEL (andER (andER hB1)))
      (appendO_congr (tbv 15) (tbv 16) (tbv 17) (tbv 10) (tbv 11) (tbv 17) (eqSymm hEqB1) (eqSymm hEqW1) (eqRefl _) (andEL (andER (andER hB2))))
    haveP hRU := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) (omegaSqMul_isRawE0 (tbv 700) (tbv 10) hRa' (andEL hB1))
      (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 710) (tbv 11) isCNF_one (andEL (andER hB1)))) (andEL (andER (andER hB1)))
    haveP hEqB2 := omegaSqMul_unique (tbv 12) (tbv 13) (tbv 18) hRU (andEL (andER (andER (andER hB1))))
      (omegaSqMul_congr (to900v 17) (to900v 18) (to900v 12) (to900v 18) (eqSymm hEqU) (eqRefl _) (andEL (andER (andER (andER hB2)))))
    haveP hLtW2 := repeatOmegaO_strictMono (termBelow_oneO 800) (tbv 711) (tbv 712) (tbv 14) (tbv 19) isRawE0_one hLt'
      (andEL (andER (andER (andER (andER hB1))))) (andEL (andER (andER (andER (andER hB2)))))
    exact appendO_lt_right (tbv 13) (tbv 14) (tbv 19) (tbv 713) (tbv 714)
      (omegaSqMul_isRawE0 (tbv 12) (tbv 13) hRU (andEL (andER (andER (andER hB1)))))
      (andER (andER (andER (andER (andER hB1)))))
      (appendO_congr (tbv 18) (tbv 19) (tbv 714) (tbv 13) (tbv 19) (tbv 714) (eqSymm hEqB2) (eqRefl _) (eqRefl _) (andER (andER (andER (andER (andER hB2))))))
      hLtW2
  have hI := inst_closed_fn6 (Γ := Γ) (fun a' r' t1' t2' m1' m2' =>
      .imp (IsRawE0 a') (.imp (.lt t1' t2') (.imp (MarkerO a' r' t1' m1') (.imp (MarkerO a' r' t2' m2') (LtO m1' m2')))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (cmpO_boundIn _ _ _)))))
    (fun _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ltO_subst hv9])
    ha hr ht1 ht2 hm1 hm2 hCl
  exact impE (impE (impE (impE hI hRa) hLt) h1) h2

theorem markerO_slow {Γ : List Form} {a r1 r2 t1 t2 m1 m2 : Term}
    (ha : TermBelow 800 a) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hRa : Prov Γ (IsRawE0 a)) (hLt : Prov Γ (.lt r1 r2))
    (h1 : Prov Γ (MarkerO a r1 t1 m1)) (h2 : Prov Γ (MarkerO a r2 t2 m2)) : Prov Γ (LtO m1 m2) := by
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (.imp (IsRawE0 (.var 700)) (.imp (.lt (.var 701) (.var 702))
      (.imp (MarkerO (.var 700) (.var 701) (.var 703) (.var 705))
      (.imp (MarkerO (.var 700) (.var 702) (.var 704) (.var 706)) (LtO (.var 705) (.var 706))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))))))
    let Δ0 := [MarkerO (.var 700) (.var 702) (.var 704) (.var 706), MarkerO (.var 700) (.var 701) (.var 703) (.var 705), .lt (.var 701) (.var 702), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → z ∉ (LtO (.var 705) (.var 706)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 701) (tbv 703) (tbv 705)
      (fun z hz => hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    let Δ1 := markerOBody (.var 700) (.var 701) (.var 703) (.var 705) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) :: Δ0
    have hFr1 : ∀ z, (15 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine markerO_elim 15 (by omega) (tbv 700) (tbv 702) (tbv 704) (tbv 706) hFr1
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    haveP hB1 := weakHead assumeHead; haveP hB2 := assumeHead
    haveP hRa' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hLt' : Form.lt (.var 701) (.var 702) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    haveP hEqB1 := omegaSqMul_unique (tbv 700) (tbv 10) (tbv 15) hRa' (andEL hB1) (andEL hB2)
    haveP hLtW1 := repeatOmegaO_strictMono (termBelow_oneO 800) (tbv 701) (tbv 702) (tbv 11) (tbv 16) isRawE0_one hLt' (andEL (andER hB1)) (andEL (andER hB2))
    haveP hRb1 := omegaSqMul_isRawE0 (tbv 700) (tbv 10) hRa' (andEL hB1)
    haveP hLtU := appendO_lt_right (tbv 10) (tbv 11) (tbv 16) (tbv 12) (tbv 17) hRb1 (andEL (andER (andER hB1)))
      (appendO_congr (tbv 15) (tbv 16) (tbv 17) (tbv 10) (tbv 16) (tbv 17) (eqSymm hEqB1) (eqRefl _) (eqRefl _) (andEL (andER (andER hB2)))) hLtW1
    haveP hRu1 := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) hRb1
      (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 701) (tbv 11) isCNF_one (andEL (andER hB1)))) (andEL (andER (andER hB1)))
    haveP hRu2 := appendO_isRawE0 (tbv 15) (tbv 16) (tbv 17) (omegaSqMul_isRawE0 (tbv 700) (tbv 15) hRa' (andEL hB2))
      (isCNF_to_raw (tbv 16) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 702) (tbv 16) isCNF_one (andEL (andER hB2)))) (andEL (andER (andER hB2)))
    exact omegaSqMul_append_omegaMul_lt (tbv 12) (tbv 17) (tbv 13) (tbv 18) (tbv 703) (tbv 704) (tbv 14) (tbv 19) (tbv 705) (tbv 706)
      hRu1 hRu2 hLtU (andEL (andER (andER (andER hB1)))) (andEL (andER (andER (andER hB2))))
      (andEL (andER (andER (andER (andER hB1))))) (andEL (andER (andER (andER (andER hB2)))))
      (andER (andER (andER (andER (andER hB1))))) (andER (andER (andER (andER (andER hB2)))))
  have hI := inst_closed_fn7 (Γ := Γ) (fun a' r1' r2' t1' t2' m1' m2' =>
      .imp (IsRawE0 a') (.imp (.lt r1' r2') (.imp (MarkerO a' r1' t1' m1') (.imp (MarkerO a' r2' t2' m2') (LtO m1' m2')))))
    (fun _ _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (cmpO_boundIn _ _ _)))))
    (fun _ _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ltO_subst hv9])
    ha hr1 hr2 ht1 ht2 hm1 hm2 hCl
  exact impE (impE (impE (impE hI hRa) hLt) h1) h2

theorem markerO_stage {Γ : List Form} {a1 a2 r1 r2 t1 t2 m1 m2 : Term}
    (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hr1 : TermBelow 800 r1) (hr2 : TermBelow 800 r2)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hR1 : Prov Γ (IsRawE0 a1)) (hR2 : Prov Γ (IsRawE0 a2)) (hLt : Prov Γ (LtO a1 a2))
    (h1 : Prov Γ (MarkerO a1 r1 t1 m1)) (h2 : Prov Γ (MarkerO a2 r2 t2 m2)) : Prov Γ (LtO m1 m2) := by
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (.imp (IsRawE0 (.var 700)) (.imp (IsRawE0 (.var 701)) (.imp (LtO (.var 700) (.var 701))
      (.imp (MarkerO (.var 700) (.var 702) (.var 704) (.var 706))
      (.imp (MarkerO (.var 701) (.var 703) (.var 705) (.var 707)) (LtO (.var 706) (.var 707))))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (allI 707 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))))))
    let Δ0 := [MarkerO (.var 701) (.var 703) (.var 705) (.var 707), MarkerO (.var 700) (.var 702) (.var 704) (.var 706),
      LtO (.var 700) (.var 701), IsRawE0 (.var 701), IsRawE0 (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → z ∉ (LtO (.var 706) (.var 707)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine markerO_elim 10 (by omega) (tbv 700) (tbv 702) (tbv 704) (tbv 706)
      (fun z hz => hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    let Δ1 := markerOBody (.var 700) (.var 702) (.var 704) (.var 706) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) :: Δ0
    have hFr1 : ∀ z, (15 ≤ z ∧ z ≤ 19) ∨ (840 ≤ z ∧ z ≤ 844) → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine markerO_elim 15 (by omega) (tbv 701) (tbv 703) (tbv 705) (tbv 707) hFr1
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead assumeHead) ?_
    haveP hB1 := weakHead assumeHead; haveP hB2 := assumeHead
    haveP hR1' : IsRawE0 (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    haveP hR2' : IsRawE0 (.var 701) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hLt' : LtO (.var 700) (.var 701) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    haveP hLtU := omegaSqMul_append_omegaMul_lt (tbv 700) (tbv 701) (tbv 10) (tbv 15) (tbv 702) (tbv 703) (tbv 11) (tbv 16) (tbv 12) (tbv 17)
      hR1' hR2' hLt' (andEL hB1) (andEL hB2) (andEL (andER hB1)) (andEL (andER hB2)) (andEL (andER (andER hB1))) (andEL (andER (andER hB2)))
    haveP hRu1 := appendO_isRawE0 (tbv 10) (tbv 11) (tbv 12) (omegaSqMul_isRawE0 (tbv 700) (tbv 10) hR1' (andEL hB1))
      (isCNF_to_raw (tbv 11) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 702) (tbv 11) isCNF_one (andEL (andER hB1)))) (andEL (andER (andER hB1)))
    haveP hRu2 := appendO_isRawE0 (tbv 15) (tbv 16) (tbv 17) (omegaSqMul_isRawE0 (tbv 701) (tbv 15) hR2' (andEL hB2))
      (isCNF_to_raw (tbv 16) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbv 703) (tbv 16) isCNF_one (andEL (andER hB2)))) (andEL (andER (andER hB2)))
    exact omegaSqMul_append_omegaMul_lt (tbv 12) (tbv 17) (tbv 13) (tbv 18) (tbv 704) (tbv 705) (tbv 14) (tbv 19) (tbv 706) (tbv 707)
      hRu1 hRu2 hLtU (andEL (andER (andER (andER hB1)))) (andEL (andER (andER (andER hB2))))
      (andEL (andER (andER (andER (andER hB1))))) (andEL (andER (andER (andER (andER hB2)))))
      (andER (andER (andER (andER (andER hB1))))) (andER (andER (andER (andER (andER hB2)))))
  have hI := inst_closed_fn8 (Γ := Γ) (fun a1' a2' r1' r2' t1' t2' m1' m2' =>
      .imp (IsRawE0 a1') (.imp (IsRawE0 a2') (.imp (LtO a1' a2') (.imp (MarkerO a1' r1' t1' m1') (.imp (MarkerO a2' r2' t2' m2') (LtO m1' m2'))))))
    (fun _ _ _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (cmpO_boundIn _ _ _))))))
    (fun _ _ _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ltO_subst hv9])
    ha1 ha2 hr1 hr2 ht1 ht2 hm1 hm2 hCl
  exact impE (impE (impE (impE (impE hI hR1) hR2) hLt) h1) h2

/-- Tower bound: `TauO (n+3) a → TauO (n+4) b → MarkerO a r t m → LtO m b`. -/
theorem markerO_tower {Γ : List Form} {n a b r t m : Term}
    (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hr : TermBelow 800 r) (ht : TermBelow 800 t) (hm : TermBelow 800 m)
    (hTa : Prov Γ (TauO (.succ (.succ (.succ n))) a))
    (hTb : Prov Γ (TauO (.succ (.succ (.succ (.succ n)))) b))
    (hM : Prov Γ (MarkerO a r t m)) : Prov Γ (LtO m b) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (TauO (.succ (.succ (.succ (.var 700)))) (.var 710))
      (.imp (TauO (.succ (.succ (.succ (.succ (.var 700))))) (.var 711))
      (.imp (MarkerO (.var 710) (.var 712) (.var 713) (.var 714)) (LtO (.var 714) (.var 711))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
    let Δ0 := [MarkerO (.var 710) (.var 712) (.var 713) (.var 714), TauO (.succ (.succ (.succ (.succ (.var 700))))) (.var 711), TauO (.succ (.succ (.succ (.var 700)))) (.var 710)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → z ∉ (LtO (.var 714) (.var 711)).freeVars := fun z hz =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    -- Step 1: unpack TauO (n+3) a -> a = omegaPowO c (var 11) with TauO (n+2) c!
    refine tauO_cases 10 11 (termBelow_succ (termBelow_succ (termBelow_succ (tbv 700)))) (tbv 710) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead assumeHead)) (botE (negE (succNeZero _) (andEL assumeHead))) ?_
    haveP hTc := tauO_congr (tbv 10) (tbv 11) (termBelow_succ (termBelow_succ (tbv 700))) (tbv 11) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
    let Δ1 := Form.and (.eq (.succ (.succ (.succ (.var 700)))) (.succ (.var 10))) (.and (.eq (.var 710) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11))) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
          (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Step 2: unpack TauO (n+2) c -> c = omegaPowO d (var 13) with TauO (n+1) d!
    refine tauO_cases 12 13 (termBelow_succ (termBelow_succ (tbv 700))) (tbv 11) (by omega) (by omega) (by omega)
      (fun y hy => hFr1 y (Or.inr hy))
      (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      hTc (botE (negE (succNeZero _) (andEL assumeHead))) ?_
    haveP hTd := tauO_congr (tbv 12) (tbv 13) (termBelow_succ (tbv 700)) (tbv 13) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
    let Δ2 := Form.and (.eq (.succ (.succ (.var 700))) (.succ (.var 12))) (.and (.eq (.var 11) (omegaPowO (.var 13))) (TauO (.var 12) (.var 13))) :: Δ1
    have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
          (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Step 3: unpack TauO (n+1) d -> d = omegaPowO f (var 15), so d ≠ 0!
    refine tauO_cases 14 15 (termBelow_succ (tbv 700)) (tbv 13) (by omega) (by omega) (by omega)
      (fun y hy => hFr2 y (Or.inr hy))
      (fun z hz => by rcases (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z hz) with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr2 14 (Or.inl (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      hTd (botE (negE (succNeZero _) (andEL assumeHead))) ?_
    let Δ3 := Form.and (.eq (.succ (.var 700)) (.succ (.var 14))) (.and (.eq (.var 13) (omegaPowO (.var 15))) (TauO (.var 14) (.var 15))) :: Δ2
    have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
          (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Step 4: unpack MarkerO into vars 16..20 (b1=16, w1=17, u=18, b2=19, w2=20)!
    refine markerO_elim 16 (by omega) (tbv 710) (tbv 712) (tbv 713) (tbv 714)
      (fun z hz => hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      (fun z hz => hGNF z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
      (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega) (fun _ _ => by simp [Term.vars]; omega)
      (weakHead (weakHead (weakHead assumeHead))) ?_
    let Δ4 := markerOBody (.var 710) (.var 712) (.var 713) (.var 714) (.var 16) (.var 17) (.var 18) (.var 19) (.var 20) :: Δ3
    have hFr4 : ∀ z, (21 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (markerOBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Now: c = consO d 0 with d = consO f 0 ≠ 0 -> Add2O c c -> OmegaSqMul a a -> b1 = a = consO c 0 -> u = consO c w1!
    haveP hEqA : Form.eq (.var 710) (consO (.var 11) zeroO) := andEL (andER (weakHead (weakHead (weakHead assumeHead))))
    haveP hEqC : Form.eq (.var 11) (consO (.var 13) zeroO) := andEL (andER (weakHead (weakHead assumeHead)))
    haveP hNeD : Form.neg (.eq (.var 13) zeroO) := negI (negE (consO_ne_zero (.var 15) zeroO) (eqTrans (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) assumeHead))
    haveP hAddCC : Add2O (.var 11) (.var 11) :=
      add2O_congr (termBelow_consO (tbv 13) tb0) (termBelow_consO (tbv 13) tb0) (tbv 11) (tbv 11) (eqSymm hEqC) (eqSymm hEqC) (add2O_cons_pos (tbv 13) tb0 hNeD)
    haveP hRa : IsRawE0 (.var 710) := isCNF_to_raw (tbv 710) (tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_succ (tbv 700)))) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    haveP hRc : IsRawE0 (.var 11) := andEL (isRawE0_cons_inv (tbv 11) tb0 (isRawE0_congr (tbv 710) (termBelow_consO (tbv 11) tb0) hEqA hRa))
    haveP hOaa : OmegaSqMul (.var 710) (.var 710) :=
      omegaSqMul_congr (to900 (termBelow_consO (tbv 11) tb0)) (to900 (termBelow_consO (tbv 11) tb0)) (to900v 710) (to900v 710)
        (eqSymm hEqA) (eqSymm hEqA) (omegaSqMul_cons (tbv 11) tb0 (tbv 11) tb0 hRc hAddCC omegaSqMul_zero)
    haveP hB1EqA := omegaSqMul_unique (tbv 710) (tbv 16) (tbv 710) hRa (andEL assumeHead) hOaa
    haveP hUEq : Form.eq (.var 18) (consO (.var 11) (.var 17)) :=
      appendO_unique (termBelow_consO (tbv 11) tb0) (tbv 17) (tbv 18) (termBelow_consO (tbv 11) (tbv 17))
        (appendO_congr (tbv 16) (tbv 17) (tbv 18) (termBelow_consO (tbv 11) tb0) (tbv 17) (tbv 18) (eqTrans hB1EqA hEqA) (eqRefl _) (eqRefl _) (andEL (andER (andER assumeHead))))
        (appendO_cons (tbv 11) tb0 (tbv 17) (tbv 17) (appendO_zero (tbv 17)))
    -- Unpack OmegaSqMul (consO c w1) b2 -> b2 = consO c' b2' (21, 22) with c' = c!
    haveP hExB2 := omegaSqMul_elim_cons (tbv 11) (tbv 17) (tbv 19)
      (omegaSqMul_congr (to900v 18) (to900v 19) (to900 (termBelow_consO (tbv 11) (tbv 17))) (to900v 19) hUEq (eqRefl _) (andEL (andER (andER (andER assumeHead)))))
    refine exE2_as 822 823 21 22 hExB2 ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (add2O_boundIn _ _) (omegaSqMul_boundIn _ _)))
      (by omega) (by omega) (by omega) (hFr4 822 (Or.inr (by omega))) (hFr4 823 (Or.inr (by omega)))
      (hGNF 822 (Or.inr (by omega))) (hGNF 823 (Or.inr (by omega))) (hFr4 21 (Or.inl (by omega))) (hFr4 22 (Or.inl (by omega)))
      (hGNF 21 (Or.inl (by omega))) (hGNF 22 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars]))))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]) (by simp [Term.vars])) (omegaSqMul_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
    have hSubB2 : ((Form.and (.eq (.var 19) (consO (.var 822) (.var 823))) (.and (Add2O (.var 11) (.var 822)) (OmegaSqMul (.var 17) (.var 823)))).subst 822 (.var 21)).subst 823 (.var 22) =
        .and (.eq (.var 19) (consO (.var 21) (.var 22))) (.and (Add2O (.var 11) (.var 21)) (OmegaSqMul (.var 17) (.var 22))) := by
      simp only [Form.and, Form.subst, consO_subst, add2O_subst _ _ 822 ⟨by decide, by decide⟩, add2O_subst _ _ 823 ⟨by decide, by decide⟩,
        omegaSqMul_subst _ _ 822 (Or.inl (by decide)), omegaSqMul_subst _ _ 823 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 823 by decide, show (17 : Nat) ≠ 822 by decide, show (17 : Nat) ≠ 823 by decide,
        show (21 : Nat) ≠ 823 by decide, show (19 : Nat) ≠ 822 by decide, show (19 : Nat) ≠ 823 by decide, show (823 : Nat) ≠ 822 by decide]
    haveP hUB2 : Form.and (.eq (.var 19) (consO (.var 21) (.var 22))) (.and (Add2O (.var 11) (.var 21)) (OmegaSqMul (.var 17) (.var 22))) := by rw [← hSubB2]; exact assumeHead
    haveP h21Eq11 := add2O_unique (tbv 11) (tbv 21) (tbv 11) (andEL (andER hUB2)) (weakHead hAddCC)
    let Δ5 := ((Form.and (.eq (.var 19) (consO (.var 822) (.var 823))) (.and (Add2O (.var 11) (.var 822)) (OmegaSqMul (.var 17) (.var 823)))).subst 822 (.var 21)).subst 823 (.var 22) :: Δ4
    have hFr5 : ∀ z, (23 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubB2]
        exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (add2O_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (omegaSqMul_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack AppendO (consO c b2') w2 m -> m = consO c m' (var 23)!
    haveP hExM := appendO_cons_elim (tbv 11) (tbv 22) (tbv 20) (tbv 714)
      (appendO_congr (tbv 19) (tbv 20) (tbv 714) (termBelow_consO (tbv 11) (tbv 22)) (tbv 20) (tbv 714)
        (eqTrans (andEL hUB2) (consO_congr h21Eq11 (eqRefl _))) (eqRefl _) (eqRefl _) (andER (andER (andER (andER (andER (weakHead assumeHead)))))))
    refine exE_as 825 23 hExM (allBoundIn_and (allBoundIn_eq _ _ _ _) (appendO_boundIn _ _ _)) (by decide)
      (hFr5 825 (Or.inr (by omega))) (hGNF 825 (Or.inr (by omega))) (hFr5 23 (Or.inl (by omega))) (hGNF 23 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm) (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
    haveP hUM : Form.and (.eq (.var 714) (consO (.var 11) (.var 23))) (AppendO (.var 22) (.var 20) (.var 23)) := by
      simpa only [Form.and, Form.subst, consO_subst, appendO_subst (x := 825) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 825 by decide, show (22 : Nat) ≠ 825 by decide, show (20 : Nat) ≠ 825 by decide, show (714 : Nat) ≠ 825 by decide] using assumeHead
    -- Compare m = consO c m' < consO a 0 = b via c < a (tauO_strictMono_step)!
    haveP hBeq : Form.eq (.var 711) (consO (.var 710) zeroO) :=
      tauO_unique (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (tbv 700))))) (tbv 711) (termBelow_omegaPowO (tbv 710))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (tauO_succ (termBelow_succ (termBelow_succ (termBelow_succ (tbv 700)))) (tbv 710)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    haveP hCLtA := tauO_strictMono_step (termBelow_succ (termBelow_succ (tbv 700))) (tbv 11) (tbv 710)
      (weakHead (weakHead (weakHead (weakHead (weakHead hTc)))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    exact ltO_congr (termBelow_consO (tbv 11) (tbv 23)) (termBelow_consO (tbv 710) tb0) (tbv 714) (tbv 711)
      (eqSymm (andEL hUM)) (eqSymm hBeq) (ltO_cons_intro_head (tbv 11) (tbv 23) (tbv 710) tb0 hCLtA)
  have hI := inst_closed_fn6 (Γ := Γ) (fun n' a' b' r' t' m' =>
      .imp (TauO (.succ (.succ (.succ n'))) a') (.imp (TauO (.succ (.succ (.succ (.succ n')))) b') (.imp (MarkerO a' r' t' m') (LtO m' b'))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (cmpO_boundIn _ _ _))))
    (fun _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, tauO_subst (x := v) hv9, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ltO_subst hv9, Term.subst])
    hn ha hb hr ht hm hCl
  exact impE (impE (impE hI hTa) hTb) hM

end Stair28ToHardy.WormOmegaPA

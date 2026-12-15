import Stair28ToHardy.WormOrdPA

/-!
# Stair28 `LexNF` and Greedy Canonical Step Theorem in PA

Proves inside `BeeperPA.Spec.PA`:
1. `PrevLe`: predecessor-≤-`c` predicate matching `CycleCandPA.rev_headLe_cases`.
2. `lexNF_rawCanonWorm`: every canonical worm `RawCanonWorm α M` (for `IsCNF α`) satisfies
   periodic-stream dominance `DomByStream B B r` at every valid cut `M = p ++ B ++ r`
   where `B = h ++ [c]`, `AllGt c h`, and `PrevLe p c`.
3. `cand_lex_greedy_step`: if `α` is a CNF limit ordinal, `RawCanonWorm α M`,
   `CandStepWorm W WNext`, `StripOf W Y`, `WormLtLex M Y`, and `wormSize M ≤ wormSize W`,
   then `¬ AllZero WNext` and for every `YNext` with `StripOf WNext YNext`, `WormLeLex M YNext`.
-/

namespace Stair28ToHardy.WormLexPA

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

/-! ## 1. `PrevLe` and Structural Helpers -/

/-- `PrevLe p c`: either `p = 0`, or `p = p0 ++ [b]` with `IsWord p0` and `b ≤ c` (binders `820, 821`). -/
def PrevLe (p c : Term) : Form :=
  .or (.eq p .zero)
    (.ex 820 (.ex 821 (.and (IsWord (.var 820)) (.and (.le (.var 821) c) (App (.var 820) (consT (.var 821) .zero) p)))))

theorem prevLe_boundIn (p c : Term) : AllBoundIn 800 906 (PrevLe p c) :=
  allBoundIn_or (allBoundIn_eq _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))))

theorem prevLe_freeVars (p c : Term) (z : Nat) (h : z ∈ (PrevLe p c).freeVars) :
    z ∈ p.vars ∨ z ∈ c.vars := by
  simp only [PrevLe, Form.or, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_append, List.mem_filter,
    bne_iff_ne, ne_eq, Term.vars, List.mem_singleton] at h
  rcases h with (hp | h0) | ⟨⟨h1 | ((h2 | h3) | h4), hne1⟩, hne0⟩
  · exact Or.inl hp
  · nomatch h0
  · have := isWord_freeVars _ z h1; simp [Term.vars] at this; exact absurd this hne0
  · exact absurd h2 hne1
  · exact Or.inr h3
  · rcases app_freeVars _ _ _ z h4 with ha | hb | hc
    · simp [Term.vars] at ha; exact absurd ha hne0
    · rcases (pairT_vars (.var 821) .zero z).mp hb with h1 | h1
      · simp [Term.vars] at h1; exact absurd h1 hne1
      · simp [Term.vars] at h1
    · exact Or.inl hc

theorem prevLe_not_free {p c : Term} {z : Nat} (hp : z ∉ p.vars) (hc : z ∉ c.vars) :
    z ∉ (PrevLe p c).freeVars := fun h => by
  rcases prevLe_freeVars p c z h with h1 | h1; exact hp h1; exact hc h1

theorem prevLe_subst (p c : Term) (x : Nat) (hx : x < 800 ∨ 906 ≤ x) (s : Term) :
    (PrevLe p c).subst x s = PrevLe (p.subst x s) (c.subst x s) := by
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  have hne0 : (820 : Nat) ≠ x := by omega
  have hne1 : (821 : Nat) ≠ x := by omega
  simp only [PrevLe, Form.or, Form.ex, Form.and, Form.le, Form.subst, hne0, hne1, ↓reduceIte,
    isWord_subst _ x hx9, app_subst _ _ _ x hx9, consT_subst, Term.subst]

theorem prevLe_congr {Γ : List Form} {p1 c1 p2 c2 : Term}
    (hp1 : TermBelow 800 p1) (hc1 : TermBelow 800 c1) (hp2 : TermBelow 800 p2) (hc2 : TermBelow 800 c2)
    (ep : Prov Γ (.eq p1 p2)) (ec : Prov Γ (.eq c1 c2)) (h : Prov Γ (PrevLe p1 c1)) :
    Prov Γ (PrevLe p2 c2) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (.eq (.var 700) (.var 711)) (.imp (.eq (.var 710) (.var 712)) (.imp (PrevLe (.var 700) (.var 710)) (PrevLe (.var 711) (.var 712))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (impI (impI (impI ?_))))))
    refine orE assumeHead (orIL (eqTrans (eqSymm (weakHead (weakHead (weakHead assumeHead)))) assumeHead)) ?_
    have hFr : ∀ z, 820 ≤ z → z ≤ 821 → FreshInCtx z
        [Form.ex 820 (.ex 821 (.and (IsWord (.var 820)) (.and (.le (.var 821) (.var 710)) (App (.var 820) (consT (.var 821) .zero) (.var 700))))),
         PrevLe (.var 700) (.var 710), .eq (.var 710) (.var 712), .eq (.var 700) (.var 711)] := fun z _ _ =>
      freshInCtx_cons (by rcases (show z = 820 ∨ z = 821 by omega) with rfl | rfl
                          · exact not_mem_freeVars_ex_self 820 _
                          · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 821 _)))
        (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    refine exE2 820 821 (hFr 820 (by omega) (by omega)) (hFr 821 (by omega) (by omega))
      (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) assumeHead ?_
    refine orIR (exI 820 (.var 820) _ (safe_self _ _) (exI 821 (.var 821) _ (safe_self _ _) ?_))
    rw [form_subst_self, form_subst_self]
    exact andI (andEL assumeHead)
      (andI (leRwR (.var 821) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER assumeHead)))
            (app_congr (to900v 820) (termOutside_consT (to900v 821) (to900 tb0)) (to900v 700)
              (to900v 820) (termOutside_consT (to900v 821) (to900 tb0)) (to900v 711)
              (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER (andER assumeHead))))
  have hI := inst_closed_fn4 (Γ := Γ) (fun p1' c1' p2' c2' => .imp (.eq p1' p2') (.imp (.eq c1' c2') (.imp (PrevLe p1' c1') (PrevLe p2' c2'))))
    (fun _ _ _ _ => allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (prevLe_boundIn _ _) (prevLe_boundIn _ _))))
    (fun _ _ _ _ v hv _ => by simp only [Form.subst, prevLe_subst _ _ v hv])
    hp1 hc1 hp2 hc2 hCl
  exact impE (impE (impE hI ep) ec) h

/-- `IsWord h → AllZero h → AllGt 0 h → h = 0`. -/
theorem allZero_allGt0_eq_zero {Γ : List Form} {h : Term} (hh : TermBelow 800 h)
    (hWh : Prov Γ (IsWord h)) (hZ : Prov Γ (AllZero h)) (hG : Prov Γ (AllGt .zero h)) :
    Prov Γ (.eq h .zero) := by
  have hCl : Prov [] (.all 700 (.imp (IsWord (.var 700)) (.imp (AllZero (.var 700)) (.imp (AllGt .zero (.var 700)) (.eq (.var 700) .zero))))) := by
    refine allI 700 (freshInCtx_nil _) (impI (impI (impI ?_)))
    refine isWord_cases 10 11 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (allZero_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
      (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (allZero_not_free (by simp [Term.vars])) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (weakHead (weakHead assumeHead)) assumeHead ?_
    haveP hZ1 := allZero_elim_cons (tbv 10) (tbv 11) (allZero_congr (to900v 700) (to900 (termBelow_consT (tbv 10) (tbv 11))) (andEL assumeHead) (weakHead (weakHead assumeHead)))
    haveP hG1 := allGt_elim_cons tb0 (tbv 10) (tbv 11) (allGt_congr (to900 tb0) (to900v 700) (to900 tb0) (to900 (termBelow_consT (tbv 10) (tbv 11))) (eqRefl _) (andEL assumeHead) (weakHead assumeHead))
    exact botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL hZ1) (andEL hG1)))
  have hI := inst_closed_fn1 (Γ := Γ) (fun h' => .imp (IsWord h') (.imp (AllZero h') (.imp (AllGt .zero h') (.eq h' .zero))))
    (fun _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_eq _ _ _ _))))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isWord_subst _ v hv9, allZero_subst _ v hv9, allGt_subst _ _ v hv9, Term.subst])
    hh hCl
  exact impE (impE (impE hI hWh) hZ) hG

/-- `IsWord a → App a b 0 → a = 0 ∧ b = 0`. -/
theorem app_eq_zero_inv {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hWa : Prov Γ (IsWord a)) (hAp : Prov Γ (App a b .zero)) :
    Prov Γ (.and (.eq a .zero) (.eq b .zero)) := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (IsWord (.var 700)) (.imp (App (.var 700) (.var 710) .zero) (.and (.eq (.var 700) .zero) (.eq (.var 710) .zero)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI ?_)))
    have hFr : ∀ z, 10 ≤ z → z ≤ 12 → FreshInCtx z [App (.var 700) (.var 710) .zero, IsWord (.var 700)] := fun z _ _ =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, 10 ≤ z → z ≤ 12 → z ∉ (Form.and (.eq (.var 700) .zero) (.eq (.var 710) .zero)).freeVars := fun z _ _ =>
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
    refine isWord_cases 10 11 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 10 (by omega) (by omega)) (hFr 11 (by omega) (by omega)) (hGNF 10 (by omega) (by omega)) (hGNF 11 (by omega) (by omega))
      (weakHead assumeHead) ?_ ?_
    · haveP hb0 := app_elim_nil (tbv 710) tb0 (app_congr (to900v 700) (to900v 710) (to900 tb0) (to900 tb0) (to900v 710) (to900 tb0) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact andI assumeHead (eqSymm hb0)
    · refine exE 12
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars]))) (hFr 12 (by omega) (by omega)))
        (hGNF 12 (by omega) (by omega))
        (app_elim_cons 12 (by decide) (tbv 10) (tbv 11) (tbv 710) tb0 (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (app_congr (to900v 700) (to900v 710) (to900 tb0) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 710) (to900 tb0) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))) ?_
      exact botE (negE (cons_ne_zero (.var 10) (.var 12)) (eqSymm (andEL assumeHead)))
  have hI := inst_closed_fn2 (Γ := Γ) (fun a' b' => .imp (IsWord a') (.imp (App a' b' .zero) (.and (.eq a' .zero) (.eq b' .zero))))
    (fun _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.and, Form.subst, isWord_subst _ v hv9, app_subst _ _ _ v hv9, Term.subst])
    ha hb hCl
  exact impE (impE hI hWa) hAp

/-- `AllGt 0 p → PrevLe p 0 → p = 0`. -/
theorem prevLe_allGt0_zero {Γ : List Form} {p : Term} (hp : TermBelow 800 p)
    (hG : Prov Γ (AllGt .zero p)) (hP : Prov Γ (PrevLe p .zero)) : Prov Γ (.eq p .zero) := by
  have hCl : Prov [] (.all 700 (.imp (AllGt .zero (.var 700)) (.imp (PrevLe (.var 700) .zero) (.eq (.var 700) .zero)))) := by
    refine allI 700 (freshInCtx_nil _) (impI (impI ?_))
    refine orE assumeHead assumeHead ?_
    refine exE2_as 820 821 10 11 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))
      (by omega) (by omega) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 821 _))) (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))))) (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))))) (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
    haveP h10 : Form.and (IsWord (.var 10)) (.and (.le (.var 11) .zero) (App (.var 10) (consT (.var 11) .zero) (.var 700))) := by
      simpa only [Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        isWord_subst _ 820 (Or.inl (by decide)), isWord_subst _ 821 (Or.inl (by decide)),
        app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
        consT_subst, Term.subst, show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide] using assumeHead
    haveP hG1 := andER (allGt_app_inv tb0 (tbv 10) (termBelow_consT (tbv 11) tb0) (tbv 700) (andEL h10) (andER (andER h10)) (weakHead (weakHead (weakHead assumeHead))))
    haveP h0lt := andEL (allGt_elim_cons tb0 (tbv 11) tb0 hG1)
    exact botE (negE (ltZeroCtx .zero) (ltLeTransCtx h0lt (andEL (andER h10))))
  have hI := inst_closed_fn1 (Γ := Γ) (fun p' => .imp (AllGt .zero p') (.imp (PrevLe p' .zero) (.eq p' .zero)))
    (fun _ => allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (prevLe_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, allGt_subst _ _ v hv9, prevLe_subst _ _ v hv, Term.subst])
    hp hCl
  exact impE (impE hI hG) hP

/-- Stripping `IncrWorm` preserves `PrevLe`: `IsWord p' → IncrWorm p' p → PrevLe p (c'+1) → PrevLe p' c'`. -/
theorem prevLe_of_incr {Γ : List Form} {p' p c' : Term}
    (hp' : TermBelow 800 p') (hp : TermBelow 800 p) (hc' : TermBelow 800 c')
    (hWp' : Prov Γ (IsWord p')) (hI : Prov Γ (IncrWorm p' p)) (hP : Prov Γ (PrevLe p (.succ c'))) :
    Prov Γ (PrevLe p' c') := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711
      (.imp (IsWord (.var 700)) (.imp (IncrWorm (.var 700) (.var 710)) (.imp (PrevLe (.var 710) (.succ (.var 711))) (PrevLe (.var 700) (.var 711)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    refine orE assumeHead
      (orIL (impE (andER (incrWorm_zero_iff (tbv 700) (tbv 710) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))) assumeHead)) ?_
    let Δ0 := [Form.ex 820 (.ex 821 (.and (IsWord (.var 820)) (.and (.le (.var 821) (.succ (.var 711))) (App (.var 820) (consT (.var 821) .zero) (.var 710))))),
      PrevLe (.var 710) (.succ (.var 711)), IncrWorm (.var 700) (.var 710), IsWord (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by by_cases h0 : z = 820; exact not_mem_freeVars_ex (Or.inl h0)
                          by_cases h1 : z = 821; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h1)))
                          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega) (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))))))
        (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (PrevLe (.var 700) (.var 711)).freeVars := fun z hz =>
      prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE2_as 820 821 10 11 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))
      (by omega) (by omega) (by omega)
      (hFr0 820 (Or.inr (by omega))) (hFr0 821 (Or.inr (by omega)))
      (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega)))
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
    haveP h10 : Form.and (IsWord (.var 10)) (.and (.le (.var 11) (.succ (.var 711))) (App (.var 10) (consT (.var 11) .zero) (.var 710))) := by
      simpa only [Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        isWord_subst _ 820 (Or.inl (by decide)), isWord_subst _ 821 (Or.inl (by decide)),
        app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
        consT_subst, Term.subst, show (710 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 821 by decide,
        show (711 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide] using assumeHead
    haveP hGp := incrWorm_allGt0 (tbv 700) (tbv 710) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
    haveP hG10 := allGt_app_inv tb0 (tbv 10) (termBelow_consT (tbv 11) tb0) (tbv 710) (andEL h10) (andER (andER h10)) hGp
    haveP h0lt11 := andEL (allGt_elim_cons tb0 (tbv 11) tb0 (andER hG10))
    let Δ1 := ((Form.and (IsWord (.var 820)) (.and (.le (.var 821) (.succ (.var 711))) (App (.var 820) (consT (.var 821) .zero) (.var 710)))).subst 820 (.var 10)).subst 821 (.var 11) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 15) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        simp only [Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
          isWord_subst _ 820 (Or.inl (by decide)), isWord_subst _ 821 (Or.inl (by decide)),
          app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
          consT_subst, Term.subst, show (710 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 821 by decide,
          show (711 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide]
        exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))
        (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
    -- 11 = succ 12, and 10 = incr 13
    refine orE (zero_or_ex_succ (.var 11) (tbv 11)) (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (weakHead h0lt11)))) ?_
    refine exE_as 820 12 assumeHead (allBoundIn_eq _ _ _ _) (by decide)
      (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr1 820 (Or.inr rfl))) (hGNF 820 (Or.inr (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))) (hFr1 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
      (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP h11eq : Form.eq (.var 11) (.succ (.var 12)) := by
      simpa only [Form.subst, Term.subst, show (11 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
    have hFr2 : ∀ z, 13 ≤ z → z ≤ 15 → FreshInCtx z
        [(Form.eq (.var 11) (.succ (.var 820))).subst 820 (.var 12), Form.ex 820 (.eq (.var 11) (.succ (.var 820)))] := fun z _ _ =>
      freshInCtx_cons (by simp only [Form.subst, Term.subst, show (11 : Nat) ≠ 820 by decide, ↓reduceIte]; exact not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))) (freshInCtx_nil _))
    have hFr2' : ∀ z, 13 ≤ z → z ≤ 15 → FreshInCtx z
        ((Form.eq (.var 11) (.succ (.var 820))).subst 820 (.var 12) :: Form.ex 820 (.eq (.var 11) (.succ (.var 820))) :: Δ1) := fun z h1 h2 =>
      freshInCtx_cons (by simp only [Form.subst, Term.subst, show (11 : Nat) ≠ 820 by decide, ↓reduceIte]; exact not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))) (hFr1 z (Or.inl (by omega))))
    refine exE 13 (hFr2' 13 (by omega) (by omega)) (hGNF 13 (Or.inl (by omega)))
      (incrWorm_of_allGt0 13 (by decide) (tbv 10) (by simp [Term.vars]) (andEL (weakHead (weakHead h10))) (andEL (weakHead (weakHead hG10)))) ?_
    refine exE 14 (freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2' 14 (by omega) (by omega)))
      (hGNF 14 (Or.inl (by omega)))
      (app_total 14 (by decide) (tbv 13) (termBelow_consT (tbv 12) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (andEL assumeHead)) ?_
    haveP hInc14 := incrWorm_app_intro (tbv 13) (termBelow_consT (tbv 12) tb0) (tbv 14) (tbv 10) (termBelow_consT (tbv 11) tb0) (tbv 710)
      (andEL (weakHead assumeHead)) assumeHead (andER (weakHead assumeHead))
      (incrWorm_congr (to900 (termBelow_consT (tbv 12) tb0)) (to900 (termBelow_consT (termBelow_succ (tbv 12)) tb0))
        (to900 (termBelow_consT (tbv 12) tb0)) (to900 (termBelow_consT (tbv 11) tb0)) (eqRefl _) (cons_congr (eqSymm (weakHead (weakHead h11eq))) (eqRefl _)) (incrWorm_cons (tbv 12) tb0 tb0 incrWorm_nil))
      (andER (andER (weakHead (weakHead (weakHead (weakHead h10))))))
    haveP hW14 := app_isWord (tbv 13) (termBelow_consT (tbv 12) tb0) (tbv 14) (andEL (weakHead assumeHead)) (isWord_cons (tbv 12) tb0 isWord_nil) assumeHead
    haveP hEq14 := incrWorm_inj (tbv 14) (tbv 700) (tbv 710) hW14
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      hInc14 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    haveP hLe12 : Form.le (.var 12) (.var 711) := succLeCancel (leRwL (.succ (.var 711)) (weakHead (weakHead h11eq)) (andEL (andER (weakHead (weakHead (weakHead (weakHead h10)))))))
    refine orIR (exI_below 820 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))) (tbv 13) ?_)
    simp only [Form.ex, Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
      isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst,
      show (700 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide]
    refine exI_below 821 (.var 12) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _))) (tbv 12) ?_
    simp only [Form.subst, ↓reduceIte, isWord_subst _ 821 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), consT_subst, Term.subst,
      show (700 : Nat) ≠ 821 by decide, show (711 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 821 by decide]
    exact andI (andEL (weakHead assumeHead))
      (andI hLe12 (app_congr (to900v 13) (to900 (termBelow_consT (tbv 12) tb0)) (to900v 14) (to900v 13) (to900 (termBelow_consT (tbv 12) tb0)) (to900v 700)
        (eqRefl _) (eqRefl _) hEq14 assumeHead))
  have hInst := inst_closed_fn3 (Γ := Γ) (fun p'_ p_ c'_ => .imp (IsWord p'_) (.imp (IncrWorm p'_ p_) (.imp (PrevLe p_ (.succ c'_)) (PrevLe p'_ c'_))))
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (prevLe_boundIn _ _) (prevLe_boundIn _ _))))
    (fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isWord_subst _ v hv9, incrWorm_subst _ _ v hv9, prevLe_subst _ _ v hv, Term.subst])
    hp' hp hc' hCl
  exact impE (impE (impE hInst hWp') hI) hP

/-- Suffix preservation of `PrevLe`: `IsWord u → IsWord pv → App u (0 :: pv) p → PrevLe p c → PrevLe pv c`. -/
theorem prevLe_of_suffix {Γ : List Form} {u pv p c : Term}
    (hu : TermBelow 800 u) (hpv : TermBelow 800 pv) (hp : TermBelow 800 p) (hc : TermBelow 800 c)
    (hWu : Prov Γ (IsWord u)) (hWpv : Prov Γ (IsWord pv))
    (hAp : Prov Γ (App u (consT .zero pv) p)) (hP : Prov Γ (PrevLe p c)) :
    Prov Γ (PrevLe pv c) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 700)) (.imp (IsWord (.var 710)) (.imp (App (.var 700) (consT .zero (.var 710)) (.var 711))
        (.imp (PrevLe (.var 711) (.var 712)) (PrevLe (.var 710) (.var 712)))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
      (impI (impI (impI (impI ?_)))))))
    refine orE (em (.eq (.var 710) .zero)) (orIL assumeHead) ?_
    refine orE (weakHead assumeHead)
      (botE (negE (cons_ne_zero .zero (.var 710)) (andER (app_eq_zero_inv (tbv 700) (termBelow_consT tb0 (tbv 710))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (app_congr (to900v 700) (to900 (termBelow_consT tb0 (tbv 710))) (to900v 711) (to900v 700) (to900 (termBelow_consT tb0 (tbv 710))) (to900 tb0)
          (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))))))) ?_
    let Δ0 := [Form.ex 820 (.ex 821 (.and (IsWord (.var 820)) (.and (.le (.var 821) (.var 712)) (App (.var 820) (consT (.var 821) .zero) (.var 711))))),
      .neg (.eq (.var 710) .zero), PrevLe (.var 711) (.var 712), App (.var 700) (consT .zero (.var 710)) (.var 711), IsWord (.var 710), IsWord (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ (820 ≤ z ∧ z ≤ 821) → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by by_cases h0 : z = 820; exact not_mem_freeVars_ex (Or.inl h0)
                          by_cases h1 : z = 821; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h1)))
                          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
                            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega) (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))))))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ (820 ≤ z ∧ z ≤ 821) → z ∉ (PrevLe (.var 710) (.var 712)).freeVars := fun z hz =>
      prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE2_as 820 821 10 11 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))
      (by omega) (by omega) (by omega)
      (hFr0 820 (Or.inr (by omega))) (hFr0 821 (Or.inr (by omega)))
      (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega)))
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
    haveP h10 : Form.and (IsWord (.var 10)) (.and (.le (.var 11) (.var 712)) (App (.var 10) (consT (.var 11) .zero) (.var 711))) := by
      simpa only [Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
        isWord_subst _ 820 (Or.inl (by decide)), isWord_subst _ 821 (Or.inl (by decide)),
        app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
        consT_subst, Term.subst, show (711 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 821 by decide,
        show (712 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide] using assumeHead
    let Δ1 := ((Form.and (IsWord (.var 820)) (.and (.le (.var 821) (.var 712)) (App (.var 820) (consT (.var 821) .zero) (.var 711)))).subst 820 (.var 10)).subst 821 (.var 11) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 14) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        simp only [Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
          isWord_subst _ 820 (Or.inl (by decide)), isWord_subst _ 821 (Or.inl (by decide)),
          app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
          consT_subst, Term.subst, show (711 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 821 by decide,
          show (712 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 821 by decide]
        exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))
        (hFr0 z (by rcases hz with h | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
    -- Form u0 = u ++ [0] (var 12), so App u0 pv p, then prev_le_suffix!
    refine exE 12 (hFr1 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
      (app_total 12 (by decide) (tbv 700) (termBelow_consT tb0 tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
    haveP hW12 := app_isWord (tbv 700) (termBelow_consT tb0 tb0) (tbv 12)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (isWord_cons tb0 tb0 isWord_nil) assumeHead
    haveP hApU0 := app_assoc_rev (tbv 700) (termBelow_consT tb0 tb0) (tbv 710) (tbv 12) (termBelow_consT tb0 (tbv 710)) (tbv 711)
      assumeHead (app_cons tb0 tb0 (tbv 710) (tbv 710) (app_nil (tbv 710)))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    haveP hSuf := prev_le_suffix (tbv 12) (tbv 710) (tbv 10) (tbv 11) (tbv 711) hW12
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (andEL (weakHead h10)) (weakHead (weakHead (weakHead assumeHead))) hApU0 (andER (andER (weakHead h10)))
    refine exE_as 820 13 hSuf (allBoundIn_and (isWord_boundIn _) (app_boundIn _ _ _)) (by decide)
      (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (hFr1 820 (Or.inr rfl))) (hGNF 820 (Or.inr (by omega)))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (hFr1 13 (Or.inl (by omega)))) (hGNF 13 (Or.inl (by omega)))
      (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))) ?_
    haveP h13 : Form.and (IsWord (.var 13)) (App (.var 13) (consT (.var 11) .zero) (.var 710)) := by
      simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
        consT_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide] using assumeHead
    refine orIR (exI_below 820 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))) (tbv 13) ?_)
    simp only [Form.ex, Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
      isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst,
      show (710 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide]
    refine exI_below 821 (.var 11) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _))) (tbv 11) ?_
    simp only [Form.subst, ↓reduceIte, isWord_subst _ 821 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), consT_subst, Term.subst,
      show (710 : Nat) ≠ 821 by decide, show (712 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 821 by decide]
    exact andI (andEL h13) (andI (andEL (andER (weakHead (weakHead h10)))) (andER h13))
  have hI := inst_closed_fn4 (Γ := Γ) (fun u' pv' p' c' =>
      .imp (IsWord u') (.imp (IsWord pv') (.imp (App u' (consT .zero pv') p') (.imp (PrevLe p' c') (PrevLe pv' c')))))
    (fun _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (prevLe_boundIn _ _) (prevLe_boundIn _ _)))))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isWord_subst _ v hv9, app_subst _ _ _ v hv9, prevLe_subst _ _ v hv, consT_subst, Term.subst])
    hu hpv hp hc hCl
  exact impE (impE (impE (impE hI hWu) hWpv) hAp) hP

/-! ## 2. `lexNF_rawCanonWorm` -/

/-- Shared inner body of `lexNF_rawCanonWorm` (all bound vars in `[800, 906)`). -/
def lexNFInner (a M p h c B pB r : Term) : Form :=
  .imp (IsCNF a) (.imp (RawCanonWorm a M) (.imp (IsWord p) (.imp (IsWord h)
  (.imp (AllGt c h) (.imp (PrevLe p c) (.imp (App h (consT c .zero) B)
  (.imp (App p B pB) (.imp (App pB r M) (DomByStream B B r)))))))))

theorem lexNFInner_boundIn (a M p h c B pB r : Term) :
    AllBoundIn 800 906 (lexNFInner a M p h c B pB r) :=
  allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (isWord_boundIn _)
  (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (prevLe_boundIn _ _)
  (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (domByStream_boundIn _ _ _)))))))))

theorem lexNFInner_subst (a M p h c B pB r : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (lexNFInner a M p h c B pB r).subst v s =
      lexNFInner (a.subst v s) (M.subst v s) (p.subst v s) (h.subst v s) (c.subst v s) (B.subst v s) (pB.subst v s) (r.subst v s) := by
  have hv9 : v < 900 ∨ 906 ≤ v := by omega
  simp only [lexNFInner, Form.subst, isCNF_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, isWord_subst _ v hv9,
    allGt_subst _ _ v hv9, prevLe_subst _ _ v hv, app_subst _ _ _ v hv9, domByStream_subst _ _ _ v hv9, consT_subst, Term.subst]

/-- Quantified `lexNF` body for a fixed ordinal `a` (bound vars `700..706`). -/
def lexNFFor (a : Term) : Form :=
  .all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
    (lexNFInner a (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))

theorem lexNFFor_validIndBound (a : Term) : ValidIndBound (lexNFFor a) :=
  validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
  (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
  (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))))))

theorem lexNFFor_subst (a : Term) (x : Nat) (hx : x < 700) (s : Term) :
    (lexNFFor a).subst x s = lexNFFor (a.subst x s) := by
  simp only [lexNFFor, Form.subst,
    show (700 : Nat) ≠ x by omega, show (701 : Nat) ≠ x by omega, show (702 : Nat) ≠ x by omega,
    show (703 : Nat) ≠ x by omega, show (704 : Nat) ≠ x by omega, show (705 : Nat) ≠ x by omega,
    show (706 : Nat) ≠ x by omega, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ x (Or.inl (by omega)), Term.subst]

theorem lexNFFor_freeVars (a : Term) (z : Nat) (hz : z ∈ (lexNFFor a).freeVars) : z ∈ a.vars := by
  simp only [lexNFFor, lexNFInner, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
  rcases hz with ⟨⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10, n6⟩, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩, n0⟩
  · exact hornDerivable_freeVars isCNFBody_valid _ z h1
  · rcases rawCanonWorm_freeVars _ _ z h2 with h | h; exact h; simp [Term.vars] at h; exact absurd h n0
  · have := isWord_freeVars _ z h3; simp [Term.vars] at this; exact absurd this n1
  · have := isWord_freeVars _ z h4; simp [Term.vars] at this; exact absurd this n2
  · rcases allGt_freeVars _ _ z h5 with h | h <;> simp [Term.vars] at h; exact absurd h n3; exact absurd h n2
  · rcases prevLe_freeVars _ _ z h6 with h | h <;> simp [Term.vars] at h; exact absurd h n1; exact absurd h n3
  · rcases app_freeVars _ _ _ z h7 with h | h | h
    · simp [Term.vars] at h; exact absurd h n2
    · rcases (pairT_vars (.var 703) .zero z).mp h with h | h; simp [Term.vars] at h; exact absurd h n3; simp [Term.vars] at h
    · simp [Term.vars] at h; exact absurd h n4
  · rcases app_freeVars _ _ _ z h8 with h | h | h <;> simp [Term.vars] at h
    · exact absurd h n1
    · exact absurd h n4
    · exact absurd h n5
  · rcases app_freeVars _ _ _ z h9 with h | h | h <;> simp [Term.vars] at h
    · exact absurd h n5
    · exact absurd h n6
    · exact absurd h n0
  · rcases domByStream_freeVars _ _ _ z h10 with h | h | h <;> simp [Term.vars] at h
    · exact absurd h n4
    · exact absurd h n4
    · exact absurd h n6

/-- Instantiate `lexNFFor a` at any `TermBelow 700` arguments `M, p, h, c, B, pB, r`. -/
theorem lexNFFor_inst {Γ : List Form} {a M p h c B pB r : Term}
    (ha : TermBelow 700 a) (hM : TermBelow 700 M) (hp : TermBelow 700 p) (hh : TermBelow 700 h)
    (hc : TermBelow 700 c) (hB : TermBelow 700 B) (hpB : TermBelow 700 pB) (hr : TermBelow 700 r)
    (hAll : Prov Γ (lexNFFor a)) : Prov Γ (lexNFInner a M p h c B pB r) := by
  have hS : ∀ {k : Nat} {t : Term} {F : Form}, ValidIndBound F → TermBelow 700 t → Prov Γ (.all k F) → Prov Γ (F.subst k t) :=
    fun {_ t _} hV ht hA => allE _ t _ (validIndBound_safe_below hV ht) hA
  have h1 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))))) hM hAll
  simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
    show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst, term_subst_of_not_free a 700 _ (termBelow_not_mem ha (by omega))] at h1
  have h2 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))))) hp h1
  simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
    show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 701 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 701 _ (termBelow_not_mem hM (by omega))] at h2
  have h3 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))) hh h2
  simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
    show (706 : Nat) ≠ 702 by decide, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 702 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 702 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 702 _ (termBelow_not_mem hp (by omega))] at h3
  have h4 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))) hc h3
  simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 703 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 703 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 703 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 703 _ (termBelow_not_mem hh (by omega))] at h4
  have h5 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))) hB h4
  simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 704 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 704 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 704 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 704 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 704 _ (termBelow_not_mem hc (by omega))] at h5
  have h6 := hS (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))) hpB h5
  simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 705 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 705 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 705 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 705 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 705 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 705 _ (termBelow_not_mem hB (by omega))] at h6
  have h7 := hS (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)) hr h6
  simpa only [Form.subst, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 706 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 706 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 706 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 706 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 706 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 706 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free pB 706 _ (termBelow_not_mem hpB (by omega))] using h7

/-- Instantiate `lexNFFor a` when arguments are arbitrary `TermBelow 800` terms (via bouncing `700..706` to `910..916`). -/
theorem lexNFFor_inst800 {Γ : List Form} {a M p h c B pB r : Term}
    (ha : TermBelow 800 a) (hM : TermBelow 800 M) (hp : TermBelow 800 p) (hh : TermBelow 800 h)
    (hc : TermBelow 800 c) (hB : TermBelow 800 B) (hpB : TermBelow 800 pB) (hr : TermBelow 800 r)
    (hCl : Derives (.all 0 (lexNFFor (.var 0)))) : Prov Γ (lexNFInner a M p h c B pB r) := by
  have hCl7 : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
      (lexNFInner (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917)))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _)
      (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) (allI 917 (freshInCtx_nil _) ?_)))))))
    have hO : ∀ {k v : Nat} {F : Form}, ValidIndBound F → 906 ≤ v → Prov [] (.all k F) → Prov [] (F.subst k (.var v)) :=
      fun {_ v _} hV hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm; rcases hV _ hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hA
    have h0 := hO (lexNFFor_validIndBound _) (v := 910) (by omega) hCl
    rw [lexNFFor_subst _ 0 (by omega)] at h0
    simp only [Term.subst, ↓reduceIte] at h0
    have h1 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))))) (v := 911) (by omega) h0
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 700 by decide] at h1
    have h2 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))))) (v := 912) (by omega) h1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide, show (911 : Nat) ≠ 701 by decide] at h2
    have h3 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))) (v := 913) (by omega) h2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide, show (912 : Nat) ≠ 702 by decide] at h3
    have h4 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))) (v := 914) (by omega) h3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide, show (913 : Nat) ≠ 703 by decide] at h4
    have h5 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))) (v := 915) (by omega) h4
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide, show (914 : Nat) ≠ 704 by decide] at h5
    have h6 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))) (v := 916) (by omega) h5
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide, show (915 : Nat) ≠ 705 by decide] at h6
    have h7 := hO (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)) (v := 917) (by omega) h6
    simpa only [lexNFInner_subst _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide, show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide, show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide, show (916 : Nat) ≠ 706 by decide] using h7
  have hB8 : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 800 918 (lexNFInner t0 t1 t2 t3 t4 t5 t6 t7) :=
    fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (lexNFInner_boundIn _ _ _ _ _ _ _ _)
  have e0 := allE_below (lo := 800) (hi := 918) 910 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))))))) ha (ofDerives (Γ := Γ) hCl7)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have e1 := allE_below (lo := 800) (hi := 918) 911 M _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))))))) hM e0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 918) 912 p _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))))) hp e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 912 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 912 _ (termBelow_not_mem hM (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 918) 913 h _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))))) hh e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide,
    show (917 : Nat) ≠ 913 by decide, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 913 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 913 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 913 _ (termBelow_not_mem hp (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 918) 914 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))) hc e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 914 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 914 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 914 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 914 _ (termBelow_not_mem hh (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 918) 915 B _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))) hB e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 915 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 915 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 915 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 915 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 915 _ (termBelow_not_mem hc (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 918) 916 pB _
    (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)) hpB e5
  simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 916 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 916 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 916 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 916 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 916 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 916 _ (termBelow_not_mem hB (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 918) 917 r _ (hB8 _ _ _ _ _ _ _ _) hr e6
  simpa only [lexNFInner_subst _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a 917 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 917 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 917 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 917 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 917 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 917 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free pB 917 _ (termBelow_not_mem hpB (by omega))] using e7

/-- If `IsWord u`, `IsWord w`, and `App u v w`, then `IsWord v`. -/
theorem app_isWord_right {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWw : Prov Γ (IsWord w)) (hAp : Prov Γ (App u v w)) :
    Prov Γ (IsWord v) := by
  let F (u' v' w' : Term) : Form := .imp (IsWord w') (.imp (App u' v' w') (IsWord v'))
  have hR := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _)))
    (fun _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3
      · exact Or.inr (Or.inr (isWord_freeVars _ z h1))
      · rcases app_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (isWord_freeVars _ z h3)))
    (fun _ _ _ x hx _ => by
      have hx9 : x < 900 ∨ 906 ≤ x := by omega
      simp only [F, Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9])
    (by
      refine impI (impI ?_)
      haveP hvEq := app_elim_nil (tbv 710) (tbv 711) assumeHead
      exact isWord_congr (to900v 711) (to900v 710) hvEq (weakHead assumeHead))
    (by
      refine impI (impI ?_)
      have hFr : FreshInCtx 620 [App (consT (.var 702) (.var 703)) (.var 710) (.var 711), IsWord (.var 711),
          .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] :=
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_imp (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (isWord_not_free (by simp [Term.vars]))))))))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
      refine exE 620 hFr (isWord_not_free (by simp [Term.vars]))
        (app_elim_cons 620 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
      haveP hW620 := isWord_tail_of_cons (tbv 702) (tbv 620)
        (isWord_congr (to900v 711) (to900 (termBelow_consT (tbv 702) (tbv 620))) (andEL assumeHead) (weakHead (weakHead assumeHead)))
      haveP hIH1 := allE 710 (.var 710) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm
        change 710 ∈ 711 :: boundVars (F (.var 703) (.var 710) (.var 711)) at hy
        simp only [List.mem_cons] at hy
        rcases hy with h | h; omega
        have hBi : AllBoundIn 800 906 (F (.var 703) (.var 710) (.var 711)) :=
          allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _))
        have := hBi 710 h; omega) (weakHead (weakHead (weakHead assumeHead)))
      rw [form_subst_self] at hIH1
      haveP hIH := allE 711 (.var 620) _ (safe_of_boundIn_below
        (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (isWord_boundIn _))) (tbv 620)) hIH1
      simp only [F, Form.subst, isWord_subst _ 711 (Or.inl (by decide)), app_subst _ _ _ 711 (Or.inl (by decide)), Term.subst,
        ↓reduceIte, show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at hIH
      exact impE (impE hIH hW620) (andER assumeHead))
    hu hv hw hWu
  exact impE (impE hR hWw) hAp

/-- Instantiate `lexNFFor a` (`TermBelow 700 a`) at ANY `TermBelow 800` arguments `M, p, h, c, B, pB, r`
    by bouncing `700..706` through `911..917`! -/
theorem lexNFFor_inst_ctx {Γ : List Form} {a M p h c B pB r : Term}
    (ha : TermBelow 700 a) (hM : TermBelow 800 M) (hp : TermBelow 800 p) (hh : TermBelow 800 h)
    (hc : TermBelow 800 c) (hB : TermBelow 800 B) (hpB : TermBelow 800 pB) (hr : TermBelow 800 r)
    (hAll : Prov Γ (lexNFFor a)) : Prov Γ (lexNFInner a M p h c B pB r) := by
  have hRen : Prov [] (.all 910 (.imp (lexNFFor (.var 910))
      (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
        (lexNFInner (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917))))))))))) := by
    refine allI 910 (freshInCtx_nil _) (impI (allI 911 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 912 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 913 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 914 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 915 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 916 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 917 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _)) ?_))))))))
    have hO : ∀ {k v : Nat} {F : Form}, ValidIndBound F → 906 ≤ v → Prov [lexNFFor (.var 910)] (.all k F) → Prov [lexNFFor (.var 910)] (F.subst k (.var v)) :=
      fun {_ v _} hV hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm; rcases hV _ hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hA
    have h1 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))))) (v := 911) (by omega) assumeHead
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 700 by decide] at h1
    have h2 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))))) (v := 912) (by omega) h1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide, show (911 : Nat) ≠ 701 by decide] at h2
    have h3 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))))) (v := 913) (by omega) h2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide, show (912 : Nat) ≠ 702 by decide] at h3
    have h4 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))))) (v := 914) (by omega) h3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide, show (913 : Nat) ≠ 703 by decide] at h4
    have h5 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)))) (v := 915) (by omega) h4
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide, show (914 : Nat) ≠ 704 by decide] at h5
    have h6 := hO (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _))) (v := 916) (by omega) h5
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte,
      lexNFInner_subst _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide, show (915 : Nat) ≠ 705 by decide] at h6
    have h7 := hO (validIndBound_of_boundIn (lexNFInner_boundIn _ _ _ _ _ _ _ _)) (v := 917) (by omega) h6
    simpa only [lexNFInner_subst _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide, show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide, show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide, show (916 : Nat) ≠ 706 by decide] using h7
  have hB8 : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 800 918 (lexNFInner t0 t1 t2 t3 t4 t5 t6 t7) :=
    fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (lexNFInner_boundIn _ _ _ _ _ _ _ _)
  have hB7 : AllBoundIn 700 918 (.imp (lexNFFor (.var 910))
      (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
        (lexNFInner (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917)))))))))) :=
    allBoundIn_imp (fun y hy => by rcases lexNFFor_validIndBound (.var 910) y hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))))))))
  have e0 := allE_below (lo := 700) (hi := 918) 910 a _ hB7 ha (ofDerives (Γ := Γ) hRen)
  have hLex910 : (lexNFFor (.var 910)).subst 910 a = lexNFFor a := by
    simp only [lexNFFor, Form.subst, show (700 : Nat) ≠ 910 by decide, show (701 : Nat) ≠ 910 by decide, show (702 : Nat) ≠ 910 by decide,
      show (703 : Nat) ≠ 910 by decide, show (704 : Nat) ≠ 910 by decide, show (705 : Nat) ≠ 910 by decide, show (706 : Nat) ≠ 910 by decide,
      ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst]
  simp only [Form.subst, hLex910, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have ha8 : TermBelow 800 a := fun z hz => by have := ha z hz; omega
  have e1 := allE_below (lo := 800) (hi := 918) 911 M _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))))))) hM (impE e0 hAll)
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free a 911 _ (termBelow_not_mem ha8 (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 918) 912 p _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))))) hp e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 912 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 912 _ (termBelow_not_mem hM (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 918) 913 h _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))))) hh e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide,
    show (917 : Nat) ≠ 913 by decide, ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 913 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 913 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 913 _ (termBelow_not_mem hp (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 918) 914 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)))) hc e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 914 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 914 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 914 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 914 _ (termBelow_not_mem hh (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 918) 915 B _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _))) hB e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 915 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 915 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 915 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 915 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 915 _ (termBelow_not_mem hc (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 918) 916 pB _
    (allBoundIn_all (by omega) (by omega) (hB8 _ _ _ _ _ _ _ _)) hpB e5
  simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, ↓reduceIte,
    lexNFInner_subst _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 916 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 916 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 916 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 916 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 916 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 916 _ (termBelow_not_mem hB (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 918) 917 r _ (hB8 _ _ _ _ _ _ _ _) hr e6
  simpa only [lexNFInner_subst _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a 917 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free M 917 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free p 917 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free h 917 _ (termBelow_not_mem hh (by omega)),
    term_subst_of_not_free c 917 _ (termBelow_not_mem hc (by omega)), term_subst_of_not_free B 917 _ (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free pB 917 _ (termBelow_not_mem hpB (by omega))] using e7

/-- Shared `IncrWorm` stripping & lifting step for `lexNF_rawCanonWorm`:
    given `lexNFFor e` (the IH on `e`) and a cut `ue = p ++ (h ++ [c]) ++ ru` where `IncrWorm we ue`,
    deduces `DomByStream B B ru` with zero freshness obligations on the caller! -/
theorem lexNF_lift_incr {Γ : List Form} {e we ue p h c B pB ru : Term}
    (he : TermBelow 700 e) (hwe : TermBelow 800 we) (hue : TermBelow 800 ue)
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (hc : TermBelow 800 c)
    (hB : TermBelow 800 B) (hpB : TermBelow 800 pB) (hru : TermBelow 800 ru)
    (hIHe : Prov Γ (lexNFFor e))
    (hCe : Prov Γ (IsCNF e)) (hRe : Prov Γ (RawCanonWorm e we)) (hInc : Prov Γ (IncrWorm we ue))
    (hWp : Prov Γ (IsWord p)) (hWh : Prov Γ (IsWord h)) (hWru : Prov Γ (IsWord ru))
    (hGch : Prov Γ (AllGt c h)) (hPrev : Prov Γ (PrevLe p c))
    (hApB : Prov Γ (App h (consT c .zero) B)) (hApPB : Prov Γ (App p B pB)) (hApU : Prov Γ (App pB ru ue)) :
    Prov Γ (DomByStream B B ru) := by
  let body (e_ we_ ue_ p_ h_ c_ B_ pB_ ru_ : Term) : Form :=
    .imp (IsCNF e_) (.imp (RawCanonWorm e_ we_) (.imp (IncrWorm we_ ue_)
    (.imp (IsWord p_) (.imp (IsWord h_) (.imp (IsWord ru_)
    (.imp (AllGt c_ h_) (.imp (PrevLe p_ c_)
    (.imp (App h_ (consT c_ .zero) B_) (.imp (App p_ B_ pB_) (.imp (App pB_ ru_ ue_)
      (DomByStream B_ B_ ru_)))))))))))
  have hBodyB : ∀ e_ we_ ue_ p_ h_ c_ B_ pB_ ru_, AllBoundIn 800 906 (body e_ we_ ue_ p_ h_ c_ B_ pB_ ru_) :=
    fun _ _ _ _ _ _ _ _ _ =>
      allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (incrWorm_boundIn _ _)
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (prevLe_boundIn _ _)
      (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _)
        (domByStream_boundIn _ _ _)))))))))))
  have hBodySub : ∀ e_ we_ ue_ p_ h_ c_ B_ pB_ ru_ v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (body e_ we_ ue_ p_ h_ c_ B_ pB_ ru_).subst v s =
        body (e_.subst v s) (we_.subst v s) (ue_.subst v s) (p_.subst v s) (h_.subst v s) (c_.subst v s)
          (B_.subst v s) (pB_.subst v s) (ru_.subst v s) := fun _ _ _ _ _ _ _ _ _ v hv _ => by
    have hv9 : v < 900 ∨ 906 ≤ v := by omega
    simp only [body, Form.subst, isCNF_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, incrWorm_subst _ _ v hv9,
      isWord_subst _ v hv9, allGt_subst _ _ v hv9, prevLe_subst _ _ v hv, app_subst _ _ _ v hv9,
      domByStream_subst _ _ _ v hv9, consT_subst, Term.subst]
  have hCl600 : Prov [] (.all 600 (.imp (lexNFFor (.var 600))
      (.all 601 (.all 602 (.all 603 (.all 604 (.all 605 (.all 606 (.all 607 (.all 608
        (body (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 608)))))))))))) := by
    refine allI 600 (freshInCtx_nil _) (impI (allI 601 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 602 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 603 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 604 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 605 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 606 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 607 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 608 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))))))))))
    let Δ0 := [App (.var 607) (.var 608) (.var 602), App (.var 603) (.var 606) (.var 607),
      App (.var 604) (consT (.var 605) .zero) (.var 606), PrevLe (.var 603) (.var 605),
      AllGt (.var 605) (.var 604), IsWord (.var 608), IsWord (.var 604), IsWord (.var 603),
      IncrWorm (.var 601) (.var 602), RawCanonWorm (.var 600) (.var 601), IsCNF (.var 600), lexNFFor (.var 600)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 18) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this; omega) (freshInCtx_nil _))))))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 18) ∨ z = 820 → z ∉ (DomByStream (.var 606) (.var 606) (.var 608)).freeVars := fun z hz =>
      domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    haveP hWwe : IsWord (.var 601) := rawCanonWorm_isWord (tbv 600) (tbv 601)
      (isCNF_to_raw (tbv 600) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    haveP hGue : AllGt .zero (.var 602) := incrWorm_allGt0 (tbv 601) (tbv 602) hWwe
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hWB : IsWord (.var 606) := app_isWord (tbv 604) (termBelow_consT (tbv 605) tb0) (tbv 606)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (isWord_cons (tbv 605) tb0 isWord_nil) (weakHead (weakHead assumeHead))
    haveP hWpB : IsWord (.var 607) := app_isWord (tbv 603) (tbv 606) (tbv 607)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hWB (weakHead assumeHead)
    haveP hGpB_ru := allGt_app_inv tb0 (tbv 607) (tbv 608) (tbv 602) hWpB assumeHead hGue
    haveP hGp_B := allGt_app_inv tb0 (tbv 603) (tbv 606) (tbv 607)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead assumeHead) (andEL hGpB_ru)
    haveP hGh_c := allGt_app_inv tb0 (tbv 604) (termBelow_consT (tbv 605) tb0) (tbv 606)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead assumeHead)) (andER hGp_B)
    haveP h0ltc := andEL (allGt_elim_cons tb0 (tbv 605) tb0 (andER hGh_c))
    refine orE (zero_or_ex_succ (.var 605) (tbv 605)) (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (weakHead h0ltc)))) ?_
    refine exE_as 820 10 assumeHead (allBoundIn_eq _ _ _ _) (by decide)
      (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr0 820 (Or.inr rfl))) (hGNF 820 (Or.inr rfl))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))) (hFr0 10 (Or.inl (by omega))))
      (hGNF 10 (Or.inl (by omega))) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hCeq : Form.eq (.var 605) (.succ (.var 10)) := by
      simpa only [Form.subst, Term.subst, show (605 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
    let Δ1 := (Form.eq (.var 605) (.succ (.var 820))).subst 820 (.var 10) :: Form.ex 820 (.eq (.var 605) (.succ (.var 820))) :: Δ0
    have hFr1 : ∀ z, 11 ≤ z → z ≤ 18 → FreshInCtx z Δ1 := fun z _ _ =>
      freshInCtx_cons (by simp only [Form.subst, Term.subst, show (605 : Nat) ≠ 820 by decide, ↓reduceIte]
                          exact not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr0 z (Or.inl (by omega))))
    -- 11 = p', 12 = h', 13 = ru'
    refine exE 11 (hFr1 11 (by omega) (by omega)) (hGNF 11 (Or.inl (by omega)))
      (incrWorm_of_allGt0 11 (by decide) (tbv 603) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (andEL (weakHead (weakHead hGp_B)))) ?_
    let Δ2 := Form.and (IsWord (.var 11)) (IncrWorm (.var 11) (.var 603)) :: Δ1
    have hFr2 : ∀ z, 12 ≤ z → z ≤ 18 → FreshInCtx z Δ2 := fun z _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (hFr1 z (by omega) (by omega))
    refine exE 12 (hFr2 12 (by omega) (by omega)) (hGNF 12 (Or.inl (by omega)))
      (incrWorm_of_allGt0 12 (by decide) (tbv 604) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (andEL (weakHead (weakHead (weakHead hGh_c))))) ?_
    let Δ3 := Form.and (IsWord (.var 12)) (IncrWorm (.var 12) (.var 604)) :: Δ2
    have hFr3 : ∀ z, 13 ≤ z → z ≤ 18 → FreshInCtx z Δ3 := fun z _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (hFr2 z (by omega) (by omega))
    refine exE 13 (hFr3 13 (by omega) (by omega)) (hGNF 13 (Or.inl (by omega)))
      (incrWorm_of_allGt0 13 (by decide) (tbv 608) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (andER (weakHead (weakHead (weakHead (weakHead hGpB_ru)))))) ?_
    let Δ4 := Form.and (IsWord (.var 13)) (IncrWorm (.var 13) (.var 608)) :: Δ3
    have hFr4 : ∀ z, 14 ≤ z → z ≤ 18 → FreshInCtx z Δ4 := fun z _ _ =>
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (hFr3 z (by omega) (by omega))
    -- 14 = B' = h' ++ [c'], 15 = pB' = p' ++ B', 16 = we2 = pB' ++ ru'
    refine exE 14 (hFr4 14 (by omega) (by omega)) (hGNF 14 (Or.inl (by omega)))
      (app_total 14 (by decide) (tbv 12) (termBelow_consT (tbv 10) tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (andEL (weakHead assumeHead))) ?_
    let Δ5 := App (.var 12) (consT (.var 10) .zero) (.var 14) :: Δ4
    have hFr5 : ∀ z, 15 ≤ z → z ≤ 18 → FreshInCtx z Δ5 := fun z _ _ =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (hFr4 z (by omega) (by omega))
    refine exE 15 (hFr5 15 (by omega) (by omega)) (hGNF 15 (Or.inl (by omega)))
      (app_total 15 (by decide) (tbv 11) (tbv 14) (by simp [Term.vars]) (by simp [Term.vars]) (andEL (weakHead (weakHead (weakHead assumeHead))))) ?_
    let Δ6 := App (.var 11) (.var 14) (.var 15) :: Δ5
    have hFr6 : ∀ z, 16 ≤ z → z ≤ 18 → FreshInCtx z Δ6 := fun z _ _ =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr5 z (by omega) (by omega))
    haveP hW14 : IsWord (.var 14) := app_isWord (tbv 12) (termBelow_consT (tbv 10) tb0) (tbv 14)
      (andEL (weakHead (weakHead (weakHead assumeHead)))) (isWord_cons (tbv 10) tb0 isWord_nil) (weakHead assumeHead)
    haveP hW15 : IsWord (.var 15) := app_isWord (tbv 11) (tbv 14) (tbv 15)
      (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) hW14 assumeHead
    refine exE 16 (hFr6 16 (by omega) (by omega)) (hGNF 16 (Or.inl (by omega)))
      (app_total 16 (by decide) (tbv 15) (tbv 13) (by simp [Term.vars]) (by simp [Term.vars]) hW15) ?_
    haveP hW16 : IsWord (.var 16) := app_isWord (tbv 15) (tbv 13) (tbv 16) (weakHead hW15) (andEL (weakHead (weakHead (weakHead assumeHead)))) assumeHead
    haveP hCeq' := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCeq)))))
    haveP hIncB := incrWorm_app_intro (tbv 12) (termBelow_consT (tbv 10) tb0) (tbv 14) (tbv 604) (termBelow_consT (tbv 605) tb0) (tbv 606)
      (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead))
      (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (incrWorm_congr (to900 (termBelow_consT (tbv 10) tb0)) (to900 (termBelow_consT (termBelow_succ (tbv 10)) tb0))
        (to900 (termBelow_consT (tbv 10) tb0)) (to900 (termBelow_consT (tbv 605) tb0)) (eqRefl _) (cons_congr (eqSymm hCeq') (eqRefl _)) (incrWorm_cons (tbv 10) tb0 tb0 incrWorm_nil))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
    haveP hIncPB := incrWorm_app_intro (tbv 11) (tbv 14) (tbv 15) (tbv 603) (tbv 606) (tbv 607)
      (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead assumeHead)
      (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hIncB
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    haveP hInc16 := incrWorm_app_intro (tbv 15) (tbv 13) (tbv 16) (tbv 607) (tbv 608) (tbv 602)
      (weakHead hW15) assumeHead hIncPB (andER (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hEqWe := incrWorm_inj (tbv 16) (tbv 601) (tbv 602) hW16
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWwe)))))))) hInc16
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))))
    haveP hApWe := app_congr (to900v 15) (to900v 13) (to900v 16) (to900v 15) (to900v 13) (to900v 601) (eqRefl _) (eqRefl _) hEqWe assumeHead
    haveP hG10 := incrWorm_allGt_inv (tbv 10) (tbv 12) (tbv 604) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (allGt_congr (to900v 605) (to900v 604) (to900 (termBelow_succ (tbv 10))) (to900v 604) hCeq' (eqRefl _)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
    haveP hPrev11 := prevLe_of_incr (tbv 11) (tbv 603) (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (prevLe_congr (tbv 603) (tbv 605) (tbv 603) (termBelow_succ (tbv 10)) (eqRefl _) hCeq'
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
    haveP hIH := lexNFFor_inst_ctx (tbv7 600) (tbv 601) (tbv 11) (tbv 12) (tbv 10) (tbv 14) (tbv 15) (tbv 13)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))))))
    haveP hDom' := impE (impE (impE (impE (impE (impE (impE (impE (impE hIH
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))))))
      (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      hG10) hPrev11) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) hApWe
    exact incrWorm_domByStream (tbv 13) (tbv 14) (tbv 14) (tbv 606) (tbv 606) (tbv 608)
      (andEL (weakHead (weakHead (weakHead assumeHead)))) (weakHead hW14) (weakHead hW14) hDom' hIncB hIncB (andER (weakHead (weakHead (weakHead assumeHead))))
  -- Bounce 600..608 to 910..918 and instantiate!
  have hCl910 : Prov [] (.all 910 (.imp (lexNFFor (.var 910))
      (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917 (.all 918
        (body (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917) (.var 918)))))))))))) := by
    refine allI 910 (freshInCtx_nil _) (impI (allI 911 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 912 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 913 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 914 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 915 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 916 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 917 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _))
      (allI 918 (freshInCtx_cons (fun hm => by have := lexNFFor_freeVars _ _ hm; simp [Term.vars] at this) (freshInCtx_nil _)) ?_)))))))))
    have hO : ∀ {k v : Nat} {F : Form}, AllBoundIn 600 906 F → 906 ≤ v → Prov [lexNFFor (.var 910)] (.all k F) → Prov [lexNFFor (.var 910)] (F.subst k (.var v)) :=
      fun {_ v _} hB hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hB _ hy; omega) hA
    have hLex600 : (lexNFFor (.var 600)).subst 600 (.var 910) = lexNFFor (.var 910) := by
      rw [lexNFFor_subst _ 600 (by omega)]; simp [Term.subst]
    have hB0 : AllBoundIn 600 906 (.imp (lexNFFor (.var 600))
        (.all 601 (.all 602 (.all 603 (.all 604 (.all 605 (.all 606 (.all 607 (.all 608
          (body (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 608))))))))))) :=
      allBoundIn_imp (fun y hy => by rcases lexNFFor_validIndBound (.var 600) y hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))))))
    have h0 := hO hB0 (v := 910) (by omega) (ofDerives hCl600)
    simp only [Form.subst, hLex600, show (601 : Nat) ≠ 600 by decide, show (602 : Nat) ≠ 600 by decide, show (603 : Nat) ≠ 600 by decide,
      show (604 : Nat) ≠ 600 by decide, show (605 : Nat) ≠ 600 by decide, show (606 : Nat) ≠ 600 by decide,
      show (607 : Nat) ≠ 600 by decide, show (608 : Nat) ≠ 600 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 600 (Or.inl (by decide)), Term.subst] at h0
    have h1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))))) (v := 911) (by omega) (impE h0 assumeHead)
    simp only [Form.subst, show (602 : Nat) ≠ 601 by decide, show (603 : Nat) ≠ 601 by decide, show (604 : Nat) ≠ 601 by decide,
      show (605 : Nat) ≠ 601 by decide, show (606 : Nat) ≠ 601 by decide, show (607 : Nat) ≠ 601 by decide, show (608 : Nat) ≠ 601 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 601 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 601 by decide] at h1
    have h2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))))) (v := 912) (by omega) h1
    simp only [Form.subst, show (603 : Nat) ≠ 602 by decide, show (604 : Nat) ≠ 602 by decide, show (605 : Nat) ≠ 602 by decide,
      show (606 : Nat) ≠ 602 by decide, show (607 : Nat) ≠ 602 by decide, show (608 : Nat) ≠ 602 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 602 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 602 by decide, show (911 : Nat) ≠ 602 by decide] at h2
    have h3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))) (v := 913) (by omega) h2
    simp only [Form.subst, show (604 : Nat) ≠ 603 by decide, show (605 : Nat) ≠ 603 by decide, show (606 : Nat) ≠ 603 by decide,
      show (607 : Nat) ≠ 603 by decide, show (608 : Nat) ≠ 603 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 603 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 603 by decide, show (911 : Nat) ≠ 603 by decide, show (912 : Nat) ≠ 603 by decide] at h3
    have h4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))) (v := 914) (by omega) h3
    simp only [Form.subst, show (605 : Nat) ≠ 604 by decide, show (606 : Nat) ≠ 604 by decide, show (607 : Nat) ≠ 604 by decide,
      show (608 : Nat) ≠ 604 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 604 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 604 by decide, show (911 : Nat) ≠ 604 by decide, show (912 : Nat) ≠ 604 by decide, show (913 : Nat) ≠ 604 by decide] at h4
    have h5 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))) (v := 915) (by omega) h4
    simp only [Form.subst, show (606 : Nat) ≠ 605 by decide, show (607 : Nat) ≠ 605 by decide, show (608 : Nat) ≠ 605 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 605 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 605 by decide, show (911 : Nat) ≠ 605 by decide, show (912 : Nat) ≠ 605 by decide, show (913 : Nat) ≠ 605 by decide, show (914 : Nat) ≠ 605 by decide] at h5
    have h6 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))) (v := 916) (by omega) h5
    simp only [Form.subst, show (607 : Nat) ≠ 606 by decide, show (608 : Nat) ≠ 606 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 606 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 606 by decide, show (911 : Nat) ≠ 606 by decide, show (912 : Nat) ≠ 606 by decide, show (913 : Nat) ≠ 606 by decide, show (914 : Nat) ≠ 606 by decide, show (915 : Nat) ≠ 606 by decide] at h6
    have h7 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))) (v := 917) (by omega) h6
    simp only [Form.subst, show (608 : Nat) ≠ 607 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 607 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 607 by decide, show (911 : Nat) ≠ 607 by decide, show (912 : Nat) ≠ 607 by decide, show (913 : Nat) ≠ 607 by decide, show (914 : Nat) ≠ 607 by decide, show (915 : Nat) ≠ 607 by decide, show (916 : Nat) ≠ 607 by decide] at h7
    have h8 := hO (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)) (v := 918) (by omega) h7
    simpa only [hBodySub _ _ _ _ _ _ _ _ _ 608 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 608 by decide, show (911 : Nat) ≠ 608 by decide, show (912 : Nat) ≠ 608 by decide, show (913 : Nat) ≠ 608 by decide,
      show (914 : Nat) ≠ 608 by decide, show (915 : Nat) ≠ 608 by decide, show (916 : Nat) ≠ 608 by decide, show (917 : Nat) ≠ 608 by decide] using h8
  have hB9 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8, AllBoundIn 800 919 (body t0 t1 t2 t3 t4 t5 t6 t7 t8) :=
    fun _ _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)
  have hB7 : AllBoundIn 700 919 (.imp (lexNFFor (.var 910))
      (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917 (.all 918
        (body (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917) (.var 918))))))))))) :=
    allBoundIn_imp (fun y hy => by rcases lexNFFor_validIndBound (.var 910) y hy with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))))))))
  have e0 := allE_below (lo := 700) (hi := 919) 910 e _ hB7 he (ofDerives (Γ := Γ) hCl910)
  have hLex910 : (lexNFFor (.var 910)).subst 910 e = lexNFFor e := by
    simp only [lexNFFor, Form.subst, show (700 : Nat) ≠ 910 by decide, show (701 : Nat) ≠ 910 by decide, show (702 : Nat) ≠ 910 by decide,
      show (703 : Nat) ≠ 910 by decide, show (704 : Nat) ≠ 910 by decide, show (705 : Nat) ≠ 910 by decide, show (706 : Nat) ≠ 910 by decide,
      ↓reduceIte, lexNFInner_subst _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst]
  simp only [Form.subst, hLex910, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide,
    show (918 : Nat) ≠ 910 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have he8 : TermBelow 800 e := fun z hz => by have := he z hz; omega
  have e1 := allE_below (lo := 800) (hi := 919) 911 we _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))))))) hwe (impE e0 hIHe)
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, show (918 : Nat) ≠ 911 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free e 911 _ (termBelow_not_mem he8 (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 919) 912 ue _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))))) hue e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, show (918 : Nat) ≠ 912 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 912 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 912 _ (termBelow_not_mem hwe (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 919) 913 p _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))))) hp e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide,
    show (917 : Nat) ≠ 913 by decide, show (918 : Nat) ≠ 913 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 913 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 913 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 913 _ (termBelow_not_mem hue (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 919) 914 h _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))) hh e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide,
    show (918 : Nat) ≠ 914 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 914 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 914 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 914 _ (termBelow_not_mem hue (by omega)), term_subst_of_not_free p 914 _ (termBelow_not_mem hp (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 919) 915 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))) hc e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, show (918 : Nat) ≠ 915 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 915 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 915 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 915 _ (termBelow_not_mem hue (by omega)), term_subst_of_not_free p 915 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free h 915 _ (termBelow_not_mem hh (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 919) 916 B _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))) hB e5
  simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, show (918 : Nat) ≠ 916 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 916 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 916 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 916 _ (termBelow_not_mem hue (by omega)), term_subst_of_not_free p 916 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free h 916 _ (termBelow_not_mem hh (by omega)), term_subst_of_not_free c 916 _ (termBelow_not_mem hc (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 919) 917 pB _
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)) hpB e6
  simp only [Form.subst, show (918 : Nat) ≠ 917 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 917 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 917 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 917 _ (termBelow_not_mem hue (by omega)), term_subst_of_not_free p 917 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free h 917 _ (termBelow_not_mem hh (by omega)), term_subst_of_not_free c 917 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free B 917 _ (termBelow_not_mem hB (by omega))] at e7
  have e8 := allE_below (lo := 800) (hi := 919) 918 ru _ (hB9 _ _ _ _ _ _ _ _ _) hru e7
  simp only [hBodySub _ _ _ _ _ _ _ _ _ 918 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free e 918 _ (termBelow_not_mem he8 (by omega)), term_subst_of_not_free we 918 _ (termBelow_not_mem hwe (by omega)),
    term_subst_of_not_free ue 918 _ (termBelow_not_mem hue (by omega)), term_subst_of_not_free p 918 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free h 918 _ (termBelow_not_mem hh (by omega)), term_subst_of_not_free c 918 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free B 918 _ (termBelow_not_mem hB (by omega)), term_subst_of_not_free pB 918 _ (termBelow_not_mem hpB (by omega))] at e8
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE e8 hCe) hRe) hInc) hWp) hWh) hWru) hGch) hPrev) hApB) hApPB) hApU

/-- Main `LexNF` theorem for canonical worms: for every CNF ordinal `a` with `RawCanonWorm a M`,
    every valid cut `M = p ++ B ++ r` where `B = h ++ [c]`, `AllGt c h`, and `PrevLe p c`
    satisfies `DomByStream B B r`. -/
theorem lexNF_rawCanonWorm {Γ : List Form} {a M p h c B pB r : Term}
    (ha : TermBelow 800 a) (hM : TermBelow 800 M) (hp : TermBelow 800 p) (hh : TermBelow 800 h)
    (hc : TermBelow 800 c) (hB : TermBelow 800 B) (hpB : TermBelow 800 pB) (hr : TermBelow 800 r)
    (hCa : Prov Γ (IsCNF a)) (hRa : Prov Γ (RawCanonWorm a M))
    (hWp : Prov Γ (IsWord p)) (hWh : Prov Γ (IsWord h))
    (hGch : Prov Γ (AllGt c h)) (hPrev : Prov Γ (PrevLe p c))
    (hApB : Prov Γ (App h (consT c .zero) B)) (hApPB : Prov Γ (App p B pB)) (hApM : Prov Γ (App pB r M)) :
    Prov Γ (DomByStream B B r) := by
  let F : Form := lexNFFor (.var 0)
  have hFB : ValidIndBound F := lexNFFor_validIndBound (.var 0)
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    have := lexNFFor_freeVars (.var 0) u hu; simpa [Term.vars] using this
  have hFSub : ∀ s, F.subst 0 s = lexNFFor s := fun s => by
    simp only [F, lexNFFor_subst _ 0 (by omega), Term.subst, ↓reduceIte]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB ?_
    refine allI 700 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 705 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 706 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _)) (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))))
    -- Context Δ0 (0..9):
    -- 0: App 705 706 700, 1: App 701 704 705, 2: App 702 [703] 704,
    -- 3: PrevLe 701 703, 4: AllGt 703 702, 5: IsWord 702, 6: IsWord 701,
    -- 7: RawCanonWorm 0 700, 8: IsCNF 0, 9: IH
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [App (.var 705) (.var 706) (.var 700), App (.var 701) (.var 704) (.var 705),
      App (.var 702) (consT (.var 703) .zero) (.var 704), PrevLe (.var 701) (.var 703),
      AllGt (.var 703) (.var 702), IsWord (.var 702), IsWord (.var 701),
      RawCanonWorm (.var 0) (.var 700), IsCNF (.var 0), ih]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (freshInCtx_cons (prevLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _))))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (DomByStream (.var 704) (.var 704) (.var 706)).freeVars := fun z hz =>
      domByStream_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    haveP hWB : IsWord (.var 704) := app_isWord (tbv 702) (termBelow_consT (tbv 703) tb0) (tbv 704)
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (isWord_cons (tbv 703) tb0 isWord_nil) (weakHead (weakHead assumeHead))
    haveP hWpB : IsWord (.var 705) := app_isWord (tbv 701) (tbv 704) (tbv 705)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hWB (weakHead assumeHead)
    haveP hWM : IsWord (.var 700) := rawCanonWorm_isWord (tbv 0) (tbv 700)
      (isCNF_to_raw (tbv 0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    haveP hWr : IsWord (.var 706) := app_isWord_right (tbv 705) (tbv 706) (tbv 700) hWpB hWM assumeHead
    haveP hBne : Form.neg (.eq (.var 704) .zero) := negI (negE (cons_ne_zero (.var 703) .zero) (andER (app_eq_zero_inv (tbv 702) (termBelow_consT (tbv 703) tb0)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (app_congr (to900v 702) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 704) (to900v 702) (to900 (termBelow_consT (tbv 703) tb0)) (to900 tb0)
        (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))))))
    -- Case split on `0` (`IsRawE0 0`):
    refine isRawE0_cases 10 11 (tbv 0) (by omega) (by omega) (by omega)
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by rcases domByStream_freeVars _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (tbv 0) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) ?_ ?_
    · -- Case `0 = zeroO`: M = 0 -> pB = 0 -> B = 0, contradicting hBne!
      haveP hM0 := rawCanonWorm_elim_zero (tbv 700)
        (rawCanonWorm_congr (to900v 0) (to900v 700) (to900 tb0) (to900v 700) assumeHead (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      haveP hpB0 := andEL (app_eq_zero_inv (tbv 705) (tbv 706) (weakHead hWpB)
        (app_congr (to900v 705) (to900v 706) (to900v 700) (to900v 705) (to900v 706) (to900 tb0) (eqRefl _) (eqRefl _) hM0 (weakHead assumeHead)))
      haveP hB0 := andER (app_eq_zero_inv (tbv 701) (tbv 704) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (app_congr (to900v 701) (to900v 704) (to900v 705) (to900v 701) (to900v 704) (to900 tb0) (eqRefl _) (eqRefl _) hpB0 (weakHead (weakHead assumeHead))))
      exact botE (negE (weakHead hBne) hB0)
    · -- Case `0 = consO 10 11`:
      let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))) :: Δ0
      have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hCNF_c := isCNF_congr (tbv 0) (termBelow_consT (tbv 10) (tbv 11)) (andEL assumeHead)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      haveP hCNF_10_11 := isCNF_cons_inv (tbv 10) (tbv 11) hCNF_c
      haveP hRa_c := rawCanonWorm_congr (to900v 0) (to900v 700) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700)
        (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · -- Subcase `10 = zeroO`: M is AllZero -> c = 0, h = 0, B = [0], AllZero r -> domByStream_zero_allZero!
        haveP hZM := rawCanonWorm_cons0_allZero (tbv 11) (tbv 700)
          (isCNF_congr (termBelow_consT (tbv 10) (tbv 11)) (termBelow_consT tb0 (tbv 11)) (consO_congr assumeHead (eqRefl _)) (weakHead hCNF_c))
          (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT tb0 (tbv 11))) (to900v 700)
            (consO_congr assumeHead (eqRefl _)) (eqRefl _) (weakHead hRa_c))
        haveP hZpB_r := allZero_app_inv (tbv 705) (tbv 706) (tbv 700) (weakHead (weakHead hWpB)) (weakHead (weakHead assumeHead)) hZM
        haveP hZp_B := allZero_app_inv (tbv 701) (tbv 704) (tbv 705)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead assumeHead))) (andEL hZpB_r)
        haveP hZh_c := allZero_app_inv (tbv 702) (termBelow_consT (tbv 703) tb0) (tbv 704)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER hZp_B)
        haveP hc0 := andEL (allZero_elim_cons (tbv 703) tb0 (andER hZh_c))
        haveP hh0 := allZero_allGt0_eq_zero (tbv 702)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (andEL hZh_c) (allGt_congr (to900v 703) (to900v 702) (to900 tb0) (to900v 702) hc0 (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hB0 := app_elim_nil (termBelow_consT tb0 tb0) (tbv 704)
          (app_congr (to900v 702) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 704) (to900 tb0) (to900 (termBelow_consT tb0 tb0)) (to900v 704)
            hh0 (cons_congr hc0 (eqRefl _)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        exact domByStream_congr (to900 (termBelow_consT tb0 tb0)) (to900 (termBelow_consT tb0 tb0)) (to900v 706)
          (to900v 704) (to900v 704) (to900v 706) (eqSymm hB0) (eqSymm hB0) (eqRefl _)
          (domByStream_zero_allZero (tbv 706) (weakHead (weakHead hWr)) (andER hZpB_r))
      · -- Subcase `10 ≠ zeroO`: split on `11 = zeroO` vs `11 ≠ zeroO`!
        let Δ2 := Form.neg (.eq (.var 10) zeroO) :: Δ1
        have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr1 z hz)
        refine orE (em (.eq (.var 11) zeroO)) ?_ ?_
        · -- Subcase `10 ≠ 0, 11 = 0`: M = incr we -> lexNF_lift_incr with IH on 10 < 0!
          haveP hEx := rawCanonWorm_elim_omegaPow_pos (tbv 10) (tbv 700) (weakHead assumeHead)
            (rawCanonWorm_congr (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 700) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 700)
              (consO_congr (eqRefl _) assumeHead) (eqRefl _) (weakHead (weakHead hRa_c)))
          refine exE_as 820 12 hEx (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hFr2 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hFr2 12 (Or.inl (by omega)))) (hGNF 12 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
          haveP hW : Form.and (RawCanonWorm (.var 10) (.var 12)) (IncrWorm (.var 12) (.var 700)) := by
            simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)),
              Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 820 by decide] using assumeHead
          haveP hIH10 := useIH1 hFB (allFreeBelow_of_only0 hF0)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
            (a := .var 10) (tbv7 10) (ltRwR (.var 10) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (consO_head_lt (.var 10) (.var 11)))
          rw [hFSub (.var 10)] at hIH10
          exact lexNF_lift_incr (tbv7 10) (tbv 12) (tbv 700) (tbv 701) (tbv 702) (tbv 703) (tbv 704) (tbv 705) (tbv 706)
            hIH10 (andEL (weakHead (weakHead (weakHead hCNF_10_11)))) (andEL hW) (andER hW)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
            (weakHead (weakHead (weakHead (weakHead hWr))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
            (weakHead (weakHead (weakHead (weakHead assumeHead))))
        · -- Subcase `10 ≠ 0, 11 ≠ 0`: unpack we (12), ue (13), wt (14) with M = ue ++ 0 :: wt!
          let Δ3 := Form.neg (.eq (.var 11) zeroO) :: Δ2
          have hFr3 : ∀ z, (12 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
            freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr2 z hz)
          haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 10) (tbv 11) (tbv 700) (weakHead assumeHead) assumeHead (weakHead (weakHead hRa_c))
          refine exE3_820 12 13 14 hEx
            (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
            ⟨by omega, by omega, by omega⟩
            (hFr3 820 (Or.inr (by omega))) (hFr3 821 (Or.inr (by omega))) (hFr3 822 (Or.inr (by omega)))
            (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
            (hFr3 12 (Or.inl (by omega))) (hFr3 13 (Or.inl (by omega))) (hFr3 14 (Or.inl (by omega)))
            (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
          haveP hW : Form.and (RawCanonWorm (.var 10) (.var 12)) (.and (IncrWorm (.var 12) (.var 13)) (.and (RawCanonWorm (.var 11) (.var 14)) (App (.var 13) (consT .zero (.var 14)) (.var 700)))) := by
            simpa only [Form.and, Form.subst, consT_subst,
              rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
              incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
              app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
              show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
              show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
              show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
              show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
              show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
          let Δ4 := (((Form.and (RawCanonWorm (.var 10) (.var 820)) (.and (IncrWorm (.var 820) (.var 821)) (.and (RawCanonWorm (.var 11) (.var 822)) (App (.var 821) (consT .zero (.var 822)) (.var 700))))).subst 820 (.var 12)).subst 821 (.var 13)).subst 822 (.var 14) :: Δ3
          have hFr4 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
            freshInCtx_cons (by
              simp only [Form.and, Form.subst, consT_subst,
                rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
                incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
                app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                show (10 : Nat) ≠ 820 by decide, show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide,
                show (11 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 821 by decide, show (11 : Nat) ≠ 822 by decide,
                show (12 : Nat) ≠ 821 by decide, show (12 : Nat) ≠ 822 by decide, show (13 : Nat) ≠ 822 by decide,
                show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
                show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide]
              exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                    (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))))
              (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
          haveP hW12 := rawCanonWorm_isWord (tbv 10) (tbv 12) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead hCNF_10_11))))) (andEL hW)
          haveP hW13 := incrWorm_isWord (tbv 12) (tbv 13) hW12 (andEL (andER hW))
          haveP hG13 := incrWorm_allGt0 (tbv 12) (tbv 13) hW12 (andEL (andER hW))
          haveP hW14 := rawCanonWorm_isWord (tbv 11) (tbv 14) (isCNF_to_raw (tbv 11) (andER (weakHead (weakHead (weakHead hCNF_10_11))))) (andEL (andER (andER hW)))
          -- Split on `c = 0` vs `∃ c', c = succ c'` (`703`):
          refine orE (zero_or_ex_succ (.var 703) (tbv 703)) ?_ ?_
          · -- Subcase `c = 0`: form `15 = Br = B ++ r`, split `ue ++ 0::wt = p ++ Br`!
            let Δ5 := Form.eq (.var 703) .zero :: Δ4
            have hFr5 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
              freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFr4 z hz)
            refine exE 15 (hFr5 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
              (app_total 15 (by decide) (tbv 704) (tbv 706) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead hWB)))))) ?_
            haveP hApPBr := app_assoc_800 (tbv 701) (tbv 704) (tbv 706) (tbv 705) (tbv 15) (tbv 700)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead
            haveP hSpl := app_split_allGt0_prefix (tbv 701) (tbv 13) (tbv 14) (tbv 700) (tbv 15)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (weakHead (weakHead hW13)) (weakHead (weakHead hG13)) (andER (andER (andER (weakHead (weakHead hW))))) hApPBr
            let Δ6 := App (.var 704) (.var 706) (.var 15) :: Δ5
            have hFr6 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
              freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
            refine orE hSpl ?_ ?_
            · -- Branch 1: `p ++ ru = ue ∧ ru ++ 0::wt = Br` -> p = 0 -> h = ue ∧ r = wt -> domByStream_tail_of_le!
              refine exE_as 820 16 assumeHead
                (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
                (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr6 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))))
                  (hFr6 16 (Or.inl (by omega)))) (hGNF 16 (Or.inl (by omega)))
                (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
              haveP h16 : Form.and (IsWord (.var 16)) (.and (App (.var 701) (.var 16) (.var 13)) (App (.var 16) (consT .zero (.var 14)) (.var 15))) := by
                simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                  consT_subst, Term.subst, ↓reduceIte, show (701 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide,
                  show (14 : Nat) ≠ 820 by decide, show (15 : Nat) ≠ 820 by decide] using assumeHead
              haveP hGp := andEL (allGt_app_inv tb0 (tbv 701) (tbv 16) (tbv 13)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
                (andEL (andER h16)) (weakHead (weakHead (weakHead (weakHead hG13)))))
              haveP hp0 := prevLe_allGt0_zero (tbv 701) hGp
                (prevLe_congr (tbv 701) (tbv 703) (tbv 701) tb0 (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              haveP hEq16 := app_elim_nil (tbv 16) (tbv 13)
                (app_congr (to900v 701) (to900v 16) (to900v 13) (to900 tb0) (to900v 16) (to900v 13) hp0 (eqRefl _) (eqRefl _) (andEL (andER h16)))
              haveP hApUeBr := app_congr (to900v 16) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 15) (to900v 13) (to900 (termBelow_consT tb0 (tbv 14))) (to900v 15)
                (eqSymm hEq16) (eqRefl _) (eqRefl _) (andER (andER h16))
              haveP hApH0B := app_congr (to900v 702) (to900 (termBelow_consT (tbv 703) tb0)) (to900v 704) (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900v 704)
                (eqRefl _) (cons_congr (weakHead (weakHead (weakHead assumeHead))) (eqRefl _)) (eqRefl _)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
              haveP hApHBr := app_assoc_800 (tbv 702) (termBelow_consT tb0 tb0) (tbv 706) (tbv 704) (termBelow_consT tb0 (tbv 706)) (tbv 15)
                hApH0B (weakHead (weakHead assumeHead)) (app_cons tb0 tb0 (tbv 706) (tbv 706) (app_nil (tbv 706)))
              haveP hGh0 := allGt_congr (to900v 703) (to900v 702) (to900 tb0) (to900v 702) (weakHead (weakHead (weakHead assumeHead))) (eqRefl _)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              haveP hSep := allGt0_sep_unique (tbv 13) (tbv 702) (tbv 14) (tbv 706) (tbv 15)
                (weakHead (weakHead (weakHead (weakHead hW13))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
                (weakHead (weakHead (weakHead (weakHead hG13)))) hGh0 hApUeBr hApHBr
              haveP hApB0 := app_congr (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900v 704) (to900v 13) (to900 (termBelow_consT tb0 tb0)) (to900v 704)
                (eqSymm (andEL hSep)) (eqRefl _) (eqRefl _) hApH0B
              haveP hRwt := rawCanonWorm_congr (to900v 11) (to900v 14) (to900v 11) (to900v 706) (eqRefl _) (andER hSep)
                (andEL (andER (andER (weakHead (weakHead (weakHead (weakHead hW)))))))
              exact domByStream_tail_of_le (tbv 10) (tbv 11) (tbv 12) (tbv 13) (tbv 704) (tbv 706)
                (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_10_11))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_c)))))))
                (andEL (weakHead (weakHead (weakHead (weakHead hW)))))
                (andEL (andER (weakHead (weakHead (weakHead (weakHead hW)))))) hApB0 hRwt
            · -- Branch 2: `ue ++ 0::pv = p ∧ pv ++ Br = wt` -> IH on 11 < 0!
              refine exE_as 820 16 assumeHead
                (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
                (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr6 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
                  (hFr6 16 (Or.inl (by omega)))) (hGNF 16 (Or.inl (by omega)))
                (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                  (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
              haveP h16 : Form.and (IsWord (.var 16)) (.and (App (.var 13) (consT .zero (.var 16)) (.var 701)) (App (.var 16) (.var 15) (.var 14))) := by
                simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                  consT_subst, Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide,
                  show (15 : Nat) ≠ 820 by decide, show (14 : Nat) ≠ 820 by decide] using assumeHead
              refine exE 17 (freshInCtx_cons (by
                  simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                    consT_subst, Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide,
                    show (15 : Nat) ≠ 820 by decide, show (14 : Nat) ≠ 820 by decide]
                  exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and
                    (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
                  (hFr6 17 (Or.inl (by omega)))))
                (hGNF 17 (Or.inl (by omega)))
                (app_total 17 (by decide) (tbv 16) (tbv 704) (by simp [Term.vars]) (by simp [Term.vars]) (andEL h16)) ?_
              haveP hApWt := app_assoc_rev (tbv 16) (tbv 704) (tbv 706) (tbv 17) (tbv 15) (tbv 14)
                assumeHead (weakHead (weakHead (weakHead assumeHead))) (andER (andER (weakHead h16)))
              haveP hPrev16 := prevLe_of_suffix (tbv 13) (tbv 16) (tbv 701) (tbv 703)
                (weakHead (weakHead (weakHead (weakHead (weakHead hW13))))) (andEL (weakHead h16))
                (andEL (andER (weakHead h16)))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              haveP hIH11 := useIH1 hFB (allFreeBelow_of_only0 hF0)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))))))
                (a := .var 11) (tbv7 11) (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (consO_tail_lt (.var 10) (.var 11)))
              rw [hFSub (.var 11)] at hIH11
              haveP hInst11 := lexNFFor_inst_ctx (tbv7 11) (tbv 14) (tbv 16) (tbv 702) (tbv 703) (tbv 704) (tbv 17) (tbv 706) hIH11
              exact impE (impE (impE (impE (impE (impE (impE (impE (impE hInst11
                (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_10_11))))))))))
                (andEL (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead hW)))))))))
                (andEL (weakHead h16)))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
                hPrev16)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
                assumeHead) hApWt
          · -- Subcase `∃ 820, c = succ 820`: `AllGt 0 B`, split by `app_split_allGt0_block`!
            refine exE_as 820 15 assumeHead (allBoundIn_eq _ _ _ _) (by decide)
              (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr4 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))) (hFr4 15 (Or.inl (by omega))))
              (hGNF 15 (Or.inl (by omega))) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) ?_
            haveP hCeq : Form.eq (.var 703) (.succ (.var 15)) := by
              simpa only [Form.subst, Term.subst, show (703 : Nat) ≠ 820 by decide, ↓reduceIte] using assumeHead
            let Δ5 := (Form.eq (.var 703) (.succ (.var 820))).subst 820 (.var 15) :: Form.ex 820 (.eq (.var 703) (.succ (.var 820))) :: Δ4
            have hFr5 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
              freshInCtx_cons (by simp only [Form.subst, Term.subst, show (703 : Nat) ≠ 820 by decide, ↓reduceIte]
                                  exact not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                (freshInCtx_cons (by by_cases h8 : z = 820; exact not_mem_freeVars_ex (Or.inl h8)
                                     exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
                  (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h)))
            haveP hGh0 := Stair28ToHardy.WormOrdPA.allGt_mono tb0 (tbv 703) (tbv 702) (zeroLe (.var 703))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
            haveP hGc0 := allGt_cons tb0 (tbv 703) tb0 (ltRwR .zero (eqSymm hCeq) (zeroLtSucc (.var 15))) (allGt_nil tb0)
            haveP hGB0 := allGt_app tb0 (tbv 702) (termBelow_consT (tbv 703) tb0) (tbv 704)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
              hGh0 hGc0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            haveP hSpl := app_split_allGt0_block (tbv 13) (tbv 14) (tbv 701) (tbv 704) (tbv 705) (tbv 706) (tbv 700)
              (weakHead (weakHead hW13))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB))))))
              (weakHead (weakHead hG13)) hGB0 (andER (andER (andER (weakHead (weakHead hW)))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            refine orE hSpl ?_ ?_
            · -- Branch 1: `pB ++ ru2 = ue ∧ ru2 ++ 0::wt = r` -> lexNF_lift_incr (IH 10) + domByStream_append_zero!
              refine exE_as 820 16 assumeHead
                (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))) (by decide)
                (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr5 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))))
                  (hFr5 16 (Or.inl (by omega)))) (hGNF 16 (Or.inl (by omega)))
                (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))) ?_
              haveP h16 : Form.and (IsWord (.var 16)) (.and (App (.var 705) (.var 16) (.var 13)) (App (.var 16) (consT .zero (.var 14)) (.var 706))) := by
                simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                  consT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide,
                  show (14 : Nat) ≠ 820 by decide, show (706 : Nat) ≠ 820 by decide] using assumeHead
              haveP hIH10 := useIH1 hFB (allFreeBelow_of_only0 hF0)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))))
                (a := .var 10) (tbv7 10) (ltRwR (.var 10) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) (consO_head_lt (.var 10) (.var 11)))
              rw [hFSub (.var 10)] at hIH10
              haveP hD16 := lexNF_lift_incr (tbv7 10) (tbv 12) (tbv 13) (tbv 701) (tbv 702) (tbv 703) (tbv 704) (tbv 705) (tbv 16)
                hIH10 (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_10_11))))))))
                (andEL (weakHead (weakHead (weakHead (weakHead hW))))) (andEL (andER (weakHead (weakHead (weakHead (weakHead hW))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
                (andEL h16)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
                (andEL (andER h16))
              exact domByStream_append_zero (tbv 16) (tbv 704) (tbv 704) (tbv 14) (tbv 706) (andEL h16)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBne))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hBne))))))))
                (weakHead (weakHead hGB0)) (weakHead (weakHead hGB0)) hD16 (andER (andER h16))
            · -- Branch 2: `ue ++ 0::pv = p ∧ ∃ pvB, pv ++ B = pvB ∧ pvB ++ r = wt` -> IH on 11 < 0!
              refine exE_as 820 16 assumeHead
                (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _))))) (by decide)
                (freshInCtx_cons (not_mem_freeVars_ex_self 820 _) (hFr5 820 (Or.inr (by omega)))) (hGNF 820 (Or.inr (by omega)))
                (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                  (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                    (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                      (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))))
                  (hFr5 16 (Or.inl (by omega)))) (hGNF 16 (Or.inl (by omega)))
                (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and
                  (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                  (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                    (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))) ?_
              haveP h16 : Form.and (IsWord (.var 16)) (.and (App (.var 13) (consT .zero (.var 16)) (.var 701))
                  (.ex 821 (.and (App (.var 16) (.var 704) (.var 821)) (App (.var 821) (.var 706) (.var 14))))) := by
                simpa only [Form.and, Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
                  isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                  consT_subst, Term.subst, show (13 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide,
                  show (704 : Nat) ≠ 820 by decide, show (706 : Nat) ≠ 820 by decide, show (14 : Nat) ≠ 820 by decide] using assumeHead
              refine exE_as 821 17 (andER (andER h16))
                (allBoundIn_and (app_boundIn _ _ _) (app_boundIn _ _ _)) (by decide)
                (freshInCtx_cons (by
                    simp only [Form.and, Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
                      isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                      consT_subst, Term.subst, show (13 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide,
                      show (704 : Nat) ≠ 820 by decide, show (706 : Nat) ≠ 820 by decide, show (14 : Nat) ≠ 820 by decide]
                    exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and
                      (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                      (not_mem_freeVars_ex_self 821 _)))
                  (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                    (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                      (not_mem_freeVars_ex_self 821 _)))))
                    (hFr5 821 (Or.inr (by omega)))))
                (hGNF 821 (Or.inr (by omega)))
                (freshInCtx_cons (by
                    simp only [Form.and, Form.ex, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
                      isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
                      consT_subst, Term.subst, show (13 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide,
                      show (704 : Nat) ≠ 820 by decide, show (706 : Nat) ≠ 820 by decide, show (14 : Nat) ≠ 820 by decide]
                    exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and
                      (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                        (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))
                  (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
                    (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                        (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))))
                    (hFr5 17 (Or.inl (by omega)))))
                (hGNF 17 (Or.inl (by omega)))
                (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
              haveP h17 : Form.and (App (.var 16) (.var 704) (.var 17)) (App (.var 17) (.var 706) (.var 14)) := by
                simpa only [Form.and, Form.subst, app_subst _ _ _ 821 (Or.inl (by decide)), Term.subst, ↓reduceIte,
                  show (16 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 821 by decide,
                  show (706 : Nat) ≠ 821 by decide, show (14 : Nat) ≠ 821 by decide] using assumeHead
              haveP hPrev16 := prevLe_of_suffix (tbv 13) (tbv 16) (tbv 701) (tbv 703)
                (weakHead (weakHead (weakHead (weakHead (weakHead hW13))))) (andEL (weakHead h16))
                (andEL (andER (weakHead h16)))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
              haveP hIH11 := useIH1 hFB (allFreeBelow_of_only0 hF0)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))))))
                (a := .var 11) (tbv7 11) (ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (consO_tail_lt (.var 10) (.var 11)))
              rw [hFSub (.var 11)] at hIH11
              haveP hInst11 := lexNFFor_inst_ctx (tbv7 11) (tbv 14) (tbv 16) (tbv 702) (tbv 703) (tbv 704) (tbv 17) (tbv 706) hIH11
              exact impE (impE (impE (impE (impE (impE (impE (impE (impE hInst11
                (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hCNF_10_11))))))))))
                (andEL (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead hW)))))))))
                (andEL (weakHead h16)))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
                hPrev16)
                (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
                (andEL h17)) (andER h17)
  have hInst := lexNFFor_inst800 (Γ := Γ) ha hM hp hh hc hB hpB hr hCl0
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE hInst hCa) hRa) hWp) hWh) hGch) hPrev) hApB) hApPB) hApM

/-! ## 3. `cand_lex_greedy_step`: Canonical Greedy Step Preserves Lower Bound `M` -/

/-- If `a` is a CNF limit ordinal with canonical worm `M`, `CandStepWorm W WNext`,
    `StripOf W Y`, `WormLtLex M Y`, `SumSize M sM szM`, `SumSize W sW szW`, `szM ≤ szW`,
    and `StripOf WNext YNext`, then `¬ AllZero WNext ∧ WormLeLex M YNext`. -/
theorem cand_lex_greedy_step {Γ : List Form} {a M W WNext Y YNext sM szM sW szW : Term}
    (ha : TermBelow 800 a) (hM : TermBelow 800 M) (hW : TermBelow 800 W) (hWN : TermBelow 800 WNext)
    (hY : TermBelow 800 Y) (hYN : TermBelow 800 YNext)
    (hsM : TermBelow 800 sM) (hszM : TermBelow 800 szM) (hsW : TermBelow 800 sW) (hszW : TermBelow 800 szW)
    (hCa : Prov Γ (IsCNF a)) (hLim : Prov Γ (IsLimitO a)) (hRM : Prov Γ (RawCanonWorm a M))
    (hStep : Prov Γ (CandStepWorm W WNext)) (hStW : Prov Γ (StripOf W Y)) (hLt : Prov Γ (WormLtLex M Y))
    (hSSM : Prov Γ (SumSize M sM szM)) (hSSW : Prov Γ (SumSize W sW szW)) (hLe : Prov Γ (.le szM szW))
    (hStWN : Prov Γ (StripOf WNext YNext)) :
    Prov Γ (.and (.neg (AllZero WNext)) (WormLeLex M YNext)) := by
  let body (a_ M_ W_ WN_ Y_ YN_ sM_ szM_ sW_ szW_ : Term) : Form :=
    .imp (IsCNF a_) (.imp (IsLimitO a_) (.imp (RawCanonWorm a_ M_)
    (.imp (CandStepWorm W_ WN_) (.imp (StripOf W_ Y_) (.imp (WormLtLex M_ Y_)
    (.imp (SumSize M_ sM_ szM_) (.imp (SumSize W_ sW_ szW_) (.imp (.le szM_ szW_)
    (.imp (StripOf WN_ YN_) (.and (.neg (AllZero WN_)) (WormLeLex M_ YN_)))))))))))
  have hBodyB : ∀ a_ M_ W_ WN_ Y_ YN_ sM_ szM_ sW_ szW_,
      AllBoundIn 800 934 (body a_ M_ W_ WN_ Y_ YN_ sM_ szM_ sW_ szW_) := fun _ _ _ _ _ _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isLimitO_boundIn _))
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rawCanonWorm_boundIn _ _))
    (allBoundIn_imp (candStepWorm_boundIn _ _)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (stripOf_boundIn _ _))
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (wormLtLex_boundIn _ _))
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))
    (allBoundIn_imp (allBoundIn_le _ _ _ _)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (stripOf_boundIn _ _))
      (allBoundIn_and (allBoundIn_neg (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _)))
        (allBoundIn_mono (by omega) (by omega) (wormLeLex_boundIn _ _))))))))))))
  have hBodySub : ∀ a_ M_ W_ WN_ Y_ YN_ sM_ szM_ sW_ szW_ v, (v < 800 ∨ 934 ≤ v) → ∀ s,
      (body a_ M_ W_ WN_ Y_ YN_ sM_ szM_ sW_ szW_).subst v s =
        body (a_.subst v s) (M_.subst v s) (W_.subst v s) (WN_.subst v s) (Y_.subst v s)
          (YN_.subst v s) (sM_.subst v s) (szM_.subst v s) (sW_.subst v s) (szW_.subst v s) :=
    fun _ _ _ _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hvC : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v := by omega
      have hvS : v < 830 ∨ (833 ≤ v ∧ v < 900) ∨ 906 ≤ v := by omega
      simp only [body, Form.and, Form.le, Form.subst, isCNF_subst (x := v) hv9, isLimitO_subst (x := v) hv9,
        rawCanonWorm_subst _ _ v hv9, candStepWorm_subst _ _ v hvC, stripOf_subst _ _ v hvS,
        wormLtLex_subst _ _ v hv9, sumSize_subst _ _ _ v hv9, allZero_subst _ v hv9, wormLeLex_subst _ _ v hv9, Term.subst]
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707 (.all 708 (.all 709
      (body (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707) (.var 708) (.var 709)))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (allI 707 (freshInCtx_nil _)
      (allI 708 (freshInCtx_nil _) (allI 709 (freshInCtx_nil _)
      (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))))))))
    -- Δ0: 0=StWN, 1=szM≤szW, 2=SSW, 3=SSM, 4=M<Y, 5=StW, 6=Step, 7=RM, 8=Lim, 9=Ca
    let Δ0 := [StripOf (.var 703) (.var 705), .le (.var 707) (.var 709),
      SumSize (.var 702) (.var 708) (.var 709), SumSize (.var 701) (.var 706) (.var 707),
      WormLtLex (.var 701) (.var 704), StripOf (.var 702) (.var 704), CandStepWorm (.var 702) (.var 703),
      RawCanonWorm (.var 700) (.var 701), IsLimitO (.var 700), IsCNF (.var 700)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 40) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega))))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 40) ∨ z = 820 → z ∉ (Form.and (.neg (AllZero (.var 703))) (WormLeLex (.var 701) (.var 705))).freeVars := fun z hz =>
      not_mem_freeVars_and (not_mem_freeVars_neg (allZero_not_free (by simp [Term.vars]; omega)))
        (wormLeLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    -- Unpack CandStepWorm 702 703 into 10..23:
    -- 10=z, 11=c, 12=rds, 13=rold, 14=highsRev, 15=B, 16=rz, 17=pred, 18=tsc, 19=cand, 20=bsum, 21=bsz, 22=rpad, 23=older
    refine candStepWorm_elim 10 (by omega) (tbv 702) (tbv 703)
      (fun k hk => hFr0 (10 + k) (Or.inl (by omega)))
      (fun k hk => hGNF (10 + k) (Or.inl (by omega)))
      (fun k hk => by simp [Term.vars]; omega) (fun k hk => by simp [Term.vars]; omega)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_
    haveP hWold : IsWord (.var 23) := andEL assumeHead
    haveP hWhr : IsWord (.var 14) := andEL (andER assumeHead)
    haveP hRev : Rev (.var 23) (.var 13) := andEL (andER (andER assumeHead))
    haveP hHL : HeadLe (.var 11) (.var 23) := andEL (andER (andER (andER assumeHead)))
    haveP hGch : AllGt (.var 11) (.var 14) := andEL (andER (andER (andER (andER assumeHead))))
    haveP hRz : RepZero (.var 10) (.var 16) := andEL (andER (andER (andER (andER (andER assumeHead)))))
    haveP hApRds : App (.var 13) (.var 14) (.var 12) := andEL (andER (andER (andER (andER (andER (andER assumeHead))))))
    haveP hApW : App (.var 12) (consT (.succ (.var 11)) (.var 16)) (.var 702) := andEL (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))
    haveP hApB : App (.var 14) (consT (.var 11) .zero) (.var 15) := andEL (andER (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))
    haveP hApPred : App (.var 13) (.var 15) (.var 17) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))))
    haveP hTsc : TruncStreamCycle (.var 15) (.var 15) (.succ (.var 10)) (.var 18) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))))
    haveP hApCand : App (.var 17) (.var 18) (.var 19) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))))))
    haveP hRpad : RepZero (.var 20) (.var 22) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))))))))
    haveP hApWN : App (.var 19) (.var 22) (.var 703) := andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))))))))
    haveP hWrold : IsWord (.var 13) := rev_isWord (tbv 23) (tbv 13) hWold hRev
    haveP hWrds : IsWord (.var 12) := app_isWord (tbv 13) (tbv 14) (tbv 12) hWrold hWhr hApRds
    haveP hWB : IsWord (.var 15) := app_isWord (tbv 14) (termBelow_consT (tbv 11) tb0) (tbv 15) hWhr (isWord_cons (tbv 11) tb0 isWord_nil) hApB
    haveP hWpred : IsWord (.var 17) := app_isWord (tbv 13) (tbv 15) (tbv 17) hWrold hWB hApPred
    haveP hZrz : AllZero (.var 16) := repZero_allZero (tbv 10) (tbv 16) hRz
    haveP hZrpad : AllZero (.var 22) := repZero_allZero (tbv 20) (tbv 22) hRpad
    haveP hWM : IsWord (.var 701) := rawCanonWorm_isWord (tbv 700) (tbv 701)
      (isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hEndM : EndsNonZero (.var 701) := rawCanonWorm_limit_endsNonZero (tbv 700) (tbv 701)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hWtsc : IsWord (.var 18) := andEL (tsc_isWord_and_wormSize 35 (by decide) (tbv 15) (tbv 15) (termBelow_succ (tbv 10)) (tbv 18)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hWB hWB hTsc)
    haveP hWcand : IsWord (.var 19) := app_isWord (tbv 17) (tbv 18) (tbv 19) hWpred hWtsc hApCand
    haveP hApPredRds : App (.var 12) (consT (.var 11) .zero) (.var 17) :=
      app_assoc_rev (tbv 13) (tbv 14) (termBelow_consT (tbv 11) tb0) (tbv 12) (tbv 15) (tbv 17) hApRds hApB hApPred
    let Δ1 := candStepBody (.var 702) (.var 703) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17) (.var 18) (.var 19) (.var 20) (.var 21) (.var 22) (.var 23) :: Δ0
    have hFr1 : ∀ z, (24 ≤ z ∧ z ≤ 40) ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        unfold candStepBody
        exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (headLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))))))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- 24 = rds ++ [c+1] = Y (704)
    refine exE 24 (hFr1 24 (Or.inl (by omega))) (hGNF 24 (Or.inl (by omega)))
      (app_total 24 (by decide) (tbv 12) (termBelow_consT (termBelow_succ (tbv 11)) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrds) ?_
    haveP hEnd24 : EndsNonZero (.var 24) := endsNonZero_intro (tbv 12) (tbv 11) (tbv 24) (weakHead hWrds) assumeHead
    haveP hAp24W := app_assoc_rev (tbv 12) (termBelow_consT (termBelow_succ (tbv 11)) tb0) (tbv 16) (tbv 24) (termBelow_consT (termBelow_succ (tbv 11)) (tbv 16)) (tbv 702)
      assumeHead (app_cons (termBelow_succ (tbv 11)) tb0 (tbv 16) (tbv 16) (app_nil (tbv 16))) (weakHead hApW)
    haveP hSt24 := stripOf_intro_pos (tbv 702) (tbv 24) (tbv 16) hEnd24 (weakHead hZrz) hAp24W
    haveP hEqY := stripOf_unique (tbv 702) (tbv 24) (tbv 704) hSt24
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    haveP hApY := app_congr (to900v 12) (to900 (termBelow_consT (termBelow_succ (tbv 11)) tb0)) (to900v 24)
      (to900v 12) (to900 (termBelow_consT (termBelow_succ (tbv 11)) tb0)) (to900v 704) (eqRefl _) (eqRefl _) hEqY assumeHead
    -- Deduce `M ≤ cand` (`WormLeLex 701 19`):
    let Δ2 := App (.var 12) (consT (.succ (.var 11)) .zero) (.var 24) :: Δ1
    have hFr2 : ∀ z, (25 ≤ z ∧ z ≤ 40) ∨ z = 820 → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    have hLeNF : ∀ z, (25 ≤ z ∧ z ≤ 40) ∨ z = 820 → z ∉ (WormLeLex (.var 701) (.var 19)).freeVars := fun z hz =>
      wormLeLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    haveP hLeCand : WormLeLex (.var 701) (.var 19) := by
      haveP hTri := wormLtLex_trichotomy (tbv 701) (tbv 17) (weakHead hWM) (weakHead hWpred)
      refine orE hTri
        (wormLeLex_trans (tbv 701) (tbv 17) (tbv 19) (weakHead (weakHead hWM)) (weakHead (weakHead hWpred)) (weakHead (weakHead hWcand))
          (orIL assumeHead) (wormLeLex_app_right (tbv 17) (tbv 18) (tbv 19) (weakHead (weakHead hWpred)) (weakHead (weakHead hWtsc)) (weakHead (weakHead hApCand)))) ?_
      refine orE assumeHead
        (wormLeLex_trans (tbv 701) (tbv 17) (tbv 19) (weakHead (weakHead (weakHead hWM))) (weakHead (weakHead (weakHead hWpred))) (weakHead (weakHead (weakHead hWcand)))
          (orIR assumeHead) (wormLeLex_app_right (tbv 17) (tbv 18) (tbv 19) (weakHead (weakHead (weakHead hWpred))) (weakHead (weakHead (weakHead hWtsc))) (weakHead (weakHead (weakHead hApCand))))) ?_
      -- Case `pred < M` (and `M < Y`): `between_snoc_succ` gives `25 = r` with `App 17 25 701`!
      let Δ3 := WormLtLex (.var 17) (.var 701) :: Form.or (.eq (.var 701) (.var 17)) (WormLtLex (.var 17) (.var 701)) :: Δ2
      have hFr3 : ∀ z, (25 ≤ z ∧ z ≤ 40) ∨ z = 820 → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr2 z hz))
      haveP hBtw := between_snoc_succ (tbv 12) (tbv 11) (tbv 17) (tbv 704) (tbv 701)
        (weakHead (weakHead (weakHead hWrds))) (weakHead (weakHead (weakHead hWM)))
        (weakHead (weakHead (weakHead hApPredRds))) (weakHead (weakHead hApY)) assumeHead
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      refine exE_as 820 25 hBtw
        (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (app_boundIn _ _ _))) (by decide)
        (hFr3 820 (Or.inr rfl)) (hLeNF 820 (Or.inr rfl)) (hFr3 25 (Or.inl (by omega))) (hLeNF 25 (Or.inl (by omega)))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars])) (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      haveP h25 : Form.and (IsWord (.var 25)) (.and (.neg (.eq (.var 25) .zero)) (App (.var 17) (.var 25) (.var 701))) := by
        simpa only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
          Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide] using assumeHead
      let Δ4 := (Form.and (IsWord (.var 820)) (.and (.neg (.eq (.var 820) .zero)) (App (.var 17) (.var 820) (.var 701)))).subst 820 (.var 25) :: Δ3
      have hFr4 : ∀ z, 26 ≤ z → z ≤ 40 → FreshInCtx z Δ4 := fun z _ _ =>
        freshInCtx_cons (by
          simp only [Form.and, Form.subst, isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)),
            Term.subst, ↓reduceIte, show (17 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 820 by decide]
          exact not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (hFr3 z (Or.inl (by omega)))
      -- PrevLe 13 11 from rev_headLe_cases 26 27:
      haveP hPrev : PrevLe (.var 13) (.var 11) := by
        haveP hRHL := rev_headLe_cases 26 27 (by decide) (by decide) (by decide) (tbv 11) (tbv 23) (tbv 13)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead (weakHead (weakHead (weakHead hWold)))) (weakHead (weakHead (weakHead (weakHead hRev)))) (weakHead (weakHead (weakHead (weakHead hHL))))
        refine orE hRHL (orIL assumeHead) ?_
        refine exE2 26 27
          (freshInCtx_cons (not_mem_freeVars_ex_self 26 _) (hFr4 26 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 27 _))) (hFr4 27 (by omega) (by omega)))
          (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (prevLe_not_free (by simp [Term.vars]) (by simp [Term.vars])) assumeHead ?_
        refine orIR (exI_below 820 (.var 26) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _)))) (tbv 26) ?_)
        simp only [Form.ex, Form.and, Form.le, Form.subst, show (821 : Nat) ≠ 820 by decide, ↓reduceIte,
          isWord_subst _ 820 (Or.inl (by decide)), app_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst,
          show (11 : Nat) ≠ 820 by decide, show (13 : Nat) ≠ 820 by decide]
        refine exI_below 821 (.var 27) _ (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _))) (tbv 27) ?_
        simpa only [Form.le, Form.subst, ↓reduceIte, isWord_subst _ 821 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)),
          consT_subst, Term.subst, show (11 : Nat) ≠ 821 by decide, show (13 : Nat) ≠ 821 by decide, show (26 : Nat) ≠ 821 by decide] using assumeHead
      haveP hDom := lexNF_rawCanonWorm (tbv 700) (tbv 701) (tbv 13) (tbv 14) (tbv 11) (tbv 15) (tbv 17) (tbv 25)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
        (weakHead (weakHead (weakHead (weakHead hWrold)))) (weakHead (weakHead (weakHead (weakHead hWhr))))
        (weakHead (weakHead (weakHead (weakHead hGch)))) hPrev (weakHead (weakHead (weakHead (weakHead hApB))))
        (weakHead (weakHead (weakHead (weakHead hApPred)))) (andER (andER h25))
      -- SumSize for rds (28, 29) and r (30, 31) to deduce szR ≤ succ z!
      refine exE2 28 29 (hFr4 28 (by omega) (by omega)) (hFr4 29 (by omega) (by omega))
        (hLeNF 28 (Or.inl (by omega))) (hLeNF 29 (Or.inl (by omega)))
        (sumSize_total 28 29 (by decide) (by decide) (by decide) (tbv 12) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead hWrds))))) ?_
      let Δ5 := SumSize (.var 12) (.var 28) (.var 29) :: Δ4
      have hFr5 : ∀ z, 30 ≤ z → z ≤ 40 → FreshInCtx z Δ5 := fun z _ _ =>
        freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr4 z (by omega) (by omega))
      refine exE2 30 31 (hFr5 30 (by omega) (by omega)) (hFr5 31 (by omega) (by omega))
        (hLeNF 30 (Or.inl (by omega))) (hLeNF 31 (Or.inl (by omega)))
        (sumSize_total 30 31 (by decide) (by decide) (by decide) (tbv 25) (by simp [Term.vars]) (by simp [Term.vars]) (andEL (weakHead h25))) ?_
      haveP hSSPred := sumSize_app (tbv 12) (termBelow_consT (tbv 11) tb0) (tbv 17) (tbv 28) (tbv 29) (tbv 11) (termBelow_succ (tbv 11))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrds))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hApPredRds))))))
        (weakHead assumeHead) (sumSize_singleton (tbv 11))
      haveP hSSM2 := sumSize_app (tbv 17) (tbv 25) (tbv 701) (termBelow_add (tbv 28) (tbv 11)) (termBelow_add (tbv 29) (termBelow_succ (tbv 11))) (tbv 30) (tbv 31)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWpred)))))) (andER (andER (weakHead (weakHead h25)))) hSSPred assumeHead
      haveP hEqSzM := andER (sumSize_unique (tbv 701) (tbv 706) (tbv 707)
        (termBelow_add (termBelow_add (tbv 28) (tbv 11)) (tbv 30)) (termBelow_add (termBelow_add (tbv 29) (termBelow_succ (tbv 11))) (tbv 31))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWM))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) hSSM2)
      haveP hSSRz := sumSize_repZero (tbv 10) (tbv 16) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRz))))))
      haveP hSSCRz := sumSize_cons (termBelow_succ (tbv 11)) (tbv 16) tb0 (tbv 10) hSSRz
      haveP hSSW2 := sumSize_app (tbv 12) (termBelow_consT (termBelow_succ (tbv 11)) (tbv 16)) (tbv 702)
        (tbv 28) (tbv 29) (termBelow_add (termBelow_succ (tbv 11)) tb0) (termBelow_add (termBelow_succ (termBelow_succ (tbv 11))) (tbv 10))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrds))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hApW))))))
        (weakHead assumeHead) hSSCRz
      haveP hWW := app_isWord (tbv 12) (termBelow_consT (termBelow_succ (tbv 11)) (tbv 16)) (tbv 702)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrds))))))
        (isWord_cons (termBelow_succ (tbv 11)) (tbv 16) (repZero_isWord (tbv 10) (tbv 16) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hRz))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hApW))))))
      haveP hEqSzW := andER (sumSize_unique (tbv 702) (tbv 708) (tbv 709)
        (termBelow_add (tbv 28) (termBelow_add (termBelow_succ (tbv 11)) tb0))
        (termBelow_add (tbv 29) (termBelow_add (termBelow_succ (termBelow_succ (tbv 11))) (tbv 10)))
        hWW (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hSSW2)
      -- (29 + succ 11) + 31 ≤ 29 + (succ (succ 11) + 10) = (29 + succ 11) + succ 10 -> 31 ≤ succ 10!
      haveP hRwR : Form.eq (.add (.var 29) (.add (.succ (.succ (.var 11))) (.var 10))) (.add (.add (.var 29) (.succ (.var 11))) (.succ (.var 10))) :=
        eqTrans (congrAdd (eqRefl (.var 29)) (eqTrans (succAdd (.succ (.var 11)) (.var 10)) (eqSymm (addSucc (.succ (.var 11)) (.var 10)))))
          (eqSymm (addAssoc (.var 29) (.succ (.var 11)) (.succ (.var 10))))
      haveP hLeSum : Form.le (.add (.add (.var 29) (.succ (.var 11))) (.var 31)) (.add (.add (.var 29) (.succ (.var 11))) (.succ (.var 10))) :=
        leRwR _ (eqTrans hEqSzW hRwR) (leRwL _ hEqSzM (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      haveP hSzRLe : Form.le (.var 31) (.succ (.var 10)) := leOfAddLeAddL hLeSum
      haveP hLtTsc := domByStream_lt_tsc (tbv 25) (tbv 15) (tbv 15) (termBelow_succ (tbv 10)) (tbv 18) (tbv 30) (tbv 31)
        (andEL (weakHead (weakHead h25))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB))))))
        (weakHead (weakHead hDom)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hTsc)))))) assumeHead hSzRLe
      exact orIL (wormLtLex_app_left (tbv 17) (tbv 25) (tbv 18) (tbv 701) (tbv 19)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWpred))))))
        (andER (andER (weakHead (weakHead h25))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hApCand)))))) hLtTsc)
    -- Deduce `¬ AllZero 703` and `WormLeLex 701 705` from `hLeCand`:
    haveP hNotZ : Form.neg (AllZero (.var 703)) := negI (by
      haveP hZcand := andEL (allZero_app_inv (tbv 19) (tbv 22) (tbv 703) (weakHead (weakHead hWcand)) (weakHead (weakHead hApWN)) assumeHead)
      haveP hZM := allZero_of_leLex_allZero (tbv 701) (tbv 19) (weakHead (weakHead hWM)) (weakHead hLeCand) hZcand
      exact negE (endsNonZero_not_allZero (tbv 701) (weakHead (weakHead hEndM))) hZM)
    haveP hLeYN : WormLeLex (.var 701) (.var 705) :=
      le_stripped_of_le_append_zeros (tbv 701) (tbv 19) (tbv 22) (tbv 703) (tbv 705)
        (weakHead hWM) (weakHead hWcand) (weakHead hEndM) hLeCand (weakHead hZrpad) (weakHead hApWN)
        (weakHead (weakHead assumeHead))
    exact andI hNotZ hLeYN
  -- Bounce 700..709 to 940..949 (disjoint from [800, 934)) and instantiate at TermBelow 800 args!
  have hCl940 : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (.all 945 (.all 946 (.all 947 (.all 948 (.all 949
      (body (.var 940) (.var 941) (.var 942) (.var 943) (.var 944) (.var 945) (.var 946) (.var 947) (.var 948) (.var 949)))))))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _) (allI 943 (freshInCtx_nil _)
      (allI 944 (freshInCtx_nil _) (allI 945 (freshInCtx_nil _) (allI 946 (freshInCtx_nil _) (allI 947 (freshInCtx_nil _)
      (allI 948 (freshInCtx_nil _) (allI 949 (freshInCtx_nil _) ?_)))))))))
    have hO : ∀ {k v : Nat} {F : Form}, AllBoundIn 700 934 F → 934 ≤ v → Prov [] (.all k F) → Prov [] (F.subst k (.var v)) :=
      fun {_ v _} hB hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hB _ hy; omega) hA
    have hB7 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9, AllBoundIn 700 934 (body t0 t1 t2 t3 t4 t5 t6 t7 t8 t9) :=
      fun _ _ _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _ _)
    have h0 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _)))))))))) (v := 940) (by omega) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, show (707 : Nat) ≠ 700 by decide,
      show (708 : Nat) ≠ 700 by decide, show (709 : Nat) ≠ 700 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at h0
    have h1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _))))))))) (v := 941) (by omega) h0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, show (707 : Nat) ≠ 701 by decide, show (708 : Nat) ≠ 701 by decide,
      show (709 : Nat) ≠ 701 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 701 by decide] at h1
    have h2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _)))))))) (v := 942) (by omega) h1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, show (707 : Nat) ≠ 702 by decide, show (708 : Nat) ≠ 702 by decide, show (709 : Nat) ≠ 702 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide] at h2
    have h3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _))))))) (v := 943) (by omega) h2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
      show (707 : Nat) ≠ 703 by decide, show (708 : Nat) ≠ 703 by decide, show (709 : Nat) ≠ 703 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide] at h3
    have h4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _)))))) (v := 944) (by omega) h3
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (707 : Nat) ≠ 704 by decide,
      show (708 : Nat) ≠ 704 by decide, show (709 : Nat) ≠ 704 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 704 by decide, show (941 : Nat) ≠ 704 by decide, show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide] at h4
    have h5 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _))))) (v := 945) (by omega) h4
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, show (707 : Nat) ≠ 705 by decide, show (708 : Nat) ≠ 705 by decide,
      show (709 : Nat) ≠ 705 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 705 by decide, show (941 : Nat) ≠ 705 by decide, show (942 : Nat) ≠ 705 by decide, show (943 : Nat) ≠ 705 by decide, show (944 : Nat) ≠ 705 by decide] at h5
    have h6 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _)))) (v := 946) (by omega) h5
    simp only [Form.subst, show (707 : Nat) ≠ 706 by decide, show (708 : Nat) ≠ 706 by decide, show (709 : Nat) ≠ 706 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 706 by decide, show (941 : Nat) ≠ 706 by decide, show (942 : Nat) ≠ 706 by decide, show (943 : Nat) ≠ 706 by decide,
      show (944 : Nat) ≠ 706 by decide, show (945 : Nat) ≠ 706 by decide] at h6
    have h7 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _))) (v := 947) (by omega) h6
    simp only [Form.subst, show (708 : Nat) ≠ 707 by decide, show (709 : Nat) ≠ 707 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 707 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 707 by decide, show (941 : Nat) ≠ 707 by decide, show (942 : Nat) ≠ 707 by decide, show (943 : Nat) ≠ 707 by decide,
      show (944 : Nat) ≠ 707 by decide, show (945 : Nat) ≠ 707 by decide, show (946 : Nat) ≠ 707 by decide] at h7
    have h8 := hO (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _ _)) (v := 948) (by omega) h7
    simp only [Form.subst, show (709 : Nat) ≠ 708 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 708 (Or.inl (by decide)), Term.subst,
      show (940 : Nat) ≠ 708 by decide, show (941 : Nat) ≠ 708 by decide, show (942 : Nat) ≠ 708 by decide, show (943 : Nat) ≠ 708 by decide,
      show (944 : Nat) ≠ 708 by decide, show (945 : Nat) ≠ 708 by decide, show (946 : Nat) ≠ 708 by decide, show (947 : Nat) ≠ 708 by decide] at h8
    have h9 := hO (hB7 _ _ _ _ _ _ _ _ _ _) (v := 949) (by omega) h8
    simpa only [hBodySub _ _ _ _ _ _ _ _ _ _ 709 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (940 : Nat) ≠ 709 by decide, show (941 : Nat) ≠ 709 by decide, show (942 : Nat) ≠ 709 by decide, show (943 : Nat) ≠ 709 by decide,
      show (944 : Nat) ≠ 709 by decide, show (945 : Nat) ≠ 709 by decide, show (946 : Nat) ≠ 709 by decide, show (947 : Nat) ≠ 709 by decide, show (948 : Nat) ≠ 709 by decide] using h9
  have hB9 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9, AllBoundIn 800 950 (body t0 t1 t2 t3 t4 t5 t6 t7 t8 t9) :=
    fun _ _ _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _ _)
  have e0 := allE_below (lo := 800) (hi := 950) 940 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _)))))))))) ha (ofDerives (Γ := Γ) hCl940)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide,
    show (944 : Nat) ≠ 940 by decide, show (945 : Nat) ≠ 940 by decide, show (946 : Nat) ≠ 940 by decide, show (947 : Nat) ≠ 940 by decide,
    show (948 : Nat) ≠ 940 by decide, show (949 : Nat) ≠ 940 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at e0
  have e1 := allE_below (lo := 800) (hi := 950) 941 M _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _))))))))) hM e0
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, show (944 : Nat) ≠ 941 by decide,
    show (945 : Nat) ≠ 941 by decide, show (946 : Nat) ≠ 941 by decide, show (947 : Nat) ≠ 941 by decide, show (948 : Nat) ≠ 941 by decide,
    show (949 : Nat) ≠ 941 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 941 _ (termBelow_not_mem ha (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 950) 942 W _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _)))))))) hW e1
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, show (945 : Nat) ≠ 942 by decide,
    show (946 : Nat) ≠ 942 by decide, show (947 : Nat) ≠ 942 by decide, show (948 : Nat) ≠ 942 by decide, show (949 : Nat) ≠ 942 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 942 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 942 _ (termBelow_not_mem hM (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 950) 943 WNext _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _))))))) hWN e2
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, show (945 : Nat) ≠ 943 by decide, show (946 : Nat) ≠ 943 by decide,
    show (947 : Nat) ≠ 943 by decide, show (948 : Nat) ≠ 943 by decide, show (949 : Nat) ≠ 943 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 943 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 943 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 943 _ (termBelow_not_mem hW (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 950) 944 Y _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _)))))) hY e3
  simp only [Form.subst, show (945 : Nat) ≠ 944 by decide, show (946 : Nat) ≠ 944 by decide, show (947 : Nat) ≠ 944 by decide,
    show (948 : Nat) ≠ 944 by decide, show (949 : Nat) ≠ 944 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 944 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 944 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 944 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 944 _ (termBelow_not_mem hWN (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 950) 945 YNext _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _))))) hYN e4
  simp only [Form.subst, show (946 : Nat) ≠ 945 by decide, show (947 : Nat) ≠ 945 by decide, show (948 : Nat) ≠ 945 by decide,
    show (949 : Nat) ≠ 945 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 945 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 945 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 945 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 945 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 945 _ (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free Y 945 _ (termBelow_not_mem hY (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 950) 946 sM _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _)))) hsM e5
  simp only [Form.subst, show (947 : Nat) ≠ 946 by decide, show (948 : Nat) ≠ 946 by decide, show (949 : Nat) ≠ 946 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 946 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 946 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 946 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 946 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 946 _ (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free Y 946 _ (termBelow_not_mem hY (by omega)), term_subst_of_not_free YNext 946 _ (termBelow_not_mem hYN (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 950) 947 szM _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _))) hszM e6
  simp only [Form.subst, show (948 : Nat) ≠ 947 by decide, show (949 : Nat) ≠ 947 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 947 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 947 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 947 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 947 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 947 _ (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free Y 947 _ (termBelow_not_mem hY (by omega)), term_subst_of_not_free YNext 947 _ (termBelow_not_mem hYN (by omega)),
    term_subst_of_not_free sM 947 _ (termBelow_not_mem hsM (by omega))] at e7
  have e8 := allE_below (lo := 800) (hi := 950) 948 sW _
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _ _)) hsW e7
  simp only [Form.subst, show (949 : Nat) ≠ 948 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ _ 948 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free a 948 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 948 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 948 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 948 _ (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free Y 948 _ (termBelow_not_mem hY (by omega)), term_subst_of_not_free YNext 948 _ (termBelow_not_mem hYN (by omega)),
    term_subst_of_not_free sM 948 _ (termBelow_not_mem hsM (by omega)), term_subst_of_not_free szM 948 _ (termBelow_not_mem hszM (by omega))] at e8
  have e9 := allE_below (lo := 800) (hi := 950) 949 szW _ (hB9 _ _ _ _ _ _ _ _ _ _) hszW e8
  simp only [hBodySub _ _ _ _ _ _ _ _ _ _ 949 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free a 949 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free M 949 _ (termBelow_not_mem hM (by omega)),
    term_subst_of_not_free W 949 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free WNext 949 _ (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free Y 949 _ (termBelow_not_mem hY (by omega)), term_subst_of_not_free YNext 949 _ (termBelow_not_mem hYN (by omega)),
    term_subst_of_not_free sM 949 _ (termBelow_not_mem hsM (by omega)), term_subst_of_not_free szM 949 _ (termBelow_not_mem hszM (by omega)),
    term_subst_of_not_free sW 949 _ (termBelow_not_mem hsW (by omega))] at e9
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE (impE e9 hCa) hLim) hRM) hStep) hStW) hLt) hSSM) hSSW) hLe) hStWN

end Stair28ToHardy.WormLexPA

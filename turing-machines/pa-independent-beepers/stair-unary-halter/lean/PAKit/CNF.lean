import PAKit.CNFBase

/-!
# `RepeatOmegaO`, `TauO`, `PredSuccO`, `IsSuccO`, `FundO`, and `HardyRun`/`HaltsIn`/`H_Hardy`

Completes the shared PA-internal ordinal & Hardy hierarchy interface in `namespace PAKit.CNF`
on top of `PAKit.CNFBase` (`IsRawE0`, `CmpO`/`LtO`, `IsCNF`, `AppendO`, `AddO`).
-/
namespace PAKit.CNF

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn

set_option autoImplicit false

/-! ## 10. `RepeatOmegaO` and `TauO` -/

theorem repeatOmega_eval_subst (t : Term) :
    (repeatOmegaBody.eval (hornDerivable repeatOmegaBody)).subst hornV t =
    .or (.ex hv0 (.eq t (pair3T (.var hv0) .zero zeroO)))
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq t (pair3T (.var hv0) (.succ (.var hv1)) (consO (.var hv0) (.var hv2))))
                (RepeatOmegaO (.var hv0) (.var hv1) (.var hv2)))))) := by
  simp only [repeatOmegaBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), Form.subst, Term.subst, pair3T_subst, consO_subst,
    ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  rfl

theorem repeatOmegaO_congr {Γ : List Form} {e1 k1 g1 e2 k2 g2 : Term}
    (he1 : TermBelow 800 e1) (hk1 : TermBelow 800 k1) (hg1 : TermBelow 800 g1)
    (he2 : TermBelow 800 e2) (hk2 : TermBelow 800 k2) (hg2 : TermBelow 800 g2)
    (he : Prov Γ (.eq e1 e2)) (hk : Prov Γ (.eq k1 k2)) (hg : Prov Γ (.eq g1 g2))
    (h : Prov Γ (RepeatOmegaO e1 k1 g1)) : Prov Γ (RepeatOmegaO e2 k2 g2) :=
  hornDerivable_congr repeatOmegaBody_valid (termBelow_pair3T he1 hk1 hg1) (termBelow_pair3T he2 hk2 hg2)
    (pair3_congr he hk hg) h

theorem repeatOmegaO_zero {Γ : List Form} {e : Term} (he : TermBelow 800 e) :
    Prov Γ (RepeatOmegaO e .zero zeroO) := by
  refine horn_intro repeatOmegaBody_valid (termBelow_pair3T he (termBelow_zero 800) (termBelow_zeroO 800)) ?_
  rw [repeatOmega_eval_subst]
  refine orIL (exI hv0 e _ trivial ?_)
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv0 e (termBelow_not_mem he (by omega))]
  exact eqRefl _

theorem repeatOmegaO_succ_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2))
      (RepeatOmegaO (.var 0) (.succ (.var 1)) (consO (.var 0) (.var 2))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  refine horn_intro repeatOmegaBody_valid (termBelow_pair3T (termBelow_var (by omega))
    (termBelow_succ (termBelow_var (by omega))) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [repeatOmega_eval_subst]
  have hBi : ∀ a b c : Term, AllBoundIn 800 906
      (.and (.eq (pair3T (.var 0) (.succ (.var 1)) (consO (.var 0) (.var 2)))
                 (pair3T a (.succ b) (consO a c))) (RepeatOmegaO a b c)) := fun _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (repeatOmegaO_boundIn _ _ _)
  refine orIR ?_
  refine exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, pair3T_subst, consO_subst,
    repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    repeatOmegaO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show hv2 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (hBi _ _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst,
    repeatOmegaO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega]
  exact andI (eqRefl _) assumeHead

theorem repeatOmegaO_succ {Γ : List Form} {e k g : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg : TermBelow 800 g)
    (h : Prov Γ (RepeatOmegaO e k g)) : Prov Γ (RepeatOmegaO e (.succ k) (consO e g)) := by
  have hi := inst012 (Γ := Γ) repeatOmegaO_succ_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (repeatOmegaO_boundIn _ _ _)) he hk hg
  simp only [Form.subst, consO_subst,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 906) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE hi h

theorem repeatOmegaO_cases {Γ : List Form} {e k g : Term} {q : Form} (v1 v2 v3 : Nat)
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg : TermBelow 800 g)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars)
    (hve : v1 ∉ e.vars ∧ v2 ∉ e.vars ∧ v3 ∉ e.vars)
    (hvk : v1 ∉ k.vars ∧ v2 ∉ k.vars ∧ v3 ∉ k.vars)
    (hvg : v1 ∉ g.vars ∧ v2 ∉ g.vars ∧ v3 ∉ g.vars)
    (h : Prov Γ (RepeatOmegaO e k g))
    (hZero : Prov (.and (.eq k .zero) (.eq g zeroO) :: Γ) q)
    (hSucc : Prov (.and (.eq k (.succ (.var v2)))
                   (.and (.eq g (consO e (.var v3))) (RepeatOmegaO e (.var v2) (.var v3))) :: Γ) q) :
    Prov Γ q := by
  have he' := horn_elim repeatOmegaBody_valid (termBelow_pair3T he hk hg) h
  rw [repeatOmega_eval_subst] at he'
  refine orE he' ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andER (andEL hp)) (andER hp))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZero)
  · have hPnf : ∀ v, v < 800 → v ∉ e.vars → v ∉ k.vars → v ∉ g.vars →
        v ∉ (Form.and (.eq (pair3T e k g) (pair3T (.var hv0) (.succ (.var hv1)) (consO (.var hv0) (.var hv2))))
              (RepeatOmegaO (.var hv0) (.var hv1) (.var hv2))).freeVars := fun v hv he' hk' hg' =>
      not_mem_freeVars_and
        (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]; exact ⟨⟨he', hk', hg'⟩, by omega, by omega, by omega, by omega⟩)
        (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
    refine exE3_as hv0 hv1 hv2 v1 v2 v3 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (repeatOmegaO_boundIn _ _ _)) hvlt
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hve.1 hvk.1 hvg.1))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hve.2.1 hvk.2.1 hvg.2.1))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hve.2.2 hvk.2.2 hvg.2.2))))))) hvΓ.2.2⟩
      hvq ⟨hPnf v1 (by omega) hve.1 hvk.1 hvg.1, hPnf v2 (by omega) hve.2.1 hvk.2.1 hvg.2.1, hPnf v3 (by omega) hve.2.2 hvk.2.2 hvg.2.2⟩ ?_
    simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst,
      repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
      repeatOmegaO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
      term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
      term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
      term_subst_of_not_free e hv2 _ (termBelow_not_mem he (by omega)),
      term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free k hv2 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free g hv0 _ (termBelow_not_mem hg (by omega)),
      term_subst_of_not_free g hv1 _ (termBelow_not_mem hg (by omega)),
      term_subst_of_not_free g hv2 _ (termBelow_not_mem hg (by omega))]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hRep := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      he (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (andEL (andEL hp))) (eqRefl _) (eqRefl _) (andER assumeHead)
    exact cut (andI (andER (andEL hp)) (andI (eqTrans (andER hp) (consO_congr (eqSymm (andEL (andEL hp))) (eqRefl _))) hRep))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hSucc)

theorem repeatOmegaO_total_closed :
    Derives (.all 0 (.all 1 (.ex hv0 (RepeatOmegaO (.var 0) (.var 1) (.var hv0))))) := by
  refine allI 0 (freshInCtx_nil _) (indOn 1 (.ex hv0 (RepeatOmegaO (.var 0) (.var 1) (.var hv0))) (freshInCtx_nil _) ?_ ?_)
  · simp only [form_subst_ex_ne (show hv0 ≠ 1 by omega), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, show hv0 ≠ 1 by omega]
    refine exI hv0 zeroO _ (safe_of_boundIn_below (repeatOmegaO_boundIn _ _ _) (termBelow_zeroO 800)) ?_
    simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact repeatOmegaO_zero (termBelow_var (by omega))
  · simp only [form_subst_ex_ne (show hv0 ≠ 1 by omega), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, show hv0 ≠ 1 by omega]
    refine exE_as hv0 2 assumeHead (repeatOmegaO_boundIn _ _ _) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _)) (not_mem_freeVars_ex_self hv0 _)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])))) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]))))
      (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])) ?_
    simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
    refine exI hv0 (consO (.var 0) (.var 2)) _
      (safe_of_boundIn_below (repeatOmegaO_boundIn _ _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
    simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
    exact repeatOmegaO_succ (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead

theorem repeatOmegaO_total {Γ : List Form} {e k : Term} (he : TermBelow 800 e) (hk : TermBelow 800 k) :
    Prov Γ (.ex hv0 (RepeatOmegaO e k (.var hv0))) := by
  have hi := inst01 (Γ := Γ) repeatOmegaO_total_closed (allBoundIn_ex (by omega) (by omega) (repeatOmegaO_boundIn _ _ _)) he hk
  simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact hi

theorem repeatOmegaO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2))
      (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let P := Form.all 700 (.all 701 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 700))
    (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hMain : Derives (.all 0 (.all 1 P)) := by
    refine allI 0 (freshInCtx_nil _) (indOn 1 P (freshInCtx_nil _) ?_ ?_)
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 0) .zero (.var 701), RepeatOmegaO (.var 0) .zero (.var 700)],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he; exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
        simp [Form.freeVars, Term.vars]; omega
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) ?_
        (botE (negE (succNeZero (.var 11)) (eqSymm (andEL assumeHead))))
      refine repeatOmegaO_cases 20 21 22 (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 22 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (succNeZero (.var 21)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      have hPnf : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
        simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨h1 | (h2 | h3), hne701⟩, hne700⟩
        · have := (pair3T_vars _ _ _ v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · have := (pair3T_vars _ _ _ v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h2)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact hne700 rfl; exact hne701 rfl
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _)) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 701), RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 700), P],
          ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he; exact hPnf v hv
      have hQeq : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
        simp [Form.freeVars, Term.vars]; omega
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      have hC1nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.succ (.var 1)) (.succ (.var 11)))
                (.and (.eq (.var 700) (consO (.var 0) (.var 12))) (RepeatOmegaO (.var 0) (.var 11) (.var 12)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
      refine repeatOmegaO_cases 20 21 22 (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC1nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC1nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC1nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC1nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      haveP hR1 := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqRefl _) (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hR2 := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI1 := allE 700 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
          (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega)))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 22) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
        (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hI1
      simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega] at hI2
      exact eqTrans (andEL (andER (weakHead assumeHead)))
        (eqTrans (consO_congr (eqRefl _) (impE (impE hI2 hR1) hR2)) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega)))
    (allE_self 1 _ (allE_self 0 _ (ofDerives (Γ := []) hMain)))
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h1
  simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (2 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem repeatOmegaO_unique {Γ : List Form} {e k g1 g2 : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg1 : TermBelow 800 g1) (hg2 : TermBelow 800 g2)
    (h1 : Prov Γ (RepeatOmegaO e k g1)) (h2 : Prov Γ (RepeatOmegaO e k g2)) : Prov Γ (.eq g1 g2) := by
  have hi := inst0123 (Γ := Γ) repeatOmegaO_unique_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) he hk hg1 hg2
  simp only [Form.subst,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free g1 909 _ (termBelow_not_mem hg1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem repeatOmegaO_isCNF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (.var 0)) (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2)) (IsCNF (.var 2))))))) := by
  let P := Form.all 700 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 700)) (IsCNF (.var 700)))
  have hMain : Derives (.all 0 (.imp (IsCNF (.var 0)) (.all 1 P))) := by
    refine allI 0 (freshInCtx_nil _) (impI (indOn 1 P
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)) ?_ ?_))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 0) .zero (.var 700), IsCNF (.var 0)],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he; exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsCNF (.var 700)).freeVars := fun v hv =>
        hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy))
        (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (isCNF_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm (andER assumeHead)) isCNF_zero)
        (botE (negE (succNeZero (.var 11)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      have hPnf : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
        simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨h1 | h2, hne700⟩
        · have := (pair3T_vars _ _ _ v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · have := hornDerivable_freeVars isCNFBody_valid _ v h2; simp [Term.vars] at this; exact hne700 this
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _))) (impI ?_)
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 700), P, IsCNF (.var 0)],
          ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hPnf v hv
          · have he := List.mem_singleton.mp h2; subst he; exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      have hQnf : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsCNF (.var 700)).freeVars := fun v hv =>
        hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      have hQlow : AllFreeBelow 800 (IsCNF (.var 700)) := allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      haveP hRk := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI1 := allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (isCNF_boundIn _)) (termBelow_var (by omega)))
        (weakHead (weakHead assumeHead))
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), isCNF_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at hI1
      haveP hCNF12 := impE hI1 hRk
      have hC1nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.succ (.var 1)) (.succ (.var 11)))
                (.and (.eq (.var 700) (consO (.var 0) (.var 12))) (RepeatOmegaO (.var 0) (.var 11) (.var 12)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
      refine repeatOmegaO_cases 20 21 22 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC1nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC1nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC1nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC1nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega)))⟩
        ⟨hQnf 20 (Or.inl (by omega)), hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hRk ?_ ?_
      · exact isCNF_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqTrans (consO_congr (eqRefl _) (eqSymm (andER assumeHead))) (eqSymm (andEL (andER (weakHead assumeHead)))))
          (isCNF_omegaPow (termBelow_var (by omega)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      · exact isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (termBelow_var (by omega))
          (eqTrans (consO_congr (eqRefl _) (eqSymm (andEL (andER assumeHead)))) (eqSymm (andEL (andER (weakHead assumeHead)))))
          (isCNF_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (orIL (eqRefl _)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
            (isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
              (andEL (andER assumeHead)) (weakHead hCNF12)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  have hAll1 := impE (allE_self 0 _ (ofDerives (Γ := [IsCNF (.var 0)]) hMain)) assumeHead
  have h1 := allE 700 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (isCNF_boundIn _)) (termBelow_var (by omega)))
    (allE_self 1 _ hAll1)
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), isCNF_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem repeatOmegaO_isCNF {Γ : List Form} {e k g : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg : TermBelow 800 g)
    (h1 : Prov Γ (IsCNF e)) (h2 : Prov Γ (RepeatOmegaO e k g)) : Prov Γ (IsCNF g) := by
  have hi := inst012 (Γ := Γ) repeatOmegaO_isCNF_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (isCNF_boundIn _))) he hk hg
  simp only [Form.subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 906) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE (impE hi h1) h2

theorem repeatOmegaO_lt_omegaPow_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (LtO (.var 0) (.var 1))
      (.imp (RepeatOmegaO (.var 0) (.var 2) (.var 3)) (LtO (.var 3) (omegaPowO (.var 1))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have hCtx : ∀ f ∈ [RepeatOmegaO (.var 0) (.var 2) (.var 3), LtO (.var 0) (.var 1)], AllFreeBelow 4 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · have he := List.mem_singleton.mp h1; subst he
      exact allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 4))
  have hQ4 : AllFreeBelow 4 (LtO (.var 3) (omegaPowO (.var 1))) :=
    allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 4))
  refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    ⟨by omega, by omega, by omega⟩ (fun y hy => freshInCtx_of_below (N := 4) hCtx (by omega))
    (allFreeBelow_mono (by omega) hQ4)
    ⟨freshInCtx_of_below (N := 4) hCtx (by omega), freshInCtx_of_below (N := 4) hCtx (by omega), freshInCtx_of_below (N := 4) hCtx (by omega)⟩
    ⟨allFreeBelow_not_mem (N := 4) hQ4 (by omega), allFreeBelow_not_mem (N := 4) hQ4 (by omega), allFreeBelow_not_mem (N := 4) hQ4 (by omega)⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
  · exact cmpO_congr (termBelow_zeroO 800) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
      (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
      (eqSymm (andER assumeHead)) (eqRefl _) (eqRefl .zero) (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_zeroO 800))
  · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
      (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
      (eqSymm (andEL (andER assumeHead))) (eqRefl _) (eqRefl .zero)
      (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_zeroO 800) (weakHead (weakHead assumeHead)))

theorem repeatOmegaO_lt_omegaPow {Γ : List Form} {e e' k g : Term}
    (he : TermBelow 800 e) (he' : TermBelow 800 e') (hk : TermBelow 800 k) (hg : TermBelow 800 g)
    (hlt : Prov Γ (LtO e e')) (hrep : Prov Γ (RepeatOmegaO e k g)) : Prov Γ (LtO g (omegaPowO e')) := by
  have hi := inst0123 (Γ := Γ) repeatOmegaO_lt_omegaPow_closed
    (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))) he he' hk hg
  simp only [Form.subst, omegaPowO_subst,
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e' 908 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free e' 909 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE (impE hi hlt) hrep

/-! ### 10b. `TauO` (Ordinal Tower `τ(0) = 0, τ(k+1) = ω^{τ(k)}`) -/

theorem tau_eval_subst (t : Term) :
    (tauBody.eval (hornDerivable tauBody)).subst hornV t =
    .or (.eq t (pairT .zero zeroO))
        (.ex hv0 (.ex hv1
          (.and (.eq t (pairT (.succ (.var hv0)) (omegaPowO (.var hv1))))
                (TauO (.var hv0) (.var hv1))))) := by
  simp only [tauBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    Form.subst, Term.subst, pairT_subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
  rfl

theorem tauO_congr {Γ : List Form} {k1 a1 k2 a2 : Term}
    (hk1 : TermBelow 800 k1) (ha1 : TermBelow 800 a1)
    (hk2 : TermBelow 800 k2) (ha2 : TermBelow 800 a2)
    (hk : Prov Γ (.eq k1 k2)) (ha : Prov Γ (.eq a1 a2))
    (h : Prov Γ (TauO k1 a1)) : Prov Γ (TauO k2 a2) :=
  hornDerivable_congr tauBody_valid (termBelow_pairT hk1 ha1) (termBelow_pairT hk2 ha2) (pair_congr hk ha) h

theorem tauO_zero {Γ : List Form} : Prov Γ (TauO .zero zeroO) := by
  refine horn_intro tauBody_valid (termBelow_pairT (termBelow_zero 800) (termBelow_zeroO 800)) ?_
  rw [tau_eval_subst]; exact orIL (eqRefl _)

theorem tauO_succ_closed :
    Derives (.all 0 (.all 1 (.imp (TauO (.var 0) (.var 1)) (TauO (.succ (.var 0)) (omegaPowO (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  refine horn_intro tauBody_valid (termBelow_pairT (termBelow_succ (termBelow_var (by omega)))
    (termBelow_omegaPowO (termBelow_var (by omega)))) ?_
  rw [tau_eval_subst]
  have hBi : ∀ a b : Term, AllBoundIn 800 906
      (.and (.eq (pairT (.succ (.var 0)) (omegaPowO (.var 1))) (pairT (.succ a) (omegaPowO b))) (TauO a b)) := fun _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (tauO_boundIn _ _)
  refine orIR (exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _)) (termBelow_var (by omega))) ?_)
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, pairT_subst, omegaPowO_subst,
    tauO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (hBi _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, Form.subst, pairT_subst, omegaPowO_subst,
    tauO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega]
  exact andI (eqRefl _) assumeHead

theorem tauO_succ {Γ : List Form} {k a : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a)
    (h : Prov Γ (TauO k a)) : Prov Γ (TauO (.succ k) (omegaPowO a)) := by
  have hi := inst01 (Γ := Γ) tauO_succ_closed (allBoundIn_imp (tauO_boundIn _ _) (tauO_boundIn _ _)) hk ha
  simp only [Form.subst, omegaPowO_subst,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE hi h

theorem tauO_cases {Γ : List Form} {k a : Term} {q : Form} (v1 v2 : Nat)
    (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hv1Lt : v1 < 800) (hv2Lt : v2 < 800) (hvne : v1 ≠ v2)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars)
    (hv1k : v1 ∉ k.vars) (hv2k : v2 ∉ k.vars) (hv1a : v1 ∉ a.vars) (hv2a : v2 ∉ a.vars)
    (h : Prov Γ (TauO k a))
    (hZero : Prov (.and (.eq k .zero) (.eq a zeroO) :: Γ) q)
    (hSucc : Prov (.and (.eq k (.succ (.var v1))) (.and (.eq a (omegaPowO (.var v2))) (TauO (.var v1) (.var v2))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim tauBody_valid (termBelow_pairT hk ha) h
  rw [tau_eval_subst] at he
  refine orE he ?_ ?_
  · exact cut (pair_inj assumeHead) (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hZero)
  · have hPnf : ∀ v, v < 800 → v ∉ k.vars → v ∉ a.vars →
        v ∉ (Form.and (.eq (pairT k a) (pairT (.succ (.var hv0)) (omegaPowO (.var hv1)))) (TauO (.var hv0) (.var hv1))).freeVars := fun v hv hk' ha' =>
      not_mem_freeVars_and (by simp [Form.freeVars, pairT_vars, consO_vars, Term.vars]; exact ⟨⟨hk', ha'⟩, by omega, by omega⟩)
        (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
    refine exE2_as hv0 hv1 v1 v2 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (tauO_boundIn _ _)) hv1Lt hv2Lt hvne
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 hv1Lt hv1k hv1a))))) hv1Γ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 hv2Lt hv2k hv2a))))) hv2Γ)
      hv1q hv2q (hPnf v1 hv1Lt hv1k hv1a) (hPnf v2 hv2Lt hv2k hv2a) ?_
    simp only [form_subst_and, Form.subst, pairT_subst, omegaPowO_subst,
      tauO_subst (x := hv0) (Or.inl (by omega)), tauO_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega))]
    haveP hp := pair_inj (andEL assumeHead)
    exact cut (andI (andEL hp) (andI (andER hp) (andER assumeHead)))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hSucc)

theorem tauO_total_closed : Derives (.all 0 (.ex hv0 (TauO (.var 0) (.var hv0)))) := by
  refine indOn 0 (.ex hv0 (TauO (.var 0) (.var hv0))) (freshInCtx_nil _) ?_ ?_
  · simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), tauO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega]
    refine exI hv0 zeroO _ (safe_of_boundIn_below (tauO_boundIn _ _) (termBelow_zeroO 800)) ?_
    simp only [tauO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte]
    exact tauO_zero
  · simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), tauO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega]
    refine exE_as hv0 1 assumeHead (tauO_boundIn _ _) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _)) (not_mem_freeVars_ex_self hv0 _)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])))) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]))))
      (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) ?_
    simp only [tauO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    refine exI hv0 (omegaPowO (.var 1)) _ (safe_of_boundIn_below (tauO_boundIn _ _) (termBelow_omegaPowO (termBelow_var (by omega)))) ?_
    simp only [tauO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact tauO_succ (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead

theorem tauO_total {Γ : List Form} {k : Term} (hk : TermBelow 800 k) : Prov Γ (.ex hv0 (TauO k (.var hv0))) := by
  have hi := inst0 (Γ := Γ) tauO_total_closed (allBoundIn_ex (by omega) (by omega) (tauO_boundIn _ _)) hk
  simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), tauO_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hi
  exact hi

theorem tauO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (TauO (.var 0) (.var 1)) (.imp (TauO (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let P := Form.all 700 (.all 701 (.imp (TauO (.var 0) (.var 700)) (.imp (TauO (.var 0) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [TauO .zero (.var 701), TauO .zero (.var 700)], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he; exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
      have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
        simp [Form.freeVars, Term.vars]; omega
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      refine tauO_cases 10 11 (termBelow_zero 800) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQeq 10 (Or.inl (by omega))) (hQeq 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_
        (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
      refine tauO_cases 20 21 (termBelow_zero 800) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        (freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))))
        (freshInCtx_cons (by simp [Form.and, Form.freeVars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))))
        (hQeq 20 (Or.inl (by omega))) (hQeq 21 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (succNeZero (.var 20)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      have hPnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
        simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨h1 | (h2 | h3), hne701⟩, hne700⟩
        · have := (pairT_vars _ _ v).mp (hornDerivable_freeVars tauBody_valid _ v h1)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · have := (pairT_vars _ _ v).mp (hornDerivable_freeVars tauBody_valid _ v h2)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact hne700 rfl; exact hne701 rfl
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _)) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [TauO (.succ (.var 0)) (.var 701), TauO (.succ (.var 0)) (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he; exact hPnf v hv
      have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
        simp [Form.freeVars, Term.vars]; omega
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      refine tauO_cases 10 11 (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQeq 10 (Or.inl (by omega))) (hQeq 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
        (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      have hC1nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.succ (.var 0)) (.succ (.var 10)))
                (.and (.eq (.var 700) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)))
      refine tauO_cases 20 21 (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_cons (hC1nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        (freshInCtx_cons (hC1nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))))
        (freshInCtx_cons (hC1nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))))
        (hQeq 20 (Or.inl (by omega))) (hQeq 21 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
        (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hT1 := tauO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hT2 := tauO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI1 := allE 700 (.var 11) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
        (termBelow_var (by omega))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 21) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _)
        (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hI1
      simp only [Form.subst, tauO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega] at hI2
      exact eqTrans (andEL (andER (weakHead assumeHead)))
        (eqTrans (consO_congr (impE (impE hI2 hT1) hT2) (eqRefl _)) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _)
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h1
  simp only [Form.subst, tauO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem tauO_unique {Γ : List Form} {k a1 a2 : Term}
    (hk : TermBelow 800 k) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (h1 : Prov Γ (TauO k a1)) (h2 : Prov Γ (TauO k a2)) : Prov Γ (.eq a1 a2) := by
  have hi := inst012 (Γ := Γ) tauO_unique_closed
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_eq _ _ _ _))) hk ha1 ha2
  simp only [Form.subst,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)), tauO_subst (x := 2) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)), tauO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a1 908 _ (termBelow_not_mem ha1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem tauO_isCNF_closed : Derives (.all 0 (.all 1 (.imp (TauO (.var 0) (.var 1)) (IsCNF (.var 1))))) := by
  let P := Form.all 700 (.imp (TauO (.var 0) (.var 700)) (IsCNF (.var 700)))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsCNF (.var 700)).freeVars := fun v hv =>
        hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      refine tauO_cases 10 11 (termBelow_zero 800) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)) (freshInCtx_nil _))
        (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
        (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_nil _))
        (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_nil _))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
        (isCNF_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm (andER assumeHead)) isCNF_zero)
        (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      have hPnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
        simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨h1 | h2, hne700⟩
        · have := (pairT_vars _ _ v).mp (hornDerivable_freeVars tauBody_valid _ v h1)
          simp only [Term.vars, List.mem_singleton] at this; omega
        · have := hornDerivable_freeVars isCNFBody_valid _ v h2; simp [Term.vars] at this; exact hne700 this
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ f ∈ [TauO (.succ (.var 0)) (.var 700), P], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he; exact hPnf v hv
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsCNF (.var 700)).freeVars := fun v hv =>
        hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      refine tauO_cases 10 11 (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
        (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hT := tauO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI := allE 700 (.var 11) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _) (isCNF_boundIn _)) (termBelow_var (by omega)))
        (weakHead (weakHead assumeHead))
      simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)), isCNF_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at hI
      exact isCNF_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega))
        (eqSymm (andEL (andER assumeHead))) (isCNF_omegaPow (termBelow_var (by omega)) (impE hI hT))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (tauO_boundIn _ _) (isCNF_boundIn _)) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)), isCNF_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem tauO_isCNF {Γ : List Form} {k a : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a)
    (h : Prov Γ (TauO k a)) : Prov Γ (IsCNF a) := by
  have hi := inst01 (Γ := Γ) tauO_isCNF_closed (allBoundIn_imp (tauO_boundIn _ _) (isCNF_boundIn _)) hk ha
  simp only [Form.subst,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE hi h

/-! ## 11. `PredSuccO` and `IsSuccO` (Successor / Limit Classification) -/

theorem predSucc_eval_subst (t : Term) :
    (predSuccBody.eval (hornDerivable predSuccBody)).subst hornV t =
    .or (.eq t (pairT oneO zeroO))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (pairT (consO (.var hv0) (consO (.var hv1) (.var hv2))) (consO (.var hv0) (.var hv3))))
                (PredSuccO (consO (.var hv1) (.var hv2)) (.var hv3))))))) := by
  simp only [predSuccBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, Term.subst, pairT_subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  rfl

theorem predSuccO_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1)
    (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2))
    (h : Prov Γ (PredSuccO a1 b1)) : Prov Γ (PredSuccO a2 b2) :=
  hornDerivable_congr predSuccBody_valid (termBelow_pairT ha1 hb1) (termBelow_pairT ha2 hb2) (pair_congr ha hb) h

theorem predSuccO_one {Γ : List Form} : Prov Γ (PredSuccO oneO zeroO) := by
  refine horn_intro predSuccBody_valid (termBelow_pairT (termBelow_oneO 800) (termBelow_zeroO 800)) ?_
  rw [predSucc_eval_subst]; exact orIL (eqRefl _)

theorem predSuccO_cons_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (PredSuccO (consO (.var 1) (.var 2)) (.var 3))
      (PredSuccO (consO (.var 0) (consO (.var 1) (.var 2))) (consO (.var 0) (.var 3)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  refine horn_intro predSuccBody_valid (termBelow_pairT
    (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [predSucc_eval_subst]
  have hBi : ∀ a b c d : Term, AllBoundIn 800 906
      (.and (.eq (pairT (consO (.var 0) (consO (.var 1) (.var 2))) (consO (.var 0) (.var 3)))
                 (pairT (consO a (consO b c)) (consO a d))) (PredSuccO (consO b c) d)) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (predSuccO_boundIn _ _)
  refine orIR (exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _)))) (termBelow_var (by omega))) ?_)
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, pairT_subst, consO_subst,
    predSuccO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, pairT_subst, consO_subst, predSuccO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, pairT_subst, consO_subst,
    predSuccO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv2 by omega,
    show hv3 ≠ hv2 by omega]
  refine exI hv3 (.var 3) _ (safe_of_boundIn_below (hBi _ _ _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, Form.subst, pairT_subst, consO_subst, predSuccO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv3 by omega]
  exact andI (eqRefl _) assumeHead

theorem predSuccO_cons {Γ : List Form} {e1 e2 r b : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r) (hb : TermBelow 800 b)
    (h : Prov Γ (PredSuccO (consO e2 r) b)) : Prov Γ (PredSuccO (consO e1 (consO e2 r)) (consO e1 b)) := by
  have hi := inst0123 (Γ := Γ) predSuccO_cons_closed (allBoundIn_imp (predSuccO_boundIn _ _) (predSuccO_boundIn _ _)) he1 he2 hr hb
  simp only [Form.subst, consO_subst,
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)),
    predSuccO_subst (x := 2) (Or.inl (by omega)), predSuccO_subst (x := 3) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)),
    predSuccO_subst (x := 908) (Or.inr (by omega)), predSuccO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free e2 909 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi h

theorem predSuccO_cases {Γ : List Form} {a b : Term} {q : Form} (v1 v2 v3 v4 : Nat)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars ∧ v4 ∉ a.vars)
    (hvb : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars ∧ v4 ∉ b.vars)
    (h : Prov Γ (PredSuccO a b))
    (hOne : Prov (.and (.eq a oneO) (.eq b zeroO) :: Γ) q)
    (hCons : Prov (.and (.eq a (consO (.var v1) (consO (.var v2) (.var v3))))
                   (.and (.eq b (consO (.var v1) (.var v4))) (PredSuccO (consO (.var v2) (.var v3)) (.var v4))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim predSuccBody_valid (termBelow_pairT ha hb) h
  rw [predSucc_eval_subst] at he
  refine orE he ?_ ?_
  · exact cut (pair_inj assumeHead) (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hOne)
  · have hPnf : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars →
        v ∉ (Form.and (.eq (pairT a b) (pairT (consO (.var hv0) (consO (.var hv1) (.var hv2))) (consO (.var hv0) (.var hv3))))
              (PredSuccO (consO (.var hv1) (.var hv2)) (.var hv3))).freeVars := fun v hv ha' hb' =>
      not_mem_freeVars_and (by simp [Form.freeVars, pairT_vars, consO_vars, Term.vars]; exact ⟨⟨ha', hb'⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega⟩)
        (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega))
    refine exE4_as hv0 hv1 hv2 hv3 v1 v2 v3 v4 assumeHead
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (predSuccO_boundIn _ _)) hvlt
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓLow hv3 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega),
       allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1 hvb.1))))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1 hvb.2.1))))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1))))))))) hvΓ.2.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2))))))))) hvΓ.2.2.2⟩
      hvq ⟨hPnf v1 (by omega) hva.1 hvb.1, hPnf v2 (by omega) hva.2.1 hvb.2.1, hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1, hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2⟩ ?_
    simp only [form_subst_and, Form.subst, pairT_subst, consO_subst,
      predSuccO_subst (x := hv0) (Or.inl (by omega)), predSuccO_subst (x := hv1) (Or.inl (by omega)),
      predSuccO_subst (x := hv2) (Or.inl (by omega)), predSuccO_subst (x := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v1 ≠ hv3 by omega,
      show v2 ≠ hv2 by omega, show v2 ≠ hv3 by omega, show v3 ≠ hv3 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega))]
    haveP hp := pair_inj (andEL assumeHead)
    exact cut (andI (andEL hp) (andI (andER hp) (andER assumeHead)))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hCons)

theorem isSucc_eval_subst (t : Term) :
    (isSuccBody.eval (hornDerivable isSuccBody)).subst hornV t =
    .or (.eq t oneO)
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq t (consO (.var hv0) (consO (.var hv1) (.var hv2))))
                (IsSuccO (consO (.var hv1) (.var hv2))))))) := by
  simp only [isSuccBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), Form.subst, Term.subst, consO_subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  rfl

theorem isSuccO_congr {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (IsSuccO a)) : Prov Γ (IsSuccO b) :=
  hornDerivable_congr isSuccBody_valid ha hb heq h

theorem isSuccO_one {Γ : List Form} : Prov Γ (IsSuccO oneO) := by
  refine horn_intro isSuccBody_valid (termBelow_oneO 800) ?_
  rw [isSucc_eval_subst]; exact orIL (eqRefl oneO)

theorem isSuccO_cons_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsSuccO (consO (.var 1) (.var 2)))
      (IsSuccO (consO (.var 0) (consO (.var 1) (.var 2)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  refine horn_intro isSuccBody_valid (termBelow_consO (termBelow_var (by omega))
    (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
  rw [isSucc_eval_subst]
  have hBi : ∀ a b c : Term, AllBoundIn 800 906
      (.and (.eq (consO (.var 0) (consO (.var 1) (.var 2))) (consO a (consO b c))) (IsSuccO (consO b c))) := fun _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (isSuccO_boundIn _)
  refine orIR (exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hBi _ _ _))) (termBelow_var (by omega))) ?_)
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, consO_subst, isSuccO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega]
  refine exI hv1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hBi _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, consO_subst,
    isSuccO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show hv2 ≠ hv1 by omega]
  refine exI hv2 (.var 2) _ (safe_of_boundIn_below (hBi _ _ _) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, Form.subst, consO_subst, isSuccO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega]
  exact andI (eqRefl _) assumeHead

theorem isSuccO_cons {Γ : List Form} {e1 e2 r : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r)
    (h : Prov Γ (IsSuccO (consO e2 r))) : Prov Γ (IsSuccO (consO e1 (consO e2 r))) := by
  have hi := inst012 (Γ := Γ) isSuccO_cons_closed (allBoundIn_imp (isSuccO_boundIn _) (isSuccO_boundIn _)) he1 he2 hr
  simp only [Form.subst, consO_subst,
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)),
    isSuccO_subst (x := 2) (Or.inl (by omega)), isSuccO_subst (x := 906) (Or.inr (by omega)),
    isSuccO_subst (x := 907) (Or.inr (by omega)), isSuccO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 _ (termBelow_not_mem he2 (by omega))] at hi
  exact impE hi h

theorem isSuccO_cases {Γ : List Form} {a : Term} {q : Form} (v1 v2 v3 : Nat)
    (ha : TermBelow 800 a) (hvlt : v1 < v2 ∧ v2 < v3 ∧ v3 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars)
    (h : Prov Γ (IsSuccO a))
    (hOne : Prov (.eq a oneO :: Γ) q)
    (hCons : Prov (.and (.eq a (consO (.var v1) (consO (.var v2) (.var v3))))
                        (IsSuccO (consO (.var v2) (.var v3))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim isSuccBody_valid ha h
  rw [isSucc_eval_subst] at he
  refine orE he hOne ?_
  have hPnf : ∀ v, v < 800 → v ∉ a.vars →
      v ∉ (Form.and (.eq a (consO (.var hv0) (consO (.var hv1) (.var hv2)))) (IsSuccO (consO (.var hv1) (.var hv2)))).freeVars := fun v hv ha' =>
    not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; exact ⟨ha', by omega, by omega, by omega⟩)
      (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega))
  refine exE3_as hv0 hv1 hv2 v1 v2 v3 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (isSuccO_boundIn _)) hvlt
    ⟨freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓLow hv0 (by omega)),
     freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓLow hv1 (by omega)),
     freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓLow hv2 (by omega))⟩
    ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
    ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1))))))) hvΓ.1,
     freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1))))))) hvΓ.2.1,
     freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2))))))) hvΓ.2.2⟩
    hvq ⟨hPnf v1 (by omega) hva.1, hPnf v2 (by omega) hva.2.1, hPnf v3 (by omega) hva.2.2⟩ ?_
  simp only [form_subst_and, Form.subst, consO_subst,
    isSuccO_subst (x := hv0) (Or.inl (by omega)), isSuccO_subst (x := hv1) (Or.inl (by omega)),
    isSuccO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
    show v1 ≠ hv1 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
    term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega))]
  exact weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hCons

theorem isSuccO_not_zero_closed : Derives (.neg (IsSuccO zeroO)) := by
  refine negI (isSuccO_cases 10 11 12 (termBelow_zeroO 800) ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars])) (freshInCtx_nil _))
    (allFreeBelow_eq (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)))
    ⟨freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars])) (freshInCtx_nil _),
     freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars])) (freshInCtx_nil _),
     freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars])) (freshInCtx_nil _)⟩
    ⟨by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
    (negE (consO_ne_zero zeroO zeroO) (eqSymm assumeHead))
    (negE (consO_ne_zero (.var 10) (consO (.var 11) (.var 12))) (eqSymm (andEL assumeHead))))

theorem isSuccO_not_zero {Γ : List Form} : Prov Γ (.neg (IsSuccO zeroO)) := ofDerives isSuccO_not_zero_closed

theorem isSuccO_not_omegaPow_pos_closed :
    Derives (.all 0 (.all 1 (.neg (IsSuccO (omegaPowO (consO (.var 0) (.var 1))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (negI ?_))
  have hH2 : AllFreeBelow 2 (IsSuccO (omegaPowO (consO (.var 0) (.var 1)))) :=
    allFreeBelow_horn isSuccBody_valid (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine isSuccO_cases 10 11 12 (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
    ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _))
    (allFreeBelow_eq (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)))
    ⟨freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _),
     freshInCtx_cons (allFreeBelow_not_mem (N := 2) hH2 (by omega)) (freshInCtx_nil _)⟩
    ⟨by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars]⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩ assumeHead
    (negE (consO_ne_zero (.var 0) (.var 1)) (andEL (consO_inj assumeHead)))
    (negE (consO_ne_zero (.var 11) (.var 12)) (eqSymm (andER (consO_inj (andEL assumeHead)))))

theorem isSuccO_not_omegaPow_pos {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r) :
    Prov Γ (.neg (IsSuccO (omegaPowO (consO e r)))) := by
  have hi := inst01 (Γ := Γ) isSuccO_not_omegaPow_pos_closed (allBoundIn_neg (isSuccO_boundIn _)) he hr
  simp only [Form.subst, consO_subst,
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)),
    isSuccO_subst (x := 906) (Or.inr (by omega)), isSuccO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact hi

theorem predSuccO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (PredSuccO (.var 0) (.var 1)) (.imp (PredSuccO (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let F := Form.all 700 (.all 701 (.imp (PredSuccO (.var 0) (.var 700)) (.imp (PredSuccO (.var 0) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨h1 | (h2 | h3), hne701⟩
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; rcases h3 with rfl | rfl; exact Or.inl rfl; exact absurd rfl hne701
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_)))
    have hCtx : ∀ f ∈ [PredSuccO (.var 0) (.var 701), PredSuccO (.var 0) (.var 700),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQeq : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    refine predSuccO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQeq 10 (Or.inl (by omega)), hQeq 11 (Or.inl (by omega)), hQeq 12 (Or.inl (by omega)), hQeq 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead) ?_ ?_
    · refine predSuccO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (by simp [Form.and, Form.freeVars, consO_vars, Term.vars]) (fun f hf => hCtx f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 21) (.var 22)) (andER (consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))))
    · have hC2nf : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
                (.and (.eq (.var 700) (consO (.var 10) (.var 13))) (PredSuccO (consO (.var 11) (.var 12)) (.var 13)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega)))
      refine predSuccO_cases 20 21 22 23 (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC2nf y (Or.inr hy)) (fun f hf => hCtx f hf y (Or.inr hy))) hQlow
        ⟨freshInCtx_cons (hC2nf 20 (Or.inl (by omega))) (fun f hf => hCtx f hf 20 (Or.inl (by omega))),
         freshInCtx_cons (hC2nf 21 (Or.inl (by omega))) (fun f hf => hCtx f hf 21 (Or.inl (by omega))),
         freshInCtx_cons (hC2nf 22 (Or.inl (by omega))) (fun f hf => hCtx f hf 22 (Or.inl (by omega))),
         freshInCtx_cons (hC2nf 23 (Or.inl (by omega))) (fun f hf => hCtx f hf 23 (Or.inl (by omega)))⟩
        ⟨hQeq 20 (Or.inl (by omega)), hQeq 21 (Or.inl (by omega)), hQeq 22 (Or.inl (by omega)), hQeq 23 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 11) (.var 12)) (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))) ?_
      haveP hEqA := consO_inj (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))
      haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, predSuccO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 700 (.var 13) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
        (termBelow_var (by omega))) hIH
      simp only [Form.subst, consO_subst, predSuccO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (11 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 23) _ (safe_of_boundIn_below (allBoundIn_imp (predSuccO_boundIn _ _)
        (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hI1
      simp only [Form.subst, consO_subst, predSuccO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega, show (13 : Nat) ≠ 701 by omega] at hI2
      haveP hP2 := predSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (andER hEqA) (eqRefl _) (andER (andER assumeHead))
      exact eqTrans (andEL (andER (weakHead assumeHead)))
        (eqTrans (consO_congr (eqSymm (andEL hEqA)) (impE (impE hI2 (andER (andER (weakHead assumeHead)))) hP2)) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, predSuccO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (predSuccO_boundIn _ _)
    (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h1
  simp only [Form.subst, predSuccO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem predSuccO_unique {Γ : List Form} {a b1 b2 : Term}
    (ha : TermBelow 800 a) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (PredSuccO a b1)) (h2 : Prov Γ (PredSuccO a b2)) : Prov Γ (.eq b1 b2) := by
  have hi := inst012 (Γ := Γ) predSuccO_unique_closed
    (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha hb1 hb2
  simp only [Form.subst,
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)), predSuccO_subst (x := 2) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)), predSuccO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b1 908 _ (termBelow_not_mem hb1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem predSuccO_to_isSuccO_closed :
    Derives (.all 0 (.all 1 (.imp (PredSuccO (.var 0) (.var 1)) (IsSuccO (.var 0))))) := by
  let F := Form.all 700 (.imp (PredSuccO (.var 0) (.var 700)) (IsSuccO (.var 0)))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (predSuccO_boundIn _ _) (isSuccO_boundIn _)))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := hornDerivable_freeVars isSuccBody_valid _ z h2; simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)
    have hCtx : ∀ f ∈ [PredSuccO (.var 0) (.var 700), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
      · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsSuccO (.var 0)).freeVars := fun v hv =>
      hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega)
    refine predSuccO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy))
      (allFreeBelow_horn isSuccBody_valid (termBelow_var (by omega)))
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
      (isSuccO_congr (termBelow_oneO 800) (termBelow_var (by omega)) (eqSymm (andEL assumeHead)) isSuccO_one) ?_
    haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
    haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
    simp only [F, Form.subst, predSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega] at hIH
    haveP hI1 := allE 700 (.var 13) _ (safe_of_boundIn_below (allBoundIn_imp (predSuccO_boundIn _ _) (isSuccO_boundIn _)) (termBelow_var (by omega))) hIH
    simp only [Form.subst, consO_subst, predSuccO_subst (x := 700) (Or.inl (by omega)), isSuccO_subst (x := 700) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (11 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hI1
    exact isSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
      (termBelow_var (by omega)) (eqSymm (andEL assumeHead))
      (isSuccO_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (impE hI1 (andER (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (predSuccO_boundIn _ _) (isSuccO_boundIn _)) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, predSuccO_subst (x := 700) (Or.inl (by omega)), isSuccO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem predSuccO_to_isSuccO {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (PredSuccO a b)) : Prov Γ (IsSuccO a) := by
  have hi := inst01 (Γ := Γ) predSuccO_to_isSuccO_closed (allBoundIn_imp (predSuccO_boundIn _ _) (isSuccO_boundIn _)) ha hb
  simp only [Form.subst,
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)),
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)),
    isSuccO_subst (x := 906) (Or.inr (by omega)), isSuccO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem isSuccO_to_ex_predSuccO_closed :
    Derives (.all 0 (.imp (IsSuccO (.var 0)) (.ex hv0 (PredSuccO (.var 0) (.var hv0))))) := by
  let F := Form.imp (IsSuccO (.var 0)) (.ex hv0 (PredSuccO (.var 0) (.var hv0)))
  have hBF : ValidIndBound F := validIndBound_of_boundIn
    (allBoundIn_imp (isSuccO_boundIn _) (allBoundIn_ex (by omega) (by omega) (predSuccO_boundIn _ _)))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_imp (allFreeBelow_horn isSuccBody_valid (termBelow_var (by omega)))
    (allFreeBelow_ex fun z hz => by
      have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z hz)
      simp only [Term.vars, List.mem_singleton] at this; omega)
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  have hCtx : ∀ f ∈ [IsSuccO (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 1 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn isSuccBody_valid (termBelow_var (by omega))
    · have he := List.mem_singleton.mp h1; subst he; exact hIHLow
  have hQ1 : AllFreeBelow 1 (.ex hv0 (PredSuccO (.var 0) (.var hv0))) := allFreeBelow_ex fun z hz => by
    have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z hz)
    simp only [Term.vars, List.mem_singleton] at this; omega
  refine isSuccO_cases 10 11 12 (termBelow_var (by omega)) ⟨by omega, by omega, by omega⟩
    (fun y hy => freshInCtx_of_below (N := 1) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ1)
    ⟨freshInCtx_of_below (N := 1) hCtx (by omega), freshInCtx_of_below (N := 1) hCtx (by omega), freshInCtx_of_below (N := 1) hCtx (by omega)⟩
    ⟨allFreeBelow_not_mem (N := 1) hQ1 (by omega), allFreeBelow_not_mem (N := 1) hQ1 (by omega), allFreeBelow_not_mem (N := 1) hQ1 (by omega)⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
  · refine exI hv0 zeroO _ (safe_of_boundIn_below (predSuccO_boundIn _ _) (termBelow_zeroO 800)) ?_
    simp only [predSuccO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact predSuccO_congr (termBelow_oneO 800) (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_zeroO 800)
      (eqSymm assumeHead) (eqRefl zeroO) predSuccO_one
  · haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
    haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
    simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
      isSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hIH
    haveP hEx := impE hIH (andER assumeHead)
    have hC1nf : ∀ v, 13 ≤ v → v ∉ (Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
        (IsSuccO (consO (.var 11) (.var 12)))).freeVars := fun v hv =>
      not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
        (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega))
    refine exE_as hv0 13 hEx (predSuccO_boundIn _ _) (by omega)
      (freshInCtx_cons (hC1nf hv0 (by omega)) (freshInCtx_of_below (N := 1) hCtx (by omega))) (not_mem_freeVars_ex_self hv0 _)
      (freshInCtx_cons (hC1nf 13 (by omega)) (freshInCtx_of_below (N := 1) hCtx (by omega))) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
      (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars])) ?_
    simp only [predSuccO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
      show (11 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega]
    refine exI hv0 (consO (.var 10) (.var 13)) _
      (safe_of_boundIn_below (predSuccO_boundIn _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
    simp only [predSuccO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact predSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
      (predSuccO_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)

theorem isSuccO_to_ex_predSuccO {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (h : Prov Γ (IsSuccO a)) :
    Prov Γ (.ex hv0 (PredSuccO a (.var hv0))) := by
  have hi := inst0 (Γ := Γ) isSuccO_to_ex_predSuccO_closed
    (allBoundIn_imp (isSuccO_boundIn _) (allBoundIn_ex (by omega) (by omega) (predSuccO_boundIn _ _))) ha
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
    isSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hi
  exact impE hi h

theorem isCNF_cons_of_lt_tail {Γ : List Form} {e t t' : Term}
    (he : TermBelow 800 e) (ht : TermBelow 800 t) (ht' : TermBelow 800 t')
    (h1 : Prov Γ (IsCNF (consO e t))) (h2 : Prov Γ (IsCNF t')) (hlt : Prov Γ (LtO t' t)) :
    Prov Γ (IsCNF (consO e t')) := by
  -- Prove closed over 0, 1, 2 for clean case splits!
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (consO (.var 0) (.var 1)))
      (.imp (IsCNF (.var 2)) (.imp (LtO (.var 2) (.var 1)) (IsCNF (consO (.var 0) (.var 2))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [LtO (.var 2) (.var 1), IsCNF (.var 2), IsCNF (consO (.var 0) (.var 1))], AllFreeBelow 3 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 3))
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
        · have he' := List.mem_singleton.mp h2; subst he'
          exact allFreeBelow_horn isCNFBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQ3 : AllFreeBelow 3 (IsCNF (consO (.var 0) (.var 2))) :=
      allFreeBelow_horn isCNFBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 3) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ3)
      (freshInCtx_of_below (N := 3) hCtx (by omega)) (freshInCtx_of_below (N := 3) hCtx (by omega))
      (allFreeBelow_not_mem (N := 3) hQ3 (by omega)) (allFreeBelow_not_mem (N := 3) hQ3 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars])
      (isCNF_to_raw (termBelow_var (by omega)) (weakHead assumeHead)) ?_ ?_
    · exact isCNF_congr (termBelow_omegaPowO (termBelow_var (by omega)))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (consO_congr (eqRefl _) (eqSymm assumeHead))
        (isCNF_omegaPow (termBelow_var (by omega)) (andEL (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead (weakHead assumeHead))))))
    · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 2) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
          LtO (.var 2) (.var 1), IsCNF (.var 2), IsCNF (consO (.var 0) (.var 1))], AllFreeBelow 12 f := by
        intro f hf; rcases List.mem_cons.mp hf with rfl | h'
        · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
            (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
        · exact allFreeBelow_mono (by omega) (hCtx f h')
      refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ3)
        (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
        (allFreeBelow_not_mem (N := 3) hQ3 (by omega)) (allFreeBelow_not_mem (N := 3) hQ3 (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (andER (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · exact botE (negE (ltO_zero_neg (termBelow_var (by omega)))
          (cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zero 800) (eqRefl _) assumeHead (eqRefl .zero) (weakHead (weakHead assumeHead))))
      · haveP hLtCC := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (andEL (weakHead assumeHead)) (andEL assumeHead) (eqRefl .zero) (weakHead (weakHead assumeHead))
        haveP hLe10_12 : LeO (.var 10) (.var 12) :=
          orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hLtCC)
            (orIL assumeHead) (orIR (andEL assumeHead))
        haveP hCNFcc := isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hLe12_0 : LeO (.var 12) (.var 0) :=
          orE (isCNF_cons_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFcc)
            (orIR (eqSymm assumeHead)) (orIL assumeHead)
        haveP hGe0_10 : .or (.eq (.var 0) (.var 10)) (LtO (.var 10) (.var 0)) :=
          orE (leO_trans (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hLe10_12 hLe12_0)
            (orIR assumeHead) (orIL (eqSymm assumeHead))
        exact isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (consO_congr (eqRefl _) (eqSymm (andEL (weakHead assumeHead))))
          (isCNF_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            hGe0_10 (andEL (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
              (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))
  have hi := inst012 (Γ := Γ) hClosed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _) (isCNF_boundIn _)))) he ht ht'
  simp only [Form.subst, consO_subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free t 908 _ (termBelow_not_mem ht (by omega))] at hi
  exact impE (impE (impE hi h1) h2) hlt

theorem predSuccO_props_closed :
    Derives (.all 0 (.all 1 (.imp (IsCNF (.var 0)) (.imp (PredSuccO (.var 0) (.var 1))
      (.and (IsCNF (.var 1)) (LtO (.var 1) (.var 0))))))) := by
  let F := Form.all 700 (.imp (IsCNF (.var 0)) (.imp (PredSuccO (.var 0) (.var 700))
    (.and (IsCNF (.var 700)) (LtO (.var 700) (.var 0)))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (predSuccO_boundIn _ _)
      (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _)))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Form.and] at hz
    rcases hz with h1 | (h2 | (h3 | h4))
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h3; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h4)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))
    have hCtx : ∀ f ∈ [PredSuccO (.var 0) (.var 700), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.and (IsCNF (.var 700)) (LtO (.var 700) (.var 0))).freeVars := fun v hv =>
      not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
    have hQlow : AllFreeBelow 800 (.and (IsCNF (.var 700)) (LtO (.var 700) (.var 0))) :=
      allFreeBelow_and (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)))
    refine predSuccO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
    · exact andI (isCNF_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm (andER assumeHead)) isCNF_zero)
        (cmpO_congr (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andER assumeHead)) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
    · haveP hCNF0 := isCNF_congr (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (andEL assumeHead) (weakHead (weakHead assumeHead))
      haveP hCNF_inv := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hCNF0
      haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead assumeHead)))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, form_subst_and, isCNF_subst (x := 0) (Or.inl (by omega)),
        predSuccO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 700 (.var 13) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _)
        (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _)))) (termBelow_var (by omega))) hIH
      simp only [Form.subst, form_subst_and, consO_subst, isCNF_subst (x := 700) (Or.inl (by omega)),
        predSuccO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (11 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hI1
      haveP hRes := impE (impE hI1 (andER hCNF_inv)) (andER (andER assumeHead))
      refine andI
        (isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqSymm (andEL (andER assumeHead)))
          (isCNF_cons_of_lt_tail (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_var (by omega)) hCNF0 (andEL hRes) (andER hRes)))
        (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (andER assumeHead))) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (isCNF_to_raw (termBelow_var (by omega)) (andEL hCNF_inv)) (andER hRes)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _)
    (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _)))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_and, isCNF_subst (x := 700) (Or.inl (by omega)),
    predSuccO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem predSuccO_props {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsCNF a)) (h2 : Prov Γ (PredSuccO a b)) : Prov Γ (.and (IsCNF b) (LtO b a)) := by
  have hi := inst01 (Γ := Γ) predSuccO_props_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _)))) ha hb
  simp only [Form.subst, form_subst_and,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ## 12. Fundamental Sequence (`FundO`) -/

private theorem exE_as_out {Γ : List Form} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p))
    (hBp : AllBoundIn 800 906 p) (hvOut : v < 800 ∨ 906 ≤ v)
    (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hvΓ : FreshInCtx v Γ) (hvq : v ∉ q.freeVars) (hvp : v ∉ p.freeVars)
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q := by
  refine exE y hyΓ hyq hex ?_
  have hExV : Prov (p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp hvΓ) hvq hExV ?_
  have hSub : Prov (.eq (.var v) (.var y) :: p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p
      (safe_self y p) (safe_of_boundIn_outside hBp (fun z hz => by simp [Term.vars] at hz; subst hz; exact hvOut))
      (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hbody)

theorem fund_eval_subst (t : Term) :
    (fundBody.eval (hornDerivable fundBody)).subst hornV t =
      .or (.ex hv0 (.eq t (pair3T zeroO (.var hv0) zeroO)))
      (.or (.ex hv0 (.eq t (pair3T oneO (.var hv0) zeroO)))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
             (.and (.eq t (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (.var hv4)))
             (.and (PredSuccO (consO (.var hv0) (.var hv1)) (.var hv3))
                   (RepeatOmegaO (.var hv3) (.succ (.var hv2)) (.var hv4)))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
             (.and (.eq t (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (omegaPowO (.var hv3))))
             (.and (.neg (IsSuccO (consO (.var hv0) (.var hv1))))
                   (FundO (consO (.var hv0) (.var hv1)) (.var hv2) (.var hv3))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
             (.and (.eq t (pair3T (consO (.var hv0) (consO (.var hv1) (.var hv2))) (.var hv3) (consO (.var hv0) (.var hv4))))
                   (FundO (consO (.var hv1) (.var hv2)) (.var hv3) (.var hv4))))))))))) := by
  simp only [fundBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), Form.subst,
    pair3T_subst, consO_subst,
    predSuccO_subst (x := hornV) (Or.inl (by omega)),
    repeatOmegaO_subst (x := hornV) (Or.inl (by omega)),
    isSuccO_subst (x := hornV) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega]
  rfl

theorem fundO_congr {Γ : List Form} {a1 x1 b1 a2 x2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hx1 : TermBelow 800 x1) (hb1 : TermBelow 800 b1)
    (ha2 : TermBelow 800 a2) (hx2 : TermBelow 800 x2) (hb2 : TermBelow 800 b2)
    (ha : Prov Γ (.eq a1 a2)) (hx : Prov Γ (.eq x1 x2)) (hb : Prov Γ (.eq b1 b2))
    (h : Prov Γ (FundO a1 x1 b1)) : Prov Γ (FundO a2 x2 b2) :=
  hornDerivable_congr fundBody_valid (termBelow_pair3T ha1 hx1 hb1) (termBelow_pair3T ha2 hx2 hb2)
    (pair3_congr ha hx hb) h

theorem fundO_zero {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (FundO zeroO x zeroO) := by
  refine horn_intro fundBody_valid (termBelow_pair3T (termBelow_zeroO 800) hx (termBelow_zeroO 800)) ?_
  rw [fund_eval_subst]
  refine orIL (exI hv0 x _ trivial ?_)
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega))]
  exact eqRefl _

theorem fundO_one {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (FundO oneO x zeroO) := by
  refine horn_intro fundBody_valid (termBelow_pair3T (termBelow_oneO 800) hx (termBelow_zeroO 800)) ?_
  rw [fund_eval_subst]
  refine orIR (orIL (exI hv0 x _ trivial ?_))
  simp only [Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega))]
  exact eqRefl _

theorem fundO_omegaPow_succ {Γ : List Form} {e1 e2 x p b : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hx : TermBelow 800 x)
    (hp : TermBelow 800 p) (hb : TermBelow 800 b)
    (hps : Prov Γ (PredSuccO (consO e1 e2) p))
    (hrep : Prov Γ (RepeatOmegaO p (.succ x) b)) :
    Prov Γ (FundO (omegaPowO (consO e1 e2)) x b) := by
  refine horn_intro fundBody_valid
    (termBelow_pair3T (termBelow_omegaPowO (termBelow_consO he1 he2)) hx hb) ?_
  rw [fund_eval_subst]
  refine orIR (orIR (orIL ?_))
  have hB0 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x b)
      (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (.var hv4)))
      (.and (PredSuccO (consO (.var hv0) (.var hv1)) (.var hv3)) (RepeatOmegaO (.var hv3) (.succ (.var hv2)) (.var hv4)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))
  refine exI hv0 e1 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB0)))) he1) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega),
    form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), pair3T_subst, consO_subst,
    predSuccO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free e1 hv0 e1 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv0 e1 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv0 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b hv0 e1 (termBelow_not_mem hb (by omega))]
  have hB1 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x b)
      (pair3T (omegaPowO (consO e1 (.var hv1))) (.var hv2) (.var hv4)))
      (.and (PredSuccO (consO e1 (.var hv1)) (.var hv3)) (RepeatOmegaO (.var hv3) (.succ (.var hv2)) (.var hv4)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))
  refine exI hv1 e2 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) hB1))) he2) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega),
    form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    pair3T_subst, consO_subst,
    predSuccO_subst (x := hv1) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free e1 hv1 e2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv1 e2 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv1 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b hv1 e2 (termBelow_not_mem hb (by omega))]
  have hB2 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x b)
      (pair3T (omegaPowO (consO e1 e2)) (.var hv2) (.var hv4)))
      (.and (PredSuccO (consO e1 e2) (.var hv3)) (RepeatOmegaO (.var hv3) (.succ (.var hv2)) (.var hv4)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))
  refine exI hv2 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB2)) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    form_subst_ex_ne (show hv4 ≠ hv2 by omega), pair3T_subst, consO_subst,
    predSuccO_subst (x := hv2) (Or.inl (by omega)), repeatOmegaO_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free e1 hv2 x (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv2 x (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv2 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b hv2 x (termBelow_not_mem hb (by omega))]
  have hB3 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x b)
      (pair3T (omegaPowO (consO e1 e2)) x (.var hv4)))
      (.and (PredSuccO (consO e1 e2) (.var hv3)) (RepeatOmegaO (.var hv3) (.succ x) (.var hv4)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))
  refine exI hv3 p _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) hB3) hp) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
    pair3T_subst, consO_subst,
    predSuccO_subst (x := hv3) (Or.inl (by omega)), repeatOmegaO_subst (x := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega,
    term_subst_of_not_free e1 hv3 p (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv3 p (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv3 p (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b hv3 p (termBelow_not_mem hb (by omega))]
  refine exI hv4 b _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))) hb) ?_
  simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
    predSuccO_subst (x := hv4) (Or.inl (by omega)), repeatOmegaO_subst (x := hv4) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free e1 hv4 b (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv4 b (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv4 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free p hv4 b (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free b hv4 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) (andI hps hrep)

theorem fundO_omegaPow_lim {Γ : List Form} {e1 e2 x e' : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hx : TermBelow 800 x) (he' : TermBelow 800 e')
    (hn : Prov Γ (.neg (IsSuccO (consO e1 e2))))
    (hf : Prov Γ (FundO (consO e1 e2) x e')) :
    Prov Γ (FundO (omegaPowO (consO e1 e2)) x (omegaPowO e')) := by
  refine horn_intro fundBody_valid
    (termBelow_pair3T (termBelow_omegaPowO (termBelow_consO he1 he2)) hx (termBelow_omegaPowO he')) ?_
  rw [fund_eval_subst]
  refine orIR (orIR (orIR (orIL ?_)))
  have hB0 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x (omegaPowO e'))
      (pair3T (omegaPowO (consO (.var hv0) (.var hv1))) (.var hv2) (omegaPowO (.var hv3))))
      (.and (.neg (IsSuccO (consO (.var hv0) (.var hv1)))) (FundO (consO (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (isSuccO_boundIn _)) (fundO_boundIn _ _ _))
  refine exI hv0 e1 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB0))) he1) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega),
    form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    pair3T_subst, consO_subst,
    isSuccO_subst (x := hv0) (Or.inl (by omega)), fundO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free e1 hv0 e1 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv0 e1 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv0 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e' hv0 e1 (termBelow_not_mem he' (by omega))]
  have hB1 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x (omegaPowO e'))
      (pair3T (omegaPowO (consO e1 (.var hv1))) (.var hv2) (omegaPowO (.var hv3))))
      (.and (.neg (IsSuccO (consO e1 (.var hv1)))) (FundO (consO e1 (.var hv1)) (.var hv2) (.var hv3)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (isSuccO_boundIn _)) (fundO_boundIn _ _ _))
  refine exI hv1 e2 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB1)) he2) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega),
    form_subst_ex_ne (show hv3 ≠ hv1 by omega), pair3T_subst, consO_subst,
    isSuccO_subst (x := hv1) (Or.inl (by omega)), fundO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free e1 hv1 e2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv1 e2 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv1 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e' hv1 e2 (termBelow_not_mem he' (by omega))]
  have hB2 : AllBoundIn 800 906 (.and (.eq (pair3T (omegaPowO (consO e1 e2)) x (omegaPowO e'))
      (pair3T (omegaPowO (consO e1 e2)) (.var hv2) (omegaPowO (.var hv3))))
      (.and (.neg (IsSuccO (consO e1 e2))) (FundO (consO e1 e2) (.var hv2) (.var hv3)))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (isSuccO_boundIn _)) (fundO_boundIn _ _ _))
  refine exI hv2 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) hB2) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    pair3T_subst, consO_subst,
    isSuccO_subst (x := hv2) (Or.inl (by omega)), fundO_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free e1 hv2 x (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv2 x (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv2 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e' hv2 x (termBelow_not_mem he' (by omega))]
  refine exI hv3 e' _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_neg (isSuccO_boundIn _)) (fundO_boundIn _ _ _))) he') ?_
  simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
    isSuccO_subst (x := hv3) (Or.inl (by omega)), fundO_subst (x := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free e1 hv3 e' (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv3 e' (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free x hv3 e' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free e' hv3 e' (termBelow_not_mem he' (by omega))]
  exact andI (eqRefl _) (andI hn hf)

theorem fundO_cons_cons {Γ : List Form} {e1 e2 t2 x t' : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (ht2 : TermBelow 800 t2)
    (hx : TermBelow 800 x) (ht' : TermBelow 800 t')
    (hf : Prov Γ (FundO (consO e2 t2) x t')) :
    Prov Γ (FundO (consO e1 (consO e2 t2)) x (consO e1 t')) := by
  refine horn_intro fundBody_valid
    (termBelow_pair3T (termBelow_consO he1 (termBelow_consO he2 ht2)) hx (termBelow_consO he1 ht')) ?_
  rw [fund_eval_subst]
  refine orIR (orIR (orIR (orIR ?_)))
  have hB0 : AllBoundIn 800 906 (.and (.eq (pair3T (consO e1 (consO e2 t2)) x (consO e1 t'))
      (pair3T (consO (.var hv0) (consO (.var hv1) (.var hv2))) (.var hv3) (consO (.var hv0) (.var hv4))))
      (FundO (consO (.var hv1) (.var hv2)) (.var hv3) (.var hv4))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)
  refine exI hv0 e1 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB0)))) he1) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega),
    form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), pair3T_subst, consO_subst,
    fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
    term_subst_of_not_free e1 hv0 e1 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv0 e1 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free t2 hv0 e1 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free x hv0 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t' hv0 e1 (termBelow_not_mem ht' (by omega))]
  have hB1 : AllBoundIn 800 906 (.and (.eq (pair3T (consO e1 (consO e2 t2)) x (consO e1 t'))
      (pair3T (consO e1 (consO (.var hv1) (.var hv2))) (.var hv3) (consO e1 (.var hv4))))
      (FundO (consO (.var hv1) (.var hv2)) (.var hv3) (.var hv4))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)
  refine exI hv1 e2 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) hB1))) he2) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv2 ≠ hv1 by omega),
    form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
    pair3T_subst, consO_subst, fundO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega,
    term_subst_of_not_free e1 hv1 e2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv1 e2 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free t2 hv1 e2 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free x hv1 e2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t' hv1 e2 (termBelow_not_mem ht' (by omega))]
  have hB2 : AllBoundIn 800 906 (.and (.eq (pair3T (consO e1 (consO e2 t2)) x (consO e1 t'))
      (pair3T (consO e1 (consO e2 (.var hv2))) (.var hv3) (consO e1 (.var hv4))))
      (FundO (consO e2 (.var hv2)) (.var hv3) (.var hv4))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)
  refine exI hv2 t2 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hB2)) ht2) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
    form_subst_ex_ne (show hv4 ≠ hv2 by omega), pair3T_subst, consO_subst,
    fundO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega,
    term_subst_of_not_free e1 hv2 t2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv2 t2 (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free t2 hv2 t2 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free x hv2 t2 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t' hv2 t2 (termBelow_not_mem ht' (by omega))]
  have hB3 : AllBoundIn 800 906 (.and (.eq (pair3T (consO e1 (consO e2 t2)) x (consO e1 t'))
      (pair3T (consO e1 (consO e2 t2)) (.var hv3) (consO e1 (.var hv4))))
      (FundO (consO e2 t2) (.var hv3) (.var hv4))) :=
    allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)
  refine exI hv3 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) hB3) hx) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
    pair3T_subst, consO_subst, fundO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv4 ≠ hv3 by omega,
    term_subst_of_not_free e1 hv3 x (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv3 x (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free t2 hv3 x (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free x hv3 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t' hv3 x (termBelow_not_mem ht' (by omega))]
  refine exI hv4 t' _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)) ht') ?_
  simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
    fundO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free e1 hv4 t' (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 hv4 t' (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free t2 hv4 t' (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free x hv4 t' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t' hv4 t' (termBelow_not_mem ht' (by omega))]
  exact andI (eqRefl _) hf

theorem fundO_cases {Γ : List Form} {a x b : Term} {q : Form}
    (v1 v2 v3 v4 : Nat)
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b)
    (hVlt : v1 < 800 ∧ v2 < 800 ∧ v3 < 800 ∧ v4 < 800)
    (hDist : v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4)
    (hΓ8 : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hq8 : AllFreeBelow 800 q)
    (hΓv : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ)
    (hqv : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars)
    (hav : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars ∧ v4 ∉ a.vars)
    (hxv : v1 ∉ x.vars ∧ v2 ∉ x.vars ∧ v3 ∉ x.vars ∧ v4 ∉ x.vars)
    (hbv : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars ∧ v4 ∉ b.vars)
    (h : Prov Γ (FundO a x b))
    (hc1 : Prov (.and (.eq a zeroO) (.eq b zeroO) :: Γ) q)
    (hc2 : Prov (.and (.eq a oneO) (.eq b zeroO) :: Γ) q)
    (hc3 : Prov (.and (.eq a (omegaPowO (consO (.var v1) (.var v2))))
           (.and (PredSuccO (consO (.var v1) (.var v2)) (.var v3))
                 (RepeatOmegaO (.var v3) (.succ x) b)) :: Γ) q)
    (hc4 : Prov (.and (.eq a (omegaPowO (consO (.var v1) (.var v2))))
           (.and (.neg (IsSuccO (consO (.var v1) (.var v2))))
           (.and (.eq b (omegaPowO (.var v3)))
                 (FundO (consO (.var v1) (.var v2)) x (.var v3)))) :: Γ) q)
    (hc5 : Prov (.and (.eq a (consO (.var v1) (consO (.var v2) (.var v3))))
           (.and (.eq b (consO (.var v1) (.var v4)))
                 (FundO (consO (.var v2) (.var v3)) x (.var v4))) :: Γ) q) : Prov Γ q := by
  have h1 := horn_elim fundBody_valid (termBelow_pair3T ha hx hb) h
  rw [fund_eval_subst] at h1
  refine orE5 h1 ?_ ?_ ?_ ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ8 hv0 (by omega)))
      (allFreeBelow_not_mem hq8 (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (andER hp))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hc1)
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ8 hv0 (by omega)))
      (allFreeBelow_not_mem hq8 (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (andER hp))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hc2)
  · -- Clause 3: unpack hv0 -> v1, hv1 -> v2, hv2 -> 906, hv3 -> v3, hv4 -> 907
    let B3 (t0 t1 t2 t3 t4 : Term) : Form :=
      .and (.eq (pair3T a x b) (pair3T (omegaPowO (consO t0 t1)) t2 t4))
           (.and (PredSuccO (consO t0 t1) t3) (RepeatOmegaO t3 (.succ t2) t4))
    have hB3 : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (B3 t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
      allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (predSuccO_boundIn _ _) (repeatOmegaO_boundIn _ _ _))
    have hB3nf : ∀ z t0 t1 t2 t3 t4, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars →
        z ∉ t0.vars → z ∉ t1.vars → z ∉ t2.vars → z ∉ t3.vars → z ∉ t4.vars →
        z ∉ (B3 t0 t1 t2 t3 t4).freeVars := fun z t0 t1 t2 t3 t4 hza hzx hzb h0 h1 h2 h3 h4 =>
      not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars, hza, hzx, hzb, h0, h1, h2, h4])
        (not_mem_freeVars_and (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, h0, h1, h3]))
          (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars, h3, h2, h4])))
    have hNf3_0 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (B3 (.var hv0) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))))).freeVars := fun z hza hzx hzb hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB3nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))
    refine exE_as_out hv0 v1 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB3 _ _ _ _ _)))))
      (Or.inl hVlt.1) (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ8 hv0 (by omega))) (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)))) hΓv.1) hqv.1
      (hNf3_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
      form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
      pair3T_subst, consO_subst,
      predSuccO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
    have hNf3_1 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv2 (.ex hv3 (.ex hv4 (B3 (.var v1) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))).freeVars := fun z hza hzx hzb hzv1 hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB3nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
    refine exE_as_out hv1 v2 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB3 _ _ _ _ _))))
      (Or.inl hVlt.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓ8 hv1 (by omega))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_0 v2 hav.2.1 hxv.2.1 hbv.2.1 (Or.inl hVlt.2.1)))) hΓv.2.1))
      hqv.2.1 (hNf3_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
      pair3T_subst, consO_subst,
      predSuccO_subst (x := hv1) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega))]
    have hNf3_2 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → z ≠ v2 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv3 (.ex hv4 (B3 (.var v1) (.var v2) (.var hv2) (.var hv3) (.var hv4)))).freeVars := fun z hza hzx hzb hzv1 hzv2 hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB3nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars, hzv2]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
    refine exE_as_out hv2 906 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB3 _ _ _ _ _)))
      (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self hv2 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓ8 hv2 (by omega)))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_2 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_1 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (Or.inr (by omega)))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_0 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (Or.inr (by omega))))) (hΓ8 906 (by omega)))))
      (allFreeBelow_not_mem hq8 (by omega))
      (hNf3_2 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega))) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
      pair3T_subst, consO_subst,
      predSuccO_subst (x := hv2) (Or.inl (by omega)), repeatOmegaO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega))]
    have hNf3_3 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → z ≠ v2 → z ≠ 906 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv4 (B3 (.var v1) (.var v2) (.var 906) (.var hv3) (.var hv4))).freeVars := fun z hza hzx hzb hzv1 hzv2 hz9 hz =>
      not_mem_freeVars_ex (Or.inr
        (hB3nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars, hzv2]) (by simp [Term.vars, hz9]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE_as_out hv3 v3 assumeHead (allBoundIn_ex (by omega) (by omega) (hB3 _ _ _ _ _)) (Or.inl hVlt.2.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv3 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓ8 hv3 (by omega))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_3 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (by omega) (Or.inl hVlt.2.2.1))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_2 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (Or.inl hVlt.2.2.1))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_1 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Or.inl hVlt.2.2.1))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_0 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Or.inl hVlt.2.2.1)))) hΓv.2.2.1))))
      hqv.2.2.1 (hNf3_3 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (by omega) (Or.inl hVlt.2.2.1)) ?_
    simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
      pair3T_subst, consO_subst,
      predSuccO_subst (x := hv3) (Or.inl (by omega)), repeatOmegaO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv4 ≠ hv3 by omega, show v1 ≠ hv3 by omega, show v2 ≠ hv3 by omega, show (906 : Nat) ≠ hv3 by omega,
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega))]
    refine exE_as_out hv4 907 assumeHead (hB3 _ _ _ _ _) (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self hv4 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (hΓ8 hv4 (by omega)))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB3nf 907 _ _ _ _ _ (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_3 907 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (by omega) (Or.inr (by omega)))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_2 907 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_1 907 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (Or.inr (by omega)))))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf3_0 907 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (Or.inr (by omega))))) (hΓ8 907 (by omega)))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (hB3nf 907 _ _ _ _ _ (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars])) ?_
    simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
      predSuccO_subst (x := hv4) (Or.inl (by omega)), repeatOmegaO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show v1 ≠ hv4 by omega, show v2 ≠ hv4 by omega, show v3 ≠ hv4 by omega, show (906 : Nat) ≠ hv4 by omega,
      term_subst_of_not_free a hv4 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv4 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv4 _ (termBelow_not_mem hb (by omega))]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hRep := hornDerivable_congr_out repeatOmegaBody_valid
      (termOutside_pair3T (termOutside_of_below (termBelow_var hVlt.2.2.1))
        (termOutside_succ (fun z hz => by simp [Term.vars] at hz; omega)) (fun z hz => by simp [Term.vars] at hz; omega))
      (termOutside_pair3T (termOutside_of_below (termBelow_var hVlt.2.2.1))
        (termOutside_succ (termOutside_of_below hx)) (termOutside_of_below hb))
      (pair3_congr (eqRefl _) (congrSucc (eqSymm (andER (andEL hp)))) (eqSymm (andER hp)))
      (andER (andER assumeHead))
    exact cut (andI (andEL (andEL hp)) (andI (andEL (andER assumeHead)) hRep))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))))) hc3)
  · -- Clause 4: unpack hv0 -> v1, hv1 -> v2, hv2 -> 906, hv3 -> v3
    let B4 (t0 t1 t2 t3 : Term) : Form :=
      .and (.eq (pair3T a x b) (pair3T (omegaPowO (consO t0 t1)) t2 (omegaPowO t3)))
           (.and (.neg (IsSuccO (consO t0 t1))) (FundO (consO t0 t1) t2 t3))
    have hB4 : ∀ t0 t1 t2 t3, AllBoundIn 800 906 (B4 t0 t1 t2 t3) := fun _ _ _ _ =>
      allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (isSuccO_boundIn _)) (fundO_boundIn _ _ _))
    have hB4nf : ∀ z t0 t1 t2 t3, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars →
        z ∉ t0.vars → z ∉ t1.vars → z ∉ t2.vars → z ∉ t3.vars →
        z ∉ (B4 t0 t1 t2 t3).freeVars := fun z t0 t1 t2 t3 hza hzx hzb h0 h1 h2 h3 =>
      not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars, hza, hzx, hzb, h0, h1, h2, h3])
        (not_mem_freeVars_and (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, h0, h1])))
          (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, h0, h1, h2, h3])))
    have hNf4_0 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv1 (.ex hv2 (.ex hv3 (B4 (.var hv0) (.var hv1) (.var hv2) (.var hv3))))).freeVars := fun z hza hzx hzb hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB4nf z _ _ _ _ hza hzx hzb (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
    refine exE_as_out hv0 v1 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB4 _ _ _ _))))
      (Or.inl hVlt.1) (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ8 hv0 (by omega))) (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)))) hΓv.1) hqv.1
      (hNf4_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
      pair3T_subst, consO_subst,
      isSuccO_subst (x := hv0) (Or.inl (by omega)), fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
    have hNf4_1 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv2 (.ex hv3 (B4 (.var v1) (.var hv1) (.var hv2) (.var hv3)))).freeVars := fun z hza hzx hzb hzv1 hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB4nf z _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
    refine exE_as_out hv1 v2 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB4 _ _ _ _)))
      (Or.inl hVlt.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓ8 hv1 (by omega))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_0 v2 hav.2.1 hxv.2.1 hbv.2.1 (Or.inl hVlt.2.1)))) hΓv.2.1))
      hqv.2.1 (hNf4_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
      pair3T_subst, consO_subst,
      isSuccO_subst (x := hv1) (Or.inl (by omega)), fundO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega))]
    have hNf4_2 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → z ≠ v2 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv3 (B4 (.var v1) (.var v2) (.var hv2) (.var hv3))).freeVars := fun z hza hzx hzb hzv1 hzv2 hz =>
      not_mem_freeVars_ex (Or.inr
        (hB4nf z _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars, hzv2]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE_as_out hv2 906 assumeHead (allBoundIn_ex (by omega) (by omega) (hB4 _ _ _ _)) (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self hv2 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓ8 hv2 (by omega)))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_2 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_1 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (Or.inr (by omega)))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_0 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (Or.inr (by omega))))) (hΓ8 906 (by omega)))))
      (allFreeBelow_not_mem hq8 (by omega))
      (hNf4_2 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega))) ?_
    simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv3 ≠ hv2 by omega),
      pair3T_subst, consO_subst,
      isSuccO_subst (x := hv2) (Or.inl (by omega)), fundO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv3 ≠ hv2 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega))]
    refine exE_as_out hv3 v3 assumeHead (hB4 _ _ _ _) (Or.inl hVlt.2.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv3 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓ8 hv3 (by omega))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB4nf v3 _ _ _ _ hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (by simp [Term.vars, Ne.symm hDist.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.1]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_2 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (Or.inl hVlt.2.2.1))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_1 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Or.inl hVlt.2.2.1))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf4_0 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Or.inl hVlt.2.2.1)))) hΓv.2.2.1))))
      hqv.2.2.1 (hB4nf v3 _ _ _ _ hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (by simp [Term.vars, Ne.symm hDist.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.1]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) ?_
    simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
      isSuccO_subst (x := hv3) (Or.inl (by omega)), fundO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show v1 ≠ hv3 by omega, show v2 ≠ hv3 by omega, show (906 : Nat) ≠ hv3 by omega,
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega))]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hFd := hornDerivable_congr_out fundBody_valid
      (termOutside_pair3T (termOutside_consO (termOutside_of_below (termBelow_var hVlt.1)) (termOutside_of_below (termBelow_var hVlt.2.1)))
        (fun z hz => by simp [Term.vars] at hz; omega) (termOutside_of_below (termBelow_var hVlt.2.2.1)))
      (termOutside_pair3T (termOutside_consO (termOutside_of_below (termBelow_var hVlt.1)) (termOutside_of_below (termBelow_var hVlt.2.1)))
        (termOutside_of_below hx) (termOutside_of_below (termBelow_var hVlt.2.2.1)))
      (pair3_congr (eqRefl _) (eqSymm (andER (andEL hp))) (eqRefl _)) (andER (andER assumeHead))
    exact cut (andI (andEL (andEL hp)) (andI (andEL (andER assumeHead)) (andI (andER hp) hFd)))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))) hc4)
  · -- Clause 5: unpack hv0 -> v1, hv1 -> v2, hv2 -> v3, hv3 -> 906, hv4 -> v4
    let B5 (t0 t1 t2 t3 t4 : Term) : Form :=
      .and (.eq (pair3T a x b) (pair3T (consO t0 (consO t1 t2)) t3 (consO t0 t4)))
           (FundO (consO t1 t2) t3 t4)
    have hB5 : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (B5 t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
      allBoundIn_and (allBoundIn_eq _ _ _ _) (fundO_boundIn _ _ _)
    have hB5nf : ∀ z t0 t1 t2 t3 t4, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars →
        z ∉ t0.vars → z ∉ t1.vars → z ∉ t2.vars → z ∉ t3.vars → z ∉ t4.vars →
        z ∉ (B5 t0 t1 t2 t3 t4).freeVars := fun z t0 t1 t2 t3 t4 hza hzx hzb h0 h1 h2 h3 h4 =>
      not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, hza, hzx, hzb, h0, h1, h2, h3, h4])
        (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, h1, h2, h3, h4]))
    have hNf5_0 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (B5 (.var hv0) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))))).freeVars := fun z hza hzx hzb hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB5nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))
    refine exE_as_out hv0 v1 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB5 _ _ _ _ _)))))
      (Or.inl hVlt.1) (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hΓ8 hv0 (by omega))) (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)))) hΓv.1) hqv.1
      (hNf5_0 v1 hav.1 hxv.1 hbv.1 (Or.inl hVlt.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
      form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_ex_ne (show hv4 ≠ hv0 by omega),
      pair3T_subst, consO_subst, fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
      term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
    have hNf5_1 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv2 (.ex hv3 (.ex hv4 (B5 (.var v1) (.var hv1) (.var hv2) (.var hv3) (.var hv4))))).freeVars := fun z hza hzx hzb hzv1 hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB5nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
    refine exE_as_out hv1 v2 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB5 _ _ _ _ _))))
      (Or.inl hVlt.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hΓ8 hv1 (by omega))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_0 v2 hav.2.1 hxv.2.1 hbv.2.1 (Or.inl hVlt.2.1)))) hΓv.2.1))
      hqv.2.1 (hNf5_1 v2 hav.2.1 hxv.2.1 hbv.2.1 (Ne.symm hDist.1) (Or.inl hVlt.2.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega),
      pair3T_subst, consO_subst, fundO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free a hv1 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv1 _ (termBelow_not_mem hb (by omega))]
    have hNf5_2 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → z ≠ v2 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv3 (.ex hv4 (B5 (.var v1) (.var v2) (.var hv2) (.var hv3) (.var hv4)))).freeVars := fun z hza hzx hzb hzv1 hzv2 hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (hB5nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars, hzv2]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
    refine exE_as_out hv2 v3 assumeHead
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB5 _ _ _ _ _)))
      (Or.inl hVlt.2.2.1)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv2 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hΓ8 hv2 (by omega)))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_2 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (Or.inl hVlt.2.2.1))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_1 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Or.inl hVlt.2.2.1))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_0 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Or.inl hVlt.2.2.1)))) hΓv.2.2.1)))
      hqv.2.2.1 (hNf5_2 v3 hav.2.2.1 hxv.2.2.1 hbv.2.2.1 (Ne.symm hDist.2.1) (Ne.symm hDist.2.2.2.1) (Or.inl hVlt.2.2.1)) ?_
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega),
      pair3T_subst, consO_subst, fundO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show v1 ≠ hv2 by omega, show v2 ≠ hv2 by omega,
      term_subst_of_not_free a hv2 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv2 _ (termBelow_not_mem hb (by omega))]
    have hNf5_3 : ∀ z, z ∉ a.vars → z ∉ x.vars → z ∉ b.vars → z ≠ v1 → z ≠ v2 → z ≠ v3 → (z < 800 ∨ 906 ≤ z) →
        z ∉ (Form.ex hv4 (B5 (.var v1) (.var v2) (.var v3) (.var hv3) (.var hv4))).freeVars := fun z hza hzx hzb hzv1 hzv2 hzv3 hz =>
      not_mem_freeVars_ex (Or.inr
        (hB5nf z _ _ _ _ _ hza hzx hzb (by simp [Term.vars, hzv1]) (by simp [Term.vars, hzv2]) (by simp [Term.vars, hzv3]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE_as_out hv3 906 assumeHead (allBoundIn_ex (by omega) (by omega) (hB5 _ _ _ _ _)) (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self hv3 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hΓ8 hv3 (by omega))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_3 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (by omega) (Or.inr (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_2 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (Or.inr (by omega)))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_1 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (Or.inr (by omega)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_0 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (Or.inr (by omega))))) (hΓ8 906 (by omega))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (hNf5_3 906 (termBelow_not_mem ha (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hb (by omega)) (by omega) (by omega) (by omega) (Or.inr (by omega))) ?_
    simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv4 ≠ hv3 by omega),
      pair3T_subst, consO_subst, fundO_subst (x := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv4 ≠ hv3 by omega, show v1 ≠ hv3 by omega, show v2 ≠ hv3 by omega, show v3 ≠ hv3 by omega,
      term_subst_of_not_free a hv3 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv3 _ (termBelow_not_mem hb (by omega))]
    refine exE_as_out hv4 v4 assumeHead (hB5 _ _ _ _ _) (Or.inl hVlt.2.2.2)
      (freshInCtx_cons (not_mem_freeVars_ex_self hv4 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (hΓ8 hv4 (by omega)))))))
      (allFreeBelow_not_mem hq8 (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB5nf v4 _ _ _ _ _ hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (by simp [Term.vars, Ne.symm hDist.2.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.2.2]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_3 v4 hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (Ne.symm hDist.2.2.1) (Ne.symm hDist.2.2.2.2.1) (Ne.symm hDist.2.2.2.2.2) (Or.inl hVlt.2.2.2))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_2 v4 hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (Ne.symm hDist.2.2.1) (Ne.symm hDist.2.2.2.2.1) (Or.inl hVlt.2.2.2))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_1 v4 hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (Ne.symm hDist.2.2.1) (Or.inl hVlt.2.2.2))))
              (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hNf5_0 v4 hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (Or.inl hVlt.2.2.2)))) hΓv.2.2.2)))))
      hqv.2.2.2 (hB5nf v4 _ _ _ _ _ hav.2.2.2 hxv.2.2.2 hbv.2.2.2 (by simp [Term.vars, Ne.symm hDist.2.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.2.1]) (by simp [Term.vars, Ne.symm hDist.2.2.2.2.2]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) ?_
    simp only [Form.subst, form_subst_and, pair3T_subst, consO_subst,
      fundO_subst (x := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show v1 ≠ hv4 by omega, show v2 ≠ hv4 by omega, show v3 ≠ hv4 by omega, show (906 : Nat) ≠ hv4 by omega,
      term_subst_of_not_free a hv4 _ (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free x hv4 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free b hv4 _ (termBelow_not_mem hb (by omega))]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hFd := hornDerivable_congr_out fundBody_valid
      (termOutside_pair3T (termOutside_consO (termOutside_of_below (termBelow_var hVlt.2.1)) (termOutside_of_below (termBelow_var hVlt.2.2.1)))
        (fun z hz => by simp [Term.vars] at hz; omega) (termOutside_of_below (termBelow_var hVlt.2.2.2)))
      (termOutside_pair3T (termOutside_consO (termOutside_of_below (termBelow_var hVlt.2.1)) (termOutside_of_below (termBelow_var hVlt.2.2.1)))
        (termOutside_of_below hx) (termOutside_of_below (termBelow_var hVlt.2.2.2)))
      (pair3_congr (eqRefl _) (eqSymm (andER (andEL hp))) (eqRefl _)) (andER assumeHead)
    exact cut (andI (andEL (andEL hp)) (andI (andER hp) hFd))
      (weakSub (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))))) hc5)

theorem fundO_total_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.ex hv0 (FundO (.var 0) (.var 1) (.var hv0)))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (.ex hv0 (FundO (.var 0) (.var 700) (.var hv0))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (fundO_boundIn _ _ _))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Form.ex] at hz
    rcases hz with h1 | h2
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · simp only [List.mem_filter, bne_iff_ne, ne_eq] at h2
      have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h2.1)
      simp only [Term.vars, List.mem_singleton] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)
    have hCtx : ∀ f ∈ [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
      · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (FundO (.var 0) (.var 700) (.var hv0))).freeVars := fun v hv => by
      by_cases hve : v = hv0
      · subst hve; exact not_mem_freeVars_ex_self hv0 _
      · exact not_mem_freeVars_ex (Or.inr (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
    have hQlow : AllFreeBelow 800 (.ex hv0 (FundO (.var 0) (.var 700) (.var hv0))) := fun z hz => by
      simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
      have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z hz.1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · refine exI hv0 zeroO _ (safe_of_boundIn_below (fundO_boundIn _ _ _) (termBelow_zeroO 800)) ?_
      simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      exact fundO_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_zeroO 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800)
        (eqSymm assumeHead) (eqRefl _) (eqRefl _) (fundO_zero (termBelow_var (by omega)))
    · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
          IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx12 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx12 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx12 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (andER (andER assumeHead)) ?_ ?_
      · -- t = 0: a = omegaPowO (.var 10). Split on e = .var 10!
        have hCtx14 : ∀ f ∈ [Form.eq (.var 11) zeroO,
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
            IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · exact hCtx12 f h1 v (by omega)
        refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
          (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
          (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
          (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
          (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER (weakHead assumeHead))) ?_ ?_
        · -- e = 0, t = 0 -> a = oneO
          haveP hA1 : .eq (.var 0) oneO := eqTrans (andEL (weakHead (weakHead assumeHead))) (consO_congr assumeHead (weakHead assumeHead))
          refine exI hv0 zeroO _ (safe_of_boundIn_below (fundO_boundIn _ _ _) (termBelow_zeroO 800)) ?_
          simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
          exact fundO_congr (termBelow_oneO 800) (termBelow_var (by omega)) (termBelow_zeroO 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800)
            (eqSymm hA1) (eqRefl _) (eqRefl _) (fundO_one (termBelow_var (by omega)))
        · -- e = consO 14 15, t = 0 -> a = omegaPowO (consO 14 15)
          have hCtx16 : ∀ f ∈ [Form.and (.eq (.var 10) (consO (.var 14) (.var 15))) (.and (IsRawE0 (.var 14)) (IsRawE0 (.var 15))),
              Form.eq (.var 11) zeroO,
              Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
              IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
              ∀ v, (16 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
            intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
            · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                  (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))
            · exact hCtx14 f h1 v (by omega)
          refine orE (em (IsSuccO (consO (.var 14) (.var 15)))) ?_ ?_
          · -- e is successor
            haveP hExP := isSuccO_to_ex_predSuccO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) assumeHead
            refine exE_as hv0 16 hExP (predSuccO_boundIn _ _) (by omega)
              (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]))
                (fun f hf => hCtx16 f hf hv0 (Or.inr (by omega))))
              (not_mem_freeVars_ex_self hv0 _)
              (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]))
                (fun f hf => hCtx16 f hf 16 (Or.inl (by omega))))
              (hQnf 16 (Or.inl (by omega)))
              (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars])) ?_
            simp only [predSuccO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
              show (14 : Nat) ≠ hv0 by omega, show (15 : Nat) ≠ hv0 by omega]
            haveP hExR := repeatOmegaO_total (e := .var 16) (k := .succ (.var 700))
              (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
            refine exE_as hv0 17 hExR (repeatOmegaO_boundIn _ _ _) (by omega)
              (freshInCtx_cons (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]))
                (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]))
                  (fun f hf => hCtx16 f hf hv0 (Or.inr (by omega)))))
              (not_mem_freeVars_ex_self hv0 _)
              (freshInCtx_cons (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]))
                (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]))
                  (fun f hf => hCtx16 f hf 17 (Or.inl (by omega)))))
              (hQnf 17 (Or.inl (by omega)))
              (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])) ?_
            simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
              show (16 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
            haveP hA : .eq (.var 0) (omegaPowO (consO (.var 14) (.var 15))) :=
              eqTrans (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (consO_congr (andEL (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
            refine exI hv0 (.var 17) _ (safe_of_boundIn_below (fundO_boundIn _ _ _) (termBelow_var (by omega))) ?_
            simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
              show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
            exact fundO_congr (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
              (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (eqSymm hA) (eqRefl _) (eqRefl _)
              (fundO_omegaPow_succ (termBelow_var (by omega)) (termBelow_var (by omega))
                (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead) assumeHead)
          · -- e is limit: IH on consO 14 15 < a
            haveP hA : .eq (.var 0) (omegaPowO (consO (.var 14) (.var 15))) :=
              eqTrans (andEL (weakHead (weakHead (weakHead assumeHead))))
                (consO_congr (andEL (weakHead assumeHead)) (weakHead (weakHead assumeHead)))
            haveP hLt := ltRwR (consO (.var 14) (.var 15)) (eqSymm hA) (consO_head_lt (consO (.var 14) (.var 15)) zeroO)
            haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
              (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
              (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
            simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
              isRawE0_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
              Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega] at hIH
            haveP hI1 := allE_self 700 _ hIH
            haveP hExE' := impE hI1 (isRawE0_cons (termBelow_var (by omega)) (termBelow_var (by omega))
              (andEL (andER (weakHead assumeHead))) (andER (andER (weakHead assumeHead))))
            refine exE_as hv0 16 hExE' (fundO_boundIn _ _ _) (by omega)
              (freshInCtx_cons (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars])))
                (fun f hf => hCtx16 f hf hv0 (Or.inr (by omega))))
              (not_mem_freeVars_ex_self hv0 _)
              (freshInCtx_cons (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars])))
                (fun f hf => hCtx16 f hf 16 (Or.inl (by omega))))
              (hQnf 16 (Or.inl (by omega)))
              (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) ?_
            simp only [fundO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
              show (14 : Nat) ≠ hv0 by omega, show (15 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
            refine exI hv0 (omegaPowO (.var 16)) _ (safe_of_boundIn_below (fundO_boundIn _ _ _) (termBelow_omegaPowO (termBelow_var (by omega)))) ?_
            simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
              show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
            exact fundO_congr (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
              (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega)))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega)))
              (eqSymm (weakHead hA)) (eqRefl _) (eqRefl _)
              (fundO_omegaPow_lim (termBelow_var (by omega)) (termBelow_var (by omega))
                (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead) assumeHead)
      · -- t = consO 12 13: IH on consO 12 13 < a
        haveP hA : .eq (.var 0) (consO (.var 10) (consO (.var 12) (.var 13))) :=
          eqTrans (andEL (weakHead assumeHead)) (consO_congr (eqRefl _) (andEL assumeHead))
        haveP hLt := ltRwR (consO (.var 12) (.var 13)) (eqSymm hA) (consO_tail_lt (.var 10) (consO (.var 12) (.var 13)))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead assumeHead)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
        simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
          isRawE0_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega] at hIH
        haveP hExT' := impE (allE_self 700 _ hIH)
          (isRawE0_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL (andER assumeHead)) (andER (andER assumeHead)))
        have hC14nf : ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v →
            v ∉ (Form.and (.eq (.var 11) (consO (.var 12) (.var 13))) (.and (IsRawE0 (.var 12)) (IsRawE0 (.var 13)))).freeVars := fun v hv =>
          not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
              (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))
        refine exE_as hv0 14 hExT' (fundO_boundIn _ _ _) (by omega)
          (freshInCtx_cons (hC14nf hv0 (Or.inr (by omega))) (fun f hf => hCtx12 f hf hv0 (Or.inr (by omega))))
          (not_mem_freeVars_ex_self hv0 _)
          (freshInCtx_cons (hC14nf 14 (Or.inl (by omega))) (fun f hf => hCtx12 f hf 14 (Or.inl (by omega))))
          (hQnf 14 (Or.inl (by omega)))
          (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) ?_
        simp only [fundO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
          show (12 : Nat) ≠ hv0 by omega, show (13 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
        refine exI hv0 (consO (.var 10) (.var 14)) _
          (safe_of_boundIn_below (fundO_boundIn _ _ _) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) ?_
        simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
        exact fundO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (eqSymm (weakHead hA)) (eqRefl _) (eqRefl _)
          (fundO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_ex (by omega) (by omega) (fundO_boundIn _ _ _))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at h1
  exact h1

theorem fundO_total {Γ : List Form} {a x : Term} (ha : TermBelow 800 a) (hx : TermBelow 800 x)
    (h : Prov Γ (IsRawE0 a)) : Prov Γ (.ex hv0 (FundO a x (.var hv0))) := by
  have hi := inst01 (Γ := Γ) fundO_total_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (fundO_boundIn _ _ _))) ha hx
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    fundO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 1) (Or.inl (by omega)),
    fundO_subst (x := 906) (Or.inr (by omega)), fundO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem fundO_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (FundO (.var 0) (.var 1) (.var 2))
      (.imp (FundO (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (FundO (.var 0) (.var 700) (.var 701))
    (.imp (FundO (.var 0) (.var 700) (.var 702)) (.eq (.var 701) (.var 702))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with ⟨⟨h1 | (h2 | (h3 | h4)), hne2⟩, hne1⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · omega
    · omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))))
    have hCtx : ∀ f ∈ [FundO (.var 0) (.var 700) (.var 702), FundO (.var 0) (.var 700) (.var 701),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (.eq (.var 701) (.var 702)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 701) (.var 702)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    -- Helper to split the second FundO (.var 0) (.var 700) (.var 702) using vars 14, 15, 16, 17
    have hSplit2 : ∀ (c1 : Form),
        (∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ c1.freeVars) →
        let Γ' := c1 :: FundO (.var 0) (.var 700) (.var 702) :: FundO (.var 0) (.var 700) (.var 701) ::
                  [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
        Prov (.and (.eq (.var 0) zeroO) (.eq (.var 702) zeroO) :: Γ') (.eq (.var 701) (.var 702)) →
        Prov (.and (.eq (.var 0) oneO) (.eq (.var 702) zeroO) :: Γ') (.eq (.var 701) (.var 702)) →
        Prov (.and (.eq (.var 0) (omegaPowO (consO (.var 14) (.var 15))))
              (.and (PredSuccO (consO (.var 14) (.var 15)) (.var 16))
                    (RepeatOmegaO (.var 16) (.succ (.var 700)) (.var 702))) :: Γ') (.eq (.var 701) (.var 702)) →
        Prov (.and (.eq (.var 0) (omegaPowO (consO (.var 14) (.var 15))))
              (.and (.neg (IsSuccO (consO (.var 14) (.var 15))))
              (.and (.eq (.var 702) (omegaPowO (.var 16)))
                    (FundO (consO (.var 14) (.var 15)) (.var 700) (.var 16)))) :: Γ') (.eq (.var 701) (.var 702)) →
        Prov (.and (.eq (.var 0) (consO (.var 14) (consO (.var 15) (.var 16))))
              (.and (.eq (.var 702) (consO (.var 14) (.var 17)))
                    (FundO (consO (.var 15) (.var 16)) (.var 700) (.var 17))) :: Γ') (.eq (.var 701) (.var 702)) →
        Prov Γ' (.eq (.var 701) (.var 702)) := by
      intro c1 hc1 Γ' k1 k2 k3 k4 k5
      have hΓ' : ∀ f ∈ Γ', ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hc1 v hv
        · exact hCtx f h1 v (by omega)
      exact fundO_cases 14 15 16 17 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (fun y hy f hf => hΓ' f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hΓ' f hf 14 (Or.inl (by omega)), fun f hf => hΓ' f hf 15 (Or.inl (by omega)),
         fun f hf => hΓ' f hf 16 (Or.inl (by omega)), fun f hf => hΓ' f hf 17 (Or.inl (by omega))⟩
        ⟨hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega)), hQnf 16 (Or.inl (by omega)), hQnf 17 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead) k1 k2 k3 k4 k5
    refine fundO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_ ?_ ?_ ?_
    · -- C1: a = zeroO, b1 = zeroO
      refine hSplit2 _ (fun v hv => by simp [Form.and, Form.freeVars, zeroO, Term.vars]; omega)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero zeroO zeroO) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
    · -- C2: a = oneO, b1 = zeroO
      refine hSplit2 _ (fun v hv => by simp [Form.and, Form.freeVars, oneO, omegaPowO, consO_vars, zeroO, Term.vars]; omega)
        (botE (negE (consO_ne_zero zeroO zeroO) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero _ _) (eqSymm (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))))
        (botE (negE (consO_ne_zero _ _) (eqSymm (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))))
        (botE (negE (consO_ne_zero _ _) (eqSymm (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))))
    · -- C3: a = omegaPowO (consO 10 11), PredSuccO (consO 10 11) 12, RepeatOmegaO 12 (S 700) 701
      refine hSplit2 _ (fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega))
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (botE (negE (consO_ne_zero _ _) (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))
        ?_ ?_
        (botE (negE (consO_ne_zero _ _) (eqSymm (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))))
      · haveP hEqE := andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
        haveP hP2 := predSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqSymm hEqE) (eqRefl _) (andEL (andER assumeHead))
        haveP hEqP := predSuccO_unique (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL (andER (weakHead assumeHead))) hP2
        haveP hR2 := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqSymm hEqP) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
        exact repeatOmegaO_unique (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (andER (andER (weakHead assumeHead))) hR2
      · haveP hEqE := andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
        haveP hS1 := predSuccO_to_isSuccO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (andEL (andER (weakHead assumeHead)))
        exact botE (negE (andEL (andER assumeHead))
          (isSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hEqE hS1))
    · -- C4: a = omegaPowO (consO 10 11), ¬IsSuccO, b1 = omegaPowO 12, FundO (consO 10 11) 700 12
      refine hSplit2 _ (fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega)))
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (botE (negE (consO_ne_zero _ _) (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))
        ?_ ?_
        (botE (negE (consO_ne_zero _ _) (eqSymm (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))))))
      · haveP hEqE := andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
        haveP hS2 := predSuccO_to_isSuccO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (andEL (andER assumeHead))
        exact botE (negE (andEL (andER (weakHead assumeHead)))
          (isSuccO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (eqSymm hEqE) hS2))
      · haveP hEqE := andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))
        haveP hLt := ltRwR (consO (.var 10) (.var 11)) (eqSymm (andEL (weakHead assumeHead))) (consO_head_lt (consO (.var 10) (.var 11)) zeroO)
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
        simp only [F, Form.subst, fundO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega)))
          (allE_self 700 _ hIH)
        simp only [Form.subst, consO_subst, fundO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 701 by omega, show (10 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
        haveP hI2 := allE 702 (.var 16) _ (safe_of_boundIn_below
          (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hI1
        simp only [Form.subst, consO_subst, fundO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ 702 by omega, show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega] at hI2
        haveP hF2 := fundO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqSymm hEqE) (eqRefl _) (eqRefl _) (andER (andER (andER assumeHead)))
        haveP hEqR := impE (impE hI2 (andER (andER (andER (weakHead assumeHead))))) hF2
        exact eqTrans (andEL (andER (andER (weakHead assumeHead))))
          (eqTrans (consO_congr hEqR (eqRefl zeroO)) (eqSymm (andEL (andER (andER assumeHead)))))
    · -- C5: a = consO 10 (consO 11 12), b1 = consO 10 13, FundO (consO 11 12) 700 13
      refine hSplit2 _ (fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
        (botE (negE (consO_ne_zero _ _) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))
        (botE (negE (consO_ne_zero _ _) (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))
        (botE (negE (consO_ne_zero _ _) (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))
        (botE (negE (consO_ne_zero _ _) (andER (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))))))
        ?_
      haveP hEqA := consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))
      haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, fundO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega)))
        (allE_self 700 _ hIH)
      simp only [Form.subst, consO_subst, fundO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hI2 := allE 702 (.var 17) _ (safe_of_boundIn_below
        (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) hI1
      simp only [Form.subst, consO_subst, fundO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (13 : Nat) ≠ 702 by omega] at hI2
      haveP hF2 := fundO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andER hEqA)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hEqR := impE (impE hI2 (andER (andER (weakHead assumeHead)))) hF2
      exact eqTrans (andEL (andER (weakHead assumeHead)))
        (eqTrans (consO_congr (andEL hEqA) hEqR) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, fundO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, fundO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) h2
  simp only [Form.subst, fundO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem fundO_unique {Γ : List Form} {a x b1 b2 : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (FundO a x b1)) (h2 : Prov Γ (FundO a x b2)) : Prov Γ (.eq b1 b2) := by
  have hi := inst0123 (Γ := Γ) fundO_unique_closed
    (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) ha hx hb1 hb2
  simp only [Form.subst,
    fundO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 1) (Or.inl (by omega)),
    fundO_subst (x := 2) (Or.inl (by omega)), fundO_subst (x := 3) (Or.inl (by omega)),
    fundO_subst (x := 906) (Or.inr (by omega)), fundO_subst (x := 907) (Or.inr (by omega)),
    fundO_subst (x := 908) (Or.inr (by omega)), fundO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b1 909 _ (termBelow_not_mem hb1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem fundO_props_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (.var 0)) (.imp (.neg (.eq (.var 0) zeroO))
      (.imp (FundO (.var 0) (.var 1) (.var 2)) (.and (IsCNF (.var 2)) (LtO (.var 2) (.var 0))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsCNF (.var 0)) (.imp (.neg (.eq (.var 0) zeroO))
    (.imp (FundO (.var 0) (.var 700) (.var 701)) (.and (IsCNF (.var 701)) (LtO (.var 701) (.var 0)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Form.and, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | (h4 | h5))), hne1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h4; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h5)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [FundO (.var 0) (.var 700) (.var 701), .neg (.eq (.var 0) zeroO), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp [Form.freeVars, Term.vars]; omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (.and (IsCNF (.var 701)) (LtO (.var 701) (.var 0))) :=
      allFreeBelow_and (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.and (IsCNF (.var 701)) (LtO (.var 701) (.var 0))).freeVars := fun v hv =>
      not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
    refine fundO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_ ?_ ?_ ?_
    · -- C1: a = zeroO contradicts ¬(a = zeroO)
      exact botE (negE (weakHead (weakHead assumeHead)) (andEL assumeHead))
    · -- C2: a = oneO, b = zeroO
      exact andI (isCNF_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (eqSymm (andER assumeHead)) isCNF_zero)
        (cmpO_congr (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andER assumeHead)) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
    · -- C3: a = omegaPowO (consO 10 11), PredSuccO (consO 10 11) 12, RepeatOmegaO 12 (S 700) 701
      haveP hCNFa := isCNF_congr (termBelow_var (by omega))
        (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))
      haveP hCNFe := andEL (isCNF_cons_inv (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_zeroO 800) hCNFa)
      haveP hPS := predSuccO_props (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) hCNFe (andEL (andER assumeHead))
      exact andI
        (repeatOmegaO_isCNF (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (andEL hPS) (andER (andER assumeHead)))
        (cmpO_congr (termBelow_var (by omega))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (repeatOmegaO_lt_omegaPow (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)) (andER hPS) (andER (andER assumeHead))))
    · -- C4: a = omegaPowO (consO 10 11), ¬IsSuccO, b = omegaPowO 12, FundO (consO 10 11) 700 12
      haveP hCNFa := isCNF_congr (termBelow_var (by omega))
        (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))
      haveP hCNFe := andEL (isCNF_cons_inv (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_zeroO 800) hCNFa)
      haveP hLt := ltRwR (consO (.var 10) (.var 11)) (eqSymm (andEL assumeHead)) (consO_head_lt (consO (.var 10) (.var 11)) zeroO)
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, form_subst_and,
        isCNF_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _)
        (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _))))) (termBelow_var (by omega)))
        (allE_self 700 _ hIH)
      simp only [Form.subst, form_subst_and, consO_subst,
        isCNF_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (10 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hRes := impE (impE (impE hI1 hCNFe) (consO_ne_zero (.var 10) (.var 11))) (andER (andER (andER assumeHead)))
      exact andI
        (isCNF_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqSymm (andEL (andER (andER assumeHead)))) (isCNF_omegaPow (termBelow_var (by omega)) (andEL hRes)))
        (cmpO_congr (termBelow_omegaPowO (termBelow_var (by omega)))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (andER (andER assumeHead)))) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_zeroO 800)
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800) (andER hRes)))
    · -- C5: a = consO 10 (consO 11 12), b = consO 10 13, FundO (consO 11 12) 700 13
      haveP hCNFa := isCNF_congr (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))
      haveP hInv := isCNF_cons_inv (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hCNFa
      haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, form_subst_and,
        isCNF_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _)
        (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _))))) (termBelow_var (by omega)))
        (allE_self 700 _ hIH)
      simp only [Form.subst, form_subst_and, consO_subst,
        isCNF_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (11 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hRes := impE (impE (impE hI1 (andER hInv)) (consO_ne_zero (.var 11) (.var 12))) (andER (andER assumeHead))
      exact andI
        (isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqSymm (andEL (andER assumeHead)))
          (isCNF_cons_of_lt_tail (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_var (by omega)) hCNFa (andEL hRes) (andER hRes)))
        (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL (andER assumeHead))) (eqSymm (andEL assumeHead)) (eqRefl .zero)
          (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (isCNF_to_raw (termBelow_var (by omega)) (andEL hInv)) (andER hRes)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _))))))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_and,
    isCNF_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _)
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_and,
    isCNF_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem fundO_props {Γ : List Form} {a x b : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsCNF a)) (hnz : Prov Γ (.neg (.eq a zeroO))) (h2 : Prov Γ (FundO a x b)) :
    Prov Γ (.and (IsCNF b) (LtO b a)) := by
  have hi := inst012 (Γ := Γ) fundO_props_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (cmpO_boundIn _ _ _))))) ha hx hb
  simp only [Form.subst, form_subst_and,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    fundO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 1) (Or.inl (by omega)), fundO_subst (x := 2) (Or.inl (by omega)),
    fundO_subst (x := 906) (Or.inr (by omega)), fundO_subst (x := 907) (Or.inr (by omega)), fundO_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE (impE hi h1) hnz) h2

theorem fundO_isCNF {Γ : List Form} {a x b : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b)
    (h1 : Prov Γ (IsCNF a)) (h2 : Prov Γ (FundO a x b)) : Prov Γ (IsCNF b) :=
  orE (em (.eq a zeroO))
    (isCNF_congr (termBelow_zeroO 800) hb
      (eqSymm (fundO_unique (termBelow_zeroO 800) hx hb (termBelow_zeroO 800)
        (fundO_congr ha hx hb (termBelow_zeroO 800) hx hb assumeHead (eqRefl _) (eqRefl _) (weakHead h2))
        (fundO_zero hx))) isCNF_zero)
    (andEL (fundO_props ha hx hb (weakHead h1) assumeHead (weakHead h2)))

theorem fundO_succ_eq_predSucc_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (PredSuccO (.var 0) (.var 2)) (FundO (.var 0) (.var 1) (.var 2)))))) := by
  let F := Form.all 700 (.all 701 (.imp (PredSuccO (.var 0) (.var 701)) (FundO (.var 0) (.var 700) (.var 701))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (predSuccO_boundIn _ _) (fundO_boundIn _ _ _))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨h1 | h2, hne1⟩
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_))
    have hCtx : ∀ f ∈ [PredSuccO (.var 0) (.var 701),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
      · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (FundO (.var 0) (.var 700) (.var 701)).freeVars := fun v hv =>
      hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine predSuccO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy))
      (allFreeBelow_horn fundBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
    · exact fundO_congr (termBelow_oneO 800) (termBelow_var (by omega)) (termBelow_zeroO 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqSymm (andER assumeHead)) (fundO_one (termBelow_var (by omega)))
    · haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
      simp only [F, Form.subst, predSuccO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below
        (allBoundIn_imp (predSuccO_boundIn _ _) (fundO_boundIn _ _ _)) (termBelow_var (by omega)))
        (allE_self 700 _ hIH)
      simp only [Form.subst, consO_subst, predSuccO_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (11 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      exact fundO_congr
        (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
        (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqSymm (andEL (andER assumeHead)))
        (fundO_cons_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (impE hI1 (andER (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (predSuccO_boundIn _ _) (fundO_boundIn _ _ _)))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, predSuccO_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (predSuccO_boundIn _ _) (fundO_boundIn _ _ _)) (termBelow_var (by omega))) h1
  simp only [Form.subst, predSuccO_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem fundO_succ_eq_predSucc {Γ : List Form} {a x b : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b)
    (h : Prov Γ (PredSuccO a b)) : Prov Γ (FundO a x b) := by
  have hi := inst012 (Γ := Γ) fundO_succ_eq_predSucc_closed
    (allBoundIn_imp (predSuccO_boundIn _ _) (fundO_boundIn _ _ _)) ha hx hb
  simp only [Form.subst,
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)), predSuccO_subst (x := 2) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)), predSuccO_subst (x := 908) (Or.inr (by omega)),
    fundO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 1) (Or.inl (by omega)), fundO_subst (x := 2) (Or.inl (by omega)),
    fundO_subst (x := 906) (Or.inr (by omega)), fundO_subst (x := 907) (Or.inr (by omega)), fundO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE hi h

/-! ## 13. Hardy Machine (`HardyStepO`, `HardyRun`, `HaltsIn`, and `H_Hardy`) -/

private theorem form_subst_bAll_ne {y x : Nat} (hyx : y ≠ x) (bnd : Term) (p : Form) (s : Term) :
    (Form.bAll y bnd p).subst x s = .bAll y (bnd.subst x s) (p.subst x s) := by
  simp [Form.bAll, Form.subst, Term.subst, hyx]

private theorem oneAdd {Γ : List Form} (t : Term) : Prov Γ (.eq (.add (.succ .zero) t) (.succ t)) :=
  eqTrans (succAdd .zero t) (congrSucc (zeroAdd t))

theorem hardyStepO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a y a' y' s : Term) :
    (HardyStepO a y a' y').subst x s =
      HardyStepO (a.subst x s) (y.subst x s) (a'.subst x s) (y'.subst x s) := by
  simp only [HardyStepO, Form.subst, form_subst_and, form_subst_or,
    fundO_subst hx, isSuccO_subst hx, Term.subst]

theorem hardyRun_subst {x : Nat} (hx : x < 852 ∨ 906 ≤ x) (b c T a y s : Term) :
    (HardyRun b c T a y).subst x s =
      HardyRun (b.subst x s) (c.subst x s) (T.subst x s) (a.subst x s) (y.subst x s) := by
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  simp only [HardyRun, form_subst_and, form_subst_bAll_ne (show hrI ≠ x by omega),
    form_subst_ex_ne (show hrA1 ≠ x by omega), form_subst_ex_ne (show hrX1 ≠ x by omega),
    form_subst_ex_ne (show hrA2 ≠ x by omega), form_subst_ex_ne (show hrX2 ≠ x by omega),
    form_subst_ex_ne (show hrY ≠ x by omega),
    betaAt_subst (show hrQ ≠ x by omega), pairT_subst, hardyStepO_subst hx9, Term.subst,
    show hrI ≠ x by omega, show hrA1 ≠ x by omega, show hrX1 ≠ x by omega,
    show hrA2 ≠ x by omega, show hrX2 ≠ x by omega, show hrY ≠ x by omega, ↓reduceIte]

theorem haltsIn_subst {x : Nat} (hx : x < 850 ∨ 906 ≤ x) (a y T s : Term) :
    (HaltsIn a y T).subst x s = HaltsIn (a.subst x s) (y.subst x s) (T.subst x s) := by
  simp only [HaltsIn, form_subst_ex_ne (show hrB ≠ x by omega), form_subst_ex_ne (show hrC ≠ x by omega),
    hardyRun_subst (x := x) (by omega), Term.subst, show hrB ≠ x by omega, show hrC ≠ x by omega, ↓reduceIte]

theorem hardyStepO_not_free {z : Nat} {a x a' x' : Term}
    (ha : z ∉ a.vars) (hx : z ∉ x.vars) (ha' : z ∉ a'.vars) (hx' : z ∉ x'.vars) :
    z ∉ (HardyStepO a x a' x').freeVars :=
  not_mem_freeVars_and (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, ha, hx, ha']))
    (not_mem_freeVars_or
      (not_mem_freeVars_and (hornDerivable_not_free isSuccBody_valid ha) (by simp [Form.freeVars, Term.vars, hx, hx']))
      (not_mem_freeVars_and (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid ha))
        (by simp [Form.freeVars, hx, hx'])))

theorem hardyRun_not_free {z : Nat} {b c T a x : Term}
    (hb : z ∉ b.vars) (hc : z ∉ c.vars) (hT : z ∉ T.vars) (ha : z ∉ a.vars) (hx : z ∉ x.vars) :
    z ∉ (HardyRun b c T a x).freeVars := by
  refine not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars]) (by simp [pairT_vars, ha, hx])) ?_
  refine not_mem_freeVars_and ?_ ?_
  · by_cases hzI : z = hrI
    · subst hzI; exact not_mem_freeVars_bAll (Or.inl rfl)
    · refine not_mem_freeVars_bAll (Or.inr ⟨hT, ?_⟩)
      by_cases h1 : z = hrA1; · subst h1; exact not_mem_freeVars_ex_self _ _
      by_cases h2 : z = hrX1; · subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
      by_cases h3 : z = hrA2; · subst h3; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))
      by_cases h4 : z = hrX2; · subst h4; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))
      refine not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr ?_)))))))
      exact not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars, hzI]) (by simp [pairT_vars, Term.vars, h1, h2]))
        (not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars, hzI]) (by simp [pairT_vars, Term.vars, h3, h4]))
          (hardyStepO_not_free (by simp [Term.vars, h1]) (by simp [Term.vars, h2]) (by simp [Term.vars, h3]) (by simp [Term.vars, h4])))
  · by_cases hzY : z = hrY
    · subst hzY; exact not_mem_freeVars_ex_self _ _
    · exact not_mem_freeVars_ex (Or.inr (betaAt_not_free hb hc hT (by simp [pairT_vars, Term.vars, hzY])))

theorem haltsIn_not_free {z : Nat} {a x T : Term}
    (ha : z ∉ a.vars) (hx : z ∉ x.vars) (hT : z ∉ T.vars) :
    z ∉ (HaltsIn a x T).freeVars := by
  by_cases hB : z = hrB; · subst hB; exact not_mem_freeVars_ex_self _ _
  by_cases hC : z = hrC; · subst hC; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
  exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
    (hardyRun_not_free (by simp [Term.vars, hB]) (by simp [Term.vars, hC]) hT ha hx))))

theorem hardyStepO_congr {Γ : List Form} {a1 x1 a1' x1' a2 x2 a2' x2' : Term}
    (ha1 : TermBelow 800 a1) (hx1 : TermBelow 800 x1) (ha1' : TermBelow 800 a1') (hx1' : TermBelow 800 x1')
    (ha2 : TermBelow 800 a2) (hx2 : TermBelow 800 x2) (ha2' : TermBelow 800 a2') (hx2' : TermBelow 800 x2')
    (ha : Prov Γ (.eq a1 a2)) (hx : Prov Γ (.eq x1 x2))
    (ha' : Prov Γ (.eq a1' a2')) (hx' : Prov Γ (.eq x1' x2'))
    (h : Prov Γ (HardyStepO a1 x1 a1' x1')) : Prov Γ (HardyStepO a2 x2 a2' x2') := by
  have h1 : Prov Γ (HardyStepO a2 x1 a1' x1') := by
    have hs := eqSubstCtx 906 a1 a2 (HardyStepO (.var 906) x1 a1' x1')
      (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) ha1) (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) ha2) ha
      (by simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
            term_subst_of_not_free x1 906 _ (termBelow_not_mem hx1 (by omega)),
            term_subst_of_not_free a1' 906 _ (termBelow_not_mem ha1' (by omega)),
            term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using h)
    simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
      term_subst_of_not_free x1 906 _ (termBelow_not_mem hx1 (by omega)),
      term_subst_of_not_free a1' 906 _ (termBelow_not_mem ha1' (by omega)),
      term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using hs
  have h2 : Prov Γ (HardyStepO a2 x2 a1' x1') := by
    have hs := eqSubstCtx 906 x1 x2 (HardyStepO a2 (.var 906) a1' x1')
      (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) hx1) (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) hx2) hx
      (by simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
            term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
            term_subst_of_not_free a1' 906 _ (termBelow_not_mem ha1' (by omega)),
            term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using h1)
    simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free a1' 906 _ (termBelow_not_mem ha1' (by omega)),
      term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using hs
  have h3 : Prov Γ (HardyStepO a2 x2 a2' x1') := by
    have hs := eqSubstCtx 906 a1' a2' (HardyStepO a2 x2 (.var 906) x1')
      (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) ha1') (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) ha2') ha'
      (by simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
            term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
            term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega)),
            term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using h2)
    simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega)),
      term_subst_of_not_free x1' 906 _ (termBelow_not_mem hx1' (by omega))] using hs
  have hs := eqSubstCtx 906 x1' x2' (HardyStepO a2 x2 a2' (.var 906))
    (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) hx1') (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) hx2') hx'
    (by simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
          term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
          term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega)),
          term_subst_of_not_free a2' 906 _ (termBelow_not_mem ha2' (by omega))] using h3)
  simpa [hardyStepO_subst (x := 906) (Or.inr (by omega)), Term.subst,
    term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega)),
    term_subst_of_not_free a2' 906 _ (termBelow_not_mem ha2' (by omega))] using hs

theorem haltsIn_congr {Γ : List Form} {a1 x1 T1 a2 x2 T2 : Term}
    (ha1 : TermBelow 800 a1) (hx1 : TermBelow 800 x1) (hT1 : TermBelow 800 T1)
    (ha2 : TermBelow 800 a2) (hx2 : TermBelow 800 x2) (hT2 : TermBelow 800 T2)
    (ha : Prov Γ (.eq a1 a2)) (hx : Prov Γ (.eq x1 x2)) (hT : Prov Γ (.eq T1 T2))
    (h : Prov Γ (HaltsIn a1 x1 T1)) : Prov Γ (HaltsIn a2 x2 T2) := by
  have h1 : Prov Γ (HaltsIn a2 x1 T1) := by
    have hs := eqSubstCtx 906 a1 a2 (HaltsIn (.var 906) x1 T1)
      (safe_of_boundIn_below (haltsIn_boundIn _ _ _) ha1) (safe_of_boundIn_below (haltsIn_boundIn _ _ _) ha2) ha
      (by simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
            term_subst_of_not_free x1 906 _ (termBelow_not_mem hx1 (by omega)),
            term_subst_of_not_free T1 906 _ (termBelow_not_mem hT1 (by omega))] using h)
    simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
      term_subst_of_not_free x1 906 _ (termBelow_not_mem hx1 (by omega)),
      term_subst_of_not_free T1 906 _ (termBelow_not_mem hT1 (by omega))] using hs
  have h2 : Prov Γ (HaltsIn a2 x2 T1) := by
    have hs := eqSubstCtx 906 x1 x2 (HaltsIn a2 (.var 906) T1)
      (safe_of_boundIn_below (haltsIn_boundIn _ _ _) hx1) (safe_of_boundIn_below (haltsIn_boundIn _ _ _) hx2) hx
      (by simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
            term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
            term_subst_of_not_free T1 906 _ (termBelow_not_mem hT1 (by omega))] using h1)
    simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
      term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
      term_subst_of_not_free T1 906 _ (termBelow_not_mem hT1 (by omega))] using hs
  have hs := eqSubstCtx 906 T1 T2 (HaltsIn a2 x2 (.var 906))
    (safe_of_boundIn_below (haltsIn_boundIn _ _ _) hT1) (safe_of_boundIn_below (haltsIn_boundIn _ _ _) hT2) hT
    (by simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
          term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
          term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega))] using h2)
  simpa [haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst,
    term_subst_of_not_free a2 906 _ (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free x2 906 _ (termBelow_not_mem hx2 (by omega))] using hs

theorem hardyStepO_succ {Γ : List Form} {a x a' : Term}
    (hf : Prov Γ (FundO a x a')) (hs : Prov Γ (IsSuccO a)) :
    Prov Γ (HardyStepO a x a' (.succ x)) :=
  andI hf (orIL (andI hs (eqRefl _)))

theorem hardyStepO_nonSucc {Γ : List Form} {a x a' : Term}
    (hf : Prov Γ (FundO a x a')) (hn : Prov Γ (.neg (IsSuccO a))) :
    Prov Γ (HardyStepO a x a' x) :=
  andI hf (orIR (andI hn (eqRefl _)))

theorem hardyStepO_zero {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (HardyStepO zeroO x zeroO x) :=
  hardyStepO_nonSucc (fundO_zero hx) isSuccO_not_zero

theorem hardyStepO_isCNF {Γ : List Form} {a x a' x' : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (ha' : TermBelow 800 a')
    (h1 : Prov Γ (IsCNF a)) (h2 : Prov Γ (HardyStepO a x a' x')) : Prov Γ (IsCNF a') :=
  fundO_isCNF ha hx ha' h1 (andEL h2)

theorem hardyStepO_total_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0))
      (.ex hv0 (.ex hv1 (HardyStepO (.var 0) (.var 1) (.var hv0) (.var hv1))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  haveP hEx := fundO_total (a := .var 0) (x := .var 1) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead
  refine exE_as hv0 10 hEx (fundO_boundIn _ _ _) (by omega)
    (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _))
    (not_mem_freeVars_ex_self hv0 _)
    (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _))
    (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
    (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [fundO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
  refine exI hv0 (.var 10) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hardyStepO_boundIn _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), hardyStepO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine orE (em (IsSuccO (.var 0))) ?_ ?_
  · refine exI hv1 (.succ (.var 1)) _ (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) (termBelow_succ (termBelow_var (by omega)))) ?_
    simp only [hardyStepO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact hardyStepO_succ (weakHead assumeHead) assumeHead
  · refine exI hv1 (.var 1) _ (safe_of_boundIn_below (hardyStepO_boundIn _ _ _ _) (termBelow_var (by omega))) ?_
    simp only [hardyStepO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
    exact hardyStepO_nonSucc (weakHead assumeHead) assumeHead

theorem hardyStepO_total {Γ : List Form} {a x : Term} (ha : TermBelow 800 a) (hx : TermBelow 800 x)
    (h : Prov Γ (IsRawE0 a)) : Prov Γ (.ex hv0 (.ex hv1 (HardyStepO a x (.var hv0) (.var hv1)))) := by
  have hi := inst01 (Γ := Γ) hardyStepO_total_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hardyStepO_boundIn _ _ _ _)))) ha hx
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    hardyStepO_subst (x := 0) (Or.inl (by omega)), hardyStepO_subst (x := 1) (Or.inl (by omega)),
    hardyStepO_subst (x := 906) (Or.inr (by omega)), hardyStepO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

theorem hardyStepO_unique {Γ : List Form} {a x a1 x1 a2 x2 : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x)
    (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (h1 : Prov Γ (HardyStepO a x a1 x1)) (h2 : Prov Γ (HardyStepO a x a2 x2)) :
    Prov Γ (.and (.eq a1 a2) (.eq x1 x2)) :=
  andI (fundO_unique ha hx ha1 ha2 (andEL h1) (andEL h2))
    (orE (andER h1)
      (orE (andER (weakHead h2))
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (andEL assumeHead) (andEL (weakHead assumeHead)))))
      (orE (andER (weakHead h2))
        (botE (negE (andEL (weakHead assumeHead)) (andEL assumeHead)))
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))))

theorem haltsIn_zero_closed : Derives (.all 0 (HaltsIn zeroO (.var 0) .zero)) := by
  refine allI 0 (freshInCtx_nil _) ?_
  let v0 := pairT zeroO (.var 0)
  have hv0B : TermBelow 800 v0 := termBelow_pairT (termBelow_zeroO 800) (termBelow_var (by omega))
  refine exI hrB v0 _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hardyRun_boundIn _ _ _ _ _)) hv0B) ?_
  simp only [form_subst_ex_ne (show hrC ≠ hrB by omega), hardyRun_subst (x := hrB) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (0 : Nat) ≠ hrB by omega]
  refine exI hrC (.succ v0) _ (safe_of_boundIn_below (hardyRun_boundIn _ _ _ _ _) (termBelow_succ hv0B)) ?_
  simp only [hardyRun_subst (x := hrC) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hrC by omega, term_subst_of_not_free v0 hrC _ (termBelow_not_mem hv0B (by omega))]
  haveP hInit := beta_init hrQ v0 (termBelow_not_mem hv0B (by omega))
  refine andI hInit (andI ?_ ?_)
  · exact bAllI hrI .zero (freshInCtx_nil _) (botE (negE (ltZeroCtx (.var hrI)) assumeHead))
  · refine exI hrY (.var 0) _ (betaAt_safe (Or.inr (by simp [Term.vars]))) ?_
    simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
      term_subst_of_not_free v0 hrY _ (termBelow_not_mem hv0B (by omega))]
    exact hInit

theorem haltsIn_zero {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (HaltsIn zeroO x .zero) := by
  have hi := inst0 (Γ := Γ) haltsIn_zero_closed (haltsIn_boundIn _ _ _) hx
  simp only [haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact hi

theorem haltsIn_zero_val_closed :
    Derives (.all 0 (.all 1 (.imp (HaltsIn (.var 0) (.var 1) .zero) (.eq (.var 0) zeroO)))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  refine exE2_as hrB hrC 10 11 assumeHead ⟨by omega, by omega⟩ (by omega) (hardyRun_boundIn _ _ _ _ _)
    (by omega) (by omega) (by omega)
    (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_nil _))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (freshInCtx_nil _))
    (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars])
    (freshInCtx_cons (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))
    (freshInCtx_cons (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))
    (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars])
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
  simp only [hardyRun_subst (x := hrB) (Or.inl (by omega)), hardyRun_subst (x := hrC) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (0 : Nat) ≠ hrB by omega, show (1 : Nat) ≠ hrB by omega,
    show (0 : Nat) ≠ hrC by omega, show (1 : Nat) ≠ hrC by omega, show (10 : Nat) ≠ hrC by omega]
  refine exE_as hrY 12 (andER (andER assumeHead)) (allBoundIn_betaAt (by omega) (by omega)) (by omega)
    (freshInCtx_cons (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
    (by simp [Form.freeVars, Term.vars])
    (freshInCtx_cons (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
    (by simp [Form.freeVars, Term.vars])
    (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) ?_
  simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
    show (10 : Nat) ≠ hrY by omega, show (11 : Nat) ≠ hrY by omega]
  haveP hEq := beta_unique hrQ hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
    (andEL (weakHead assumeHead)) assumeHead
  exact andEL (pair_inj hEq)

theorem haltsIn_zero_val {Γ : List Form} {a x : Term} (ha : TermBelow 800 a) (hx : TermBelow 800 x)
    (h : Prov Γ (HaltsIn a x .zero)) : Prov Γ (.eq a zeroO) := by
  have hi := inst01 (Γ := Γ) haltsIn_zero_val_closed (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) ha hx
  simp only [Form.subst, haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

private theorem inst01234 {Γ : List Form} {F : Form}
    (h : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 F))))))
    (hB : AllBoundIn 800 906 F) {t0 t1 t2 t3 t4 : Term}
    (ht0 : TermBelow 800 t0) (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) :
    Prov Γ ((((((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 906 t0).subst 907 t1).subst 908 t2).subst 909 t3).subst 910 t4) := by
  have h0 := allE (Γ := []) 0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))))) (fun z hz => by simp [Term.vars] at hz; omega)) h
  simp only [Form.subst, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, ↓reduceIte] at h0
  have h1 := allE (Γ := []) 1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (fun z hz => by rw [boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)))) (fun z hz => by simp [Term.vars] at hz; omega)) h0
  simp only [Form.subst, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, ↓reduceIte] at h1
  have h2 := allE (Γ := []) 2 (.var 908) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz))) (fun z hz => by simp [Term.vars] at hz; omega)) h1
  simp only [Form.subst, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, ↓reduceIte] at h2
  have h3 := allE (Γ := []) 3 (.var 909) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)) (fun z hz => by simp [Term.vars] at hz; omega)) h2
  simp only [Form.subst, show (4 : Nat) ≠ 3 by omega, ↓reduceIte] at h3
  have h4 := allE (Γ := []) 4 (.var 910) _ (safe_of_boundIn_outside
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz)
    (fun z hz => by simp [Term.vars] at hz; omega)) h3
  exact inst5 (Derives.gen 906 (Derives.gen 907 (Derives.gen 908 (Derives.gen 909 (Derives.gen 910 h4)))))
    (fun z hz => by dsimp [impList] at hz; rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz)
    ht0 ht1 ht2 ht3 ht4

theorem haltsIn_step_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (HardyStepO (.var 0) (.var 1) (.var 2) (.var 3))
        (.imp (HaltsIn (.var 2) (.var 3) (.var 4)) (HaltsIn (.var 0) (.var 1) (.succ (.var 4)))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have hCtx5 : ∀ f ∈ [HaltsIn (.var 2) (.var 3) (.var 4), HardyStepO (.var 0) (.var 1) (.var 2) (.var 3)],
      ∀ v, 5 ≤ v → v ∉ f.freeVars := by
    intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
    · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    · have he := List.mem_singleton.mp h1; subst he
      exact hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
  have hQ5 : ∀ v, 5 ≤ v → v ∉ (HaltsIn (.var 0) (.var 1) (.succ (.var 4))).freeVars := fun v hv =>
    haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
  refine exE2_as hrB hrC 10 11 assumeHead ⟨by omega, by omega⟩ (by omega) (hardyRun_boundIn _ _ _ _ _)
    (by omega) (by omega) (by omega)
    (fun f hf => hCtx5 f hf hrB (by omega)) (fun f hf => hCtx5 f hf hrC (by omega))
    (hQ5 hrB (by omega)) (hQ5 hrC (by omega))
    (fun f hf => hCtx5 f hf 10 (by omega)) (fun f hf => hCtx5 f hf 11 (by omega))
    (hQ5 10 (by omega)) (hQ5 11 (by omega))
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
  simp only [hardyRun_subst (x := hrB) (Or.inl (by omega)), hardyRun_subst (x := hrC) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (2 : Nat) ≠ hrB by omega, show (3 : Nat) ≠ hrB by omega,
    show (4 : Nat) ≠ hrB by omega, show (2 : Nat) ≠ hrC by omega, show (3 : Nat) ≠ hrC by omega,
    show (4 : Nat) ≠ hrC by omega, show (10 : Nat) ≠ hrC by omega]
  have hCtx12 : ∀ f ∈ [HardyRun (.var 10) (.var 11) (.var 4) (.var 2) (.var 3),
      HaltsIn (.var 2) (.var 3) (.var 4), HardyStepO (.var 0) (.var 1) (.var 2) (.var 3)],
      ∀ v, 12 ≤ v → v ∉ f.freeVars := by
    intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
    · exact hardyRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    · exact hCtx5 f h1 v (by omega)
  let b1 := pairT (.var 0) (.var 1)
  let c1 := Term.succ b1
  have hb1 : TermBelow 800 b1 := termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))
  haveP hCat := beta_concat 20 21 22 23 hrQ b1 c1 (.succ .zero) (.var 10) (.var 11) (.succ (.var 4))
    (by simp [List.nodup_cons])
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [b1, pairT_vars, Term.vars], by simp [c1, b1, pairT_vars, Term.vars], by simp [Term.vars],
               by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩)
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact fun f hf => hCtx12 f hf _ (by omega))
  refine exE2 20 21 (fun f hf => hCtx12 f hf 20 (by omega)) (fun f hf => hCtx12 f hf 21 (by omega))
    (hQ5 20 (by omega)) (hQ5 21 (by omega)) hCat ?_
  have hCatNf : ∀ v, (24 ≤ v ∧ v < 850) ∨ 906 ≤ v →
      v ∉ (Form.and
        (.bAll 22 (.succ .zero) (.all 23 (.imp (betaAt hrQ b1 c1 (.var 22) (.var 23)) (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))))
        (.bAll 22 (.succ (.var 4)) (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
          (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23)))))).freeVars := fun v hv =>
    not_mem_freeVars_and
      (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [b1, pairT_vars, Term.vars]; omega) (by simp [c1, b1, pairT_vars, Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
      (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
  -- Witness hrB := 20, hrC := 21
  refine exI hrB (.var 20) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hardyRun_boundIn _ _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hrC ≠ hrB by omega), hardyRun_subst (x := hrB) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (0 : Nat) ≠ hrB by omega, show (1 : Nat) ≠ hrB by omega, show (4 : Nat) ≠ hrB by omega]
  refine exI hrC (.var 21) _ (safe_of_boundIn_below (hardyRun_boundIn _ _ _ _ _) (termBelow_var (by omega))) ?_
  simp only [hardyRun_subst (x := hrC) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hrC by omega, show (1 : Nat) ≠ hrC by omega, show (4 : Nat) ≠ hrC by omega, show (20 : Nat) ≠ hrC by omega]
  -- Helper: transport (10, 11) at index j < S 4 to (20, 21) at S j
  have hShift : ∀ {Δ : List Form} {j v : Term}, TermBelow 800 j → 23 ∉ j.vars → TermBelow 800 v →
      Prov Δ (.bAll 22 (.succ (.var 4)) (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23))))) →
      Prov Δ (.lt j (.succ (.var 4))) →
      Prov Δ (betaAt hrQ (.var 10) (.var 11) j v) →
      Prov Δ (betaAt hrQ (.var 20) (.var 21) (.succ j) v) := by
    intro Δ j v hj hj23 hv hPart hLt hAt
    have hjQ : hrQ ∉ j.vars := termBelow_not_mem hj (by omega)
    have hvQ : hrQ ∉ v.vars := termBelow_not_mem hv (by omega)
    have h1 := bAllE 22 (.succ (.var 4)) j (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23)))) (by simp [Term.vars])
      (Or.inr ⟨hj23, ⟨betaAt_safe (Or.inr hjQ), betaAt_safe (Or.inr hjQ)⟩⟩) hPart hLt
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 22 by omega), Term.subst, ↓reduceIte,
      show (23 : Nat) ≠ 22 by omega, show (10 : Nat) ≠ 22 by omega, show (11 : Nat) ≠ 22 by omega,
      show (20 : Nat) ≠ 22 by omega, show (21 : Nat) ≠ 22 by omega] at h1
    have h2 := allE 23 v (.imp (betaAt hrQ (.var 10) (.var 11) j (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) j) (.var 23)))
      ⟨betaAt_safe (Or.inr hvQ), betaAt_safe (Or.inr hvQ)⟩ h1
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 23 by omega), Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ 23 by omega, show (11 : Nat) ≠ 23 by omega,
      show (20 : Nat) ≠ 23 by omega, show (21 : Nat) ≠ 23 by omega,
      term_subst_of_not_free j 23 _ hj23] at h2
    exact beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, hjQ]) hvQ
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, hjQ]) hvQ
      (eqRefl _) (eqRefl _) (oneAdd j) (eqRefl _) (impE h2 hAt)
  -- Entry 0: from part 1 of beta_concat + beta_init
  haveP hAt0 : betaAt hrQ (.var 20) (.var 21) .zero (pairT (.var 0) (.var 1)) := by
    have hb1Q : hrQ ∉ b1.vars := termBelow_not_mem hb1 (by omega)
    haveP h1 := bAllE 22 (.succ .zero) .zero (.all 23 (.imp (betaAt hrQ b1 c1 (.var 22) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))) (by simp [Term.vars])
      (Or.inr ⟨by simp [Term.vars], ⟨betaAt_safe (Or.inr (by simp [Term.vars])), betaAt_safe (Or.inr (by simp [Term.vars]))⟩⟩)
      (andEL assumeHead) (zeroLtSucc .zero)
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 22 by omega), Term.subst, ↓reduceIte,
      show (23 : Nat) ≠ 22 by omega, show (20 : Nat) ≠ 22 by omega, show (21 : Nat) ≠ 22 by omega,
      term_subst_of_not_free b1 22 _ (by simp [b1, pairT_vars, Term.vars]),
      term_subst_of_not_free c1 22 _ (by simp [c1, b1, pairT_vars, Term.vars])] at h1
    haveP h2 := allE 23 b1 (.imp (betaAt hrQ b1 c1 .zero (.var 23)) (betaAt hrQ (.var 20) (.var 21) .zero (.var 23)))
      ⟨betaAt_safe (Or.inr hb1Q), betaAt_safe (Or.inr hb1Q)⟩ h1
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 23 by omega), Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ 23 by omega, show (21 : Nat) ≠ 23 by omega,
      term_subst_of_not_free b1 23 _ (by simp [b1, pairT_vars, Term.vars]),
      term_subst_of_not_free c1 23 _ (by simp [c1, b1, pairT_vars, Term.vars])] at h2
    exact impE h2 (beta_init hrQ b1 hb1Q)
  refine andI hAt0 (andI ?_ ?_)
  · -- Step loop: ∀ hrI < S 4, ...
    have hCatHrI : hrI ∉ (Form.and
        (.bAll 22 (.succ .zero) (.all 23 (.imp (betaAt hrQ b1 c1 (.var 22) (.var 23)) (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))))
        (.bAll 22 (.succ (.var 4)) (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
          (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23)))))).freeVars :=
      not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [b1, pairT_vars, Term.vars]) (by simp [c1, b1, pairT_vars, Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
    refine bAllI hrI (.succ (.var 4))
      (freshInCtx_cons hCatHrI (fun f hf => hCtx12 f hf hrI (by omega))) ?_
    have hLoopGoalNf : ∀ v, (24 ≤ v ∧ v < 850) ∨ 906 ≤ v →
        v ∉ (Form.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
          (.and (betaAt hrQ (.var 20) (.var 21) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
          (.and (betaAt hrQ (.var 20) (.var 21) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
                (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))).freeVars := fun v hv =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
          (not_mem_freeVars_and
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
            (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))))
    -- Split hrI = 0 vs hrI = S (.var 24)
    refine casesNat 24 (.var hrI) (by simp [Term.vars])
      (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (hCatNf 24 (Or.inl (by omega))) (fun f hf => hCtx12 f hf 24 (by omega))))
      (hLoopGoalNf 24 (Or.inl (by omega))) ?_ ?_
    · -- hrI = 0: witness 0, 1, 2, 3
      haveP hAt1 : betaAt hrQ (.var 20) (.var 21) (.succ .zero) (pairT (.var 2) (.var 3)) :=
        hShift (termBelow_zero 800) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
          (andER (weakHead (weakHead assumeHead))) (zeroLtSucc (.var 4))
          (andEL (weakHead (weakHead (weakHead assumeHead))))
      have hStepB : AllBoundIn 800 906 (.and (betaAt hrQ (.var 20) (.var 21) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
          (.and (betaAt hrQ (.var 20) (.var 21) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
                (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))) :=
        allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))
      refine exI hrA1 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) hStepB))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrX1 ≠ hrA1 by omega), form_subst_ex_ne (show hrA2 ≠ hrA1 by omega),
        form_subst_ex_ne (show hrX2 ≠ hrA1 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega),
        pairT_subst, hardyStepO_subst (x := hrA1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrA1 by omega, show (21 : Nat) ≠ hrA1 by omega, show hrI ≠ hrA1 by omega,
        show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega]
      refine exI hrX1 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrA2 ≠ hrX1 by omega), form_subst_ex_ne (show hrX2 ≠ hrX1 by omega),
        form_subst_and, betaAt_subst (show hrQ ≠ hrX1 by omega), pairT_subst,
        hardyStepO_subst (x := hrX1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrX1 by omega, show (21 : Nat) ≠ hrX1 by omega, show hrI ≠ hrX1 by omega,
        show (0 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega]
      refine exI hrA2 (.var 2) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrX2 ≠ hrA2 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA2 by omega),
        pairT_subst, hardyStepO_subst (x := hrA2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrA2 by omega, show (21 : Nat) ≠ hrA2 by omega, show hrI ≠ hrA2 by omega,
        show (0 : Nat) ≠ hrA2 by omega, show (1 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega]
      refine exI hrX2 (.var 3) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))) (termBelow_var (by omega))) ?_
      simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
        hardyStepO_subst (x := hrX2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrX2 by omega, show (21 : Nat) ≠ hrX2 by omega, show hrI ≠ hrX2 by omega,
        show (0 : Nat) ≠ hrX2 by omega, show (1 : Nat) ≠ hrX2 by omega, show (2 : Nat) ≠ hrX2 by omega]
      exact andI
        (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (eqRefl _) (eqRefl _) (eqSymm assumeHead) (eqRefl _) (weakHead (weakHead hAt0)))
        (andI
          (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
            (eqRefl _) (eqRefl _) (congrSucc (eqSymm assumeHead)) (eqRefl _) hAt1)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    · -- hrI = S (.var 24): unpack HardyRun (10, 11) at 24 < 4 into 30, 31, 32, 33
      haveP h24Lt4 : .lt (.var 24) (.var 4) := succLtCancel (ltRwL (.succ (.var 4)) assumeHead (weakHead assumeHead))
      haveP hRun10Step := bAllE hrI (.var 4) (.var 24) _ (by simp [Term.vars])
        (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
              (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))))) (termBelow_var (by omega)))
        (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) h24Lt4
      simp only [form_subst_ex_ne (show hrA1 ≠ hrI by omega), form_subst_ex_ne (show hrX1 ≠ hrI by omega),
        form_subst_ex_ne (show hrA2 ≠ hrI by omega), form_subst_ex_ne (show hrX2 ≠ hrI by omega),
        form_subst_and, betaAt_subst (show hrQ ≠ hrI by omega), pairT_subst,
        hardyStepO_subst (x := hrI) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ hrI by omega, show (11 : Nat) ≠ hrI by omega,
        show hrA1 ≠ hrI by omega, show hrX1 ≠ hrI by omega, show hrA2 ≠ hrI by omega, show hrX2 ≠ hrI by omega] at hRun10Step
      have hStepCtxNf : ∀ v, (30 ≤ v ∧ v < 850) ∨ (853 ≤ v ∧ v < 857) →
          FreshInCtx v [.eq (.var hrI) (.succ (.var 24)), .lt (.var hrI) (.succ (.var 4)),
            .and (.bAll 22 (.succ .zero) (.all 23 (.imp (betaAt hrQ b1 c1 (.var 22) (.var 23)) (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))))
                 (.bAll 22 (.succ (.var 4)) (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
                   (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23))))),
            HardyRun (.var 10) (.var 11) (.var 4) (.var 2) (.var 3),
            HaltsIn (.var 2) (.var 3) (.var 4), HardyStepO (.var 0) (.var 1) (.var 2) (.var 3)] := by
        intro v hv
        refine freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
          (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
            (freshInCtx_cons ?_ (fun f hf => hCtx12 f hf v (by omega))))
        rcases hv with hlo | hhi
        · exact hCatNf v (Or.inl (by omega))
        · exact not_mem_freeVars_and
            (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
              (betaAt_not_free (by simp [b1, pairT_vars, Term.vars]; omega) (by simp [c1, b1, pairT_vars, Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
            (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
      have hBody10Nf : ∀ v, 30 ≤ v ∧ v < 850 →
          v ∉ (Form.and (betaAt hrQ (.var 10) (.var 11) (.var 24) (pairT (.var hrA1) (.var hrX1)))
            (.and (betaAt hrQ (.var 10) (.var 11) (.succ (.var 24)) (pairT (.var hrA2) (.var hrX2)))
                  (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).freeVars := fun v hv =>
        not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
          (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
            (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      refine exE4_as hrA1 hrX1 hrA2 hrX2 30 31 32 33 hRun10Step ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))
        ⟨by omega, by omega, by omega, by omega⟩
        ⟨hStepCtxNf hrA1 (Or.inr (by omega)), hStepCtxNf hrX1 (Or.inr (by omega)), hStepCtxNf hrA2 (Or.inr (by omega)), hStepCtxNf hrX2 (Or.inr (by omega))⟩
        ⟨not_mem_freeVars_ex_self _ _, not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)),
         not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))),
         not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))⟩
        ⟨hStepCtxNf 30 (Or.inl (by omega)), hStepCtxNf 31 (Or.inl (by omega)), hStepCtxNf 32 (Or.inl (by omega)), hStepCtxNf 33 (Or.inl (by omega))⟩
        ⟨hLoopGoalNf 30 (Or.inl (by omega)), hLoopGoalNf 31 (Or.inl (by omega)), hLoopGoalNf 32 (Or.inl (by omega)), hLoopGoalNf 33 (Or.inl (by omega))⟩
        ⟨hBody10Nf 30 (by omega), hBody10Nf 31 (by omega), hBody10Nf 32 (by omega), hBody10Nf 33 (by omega)⟩ ?_
      simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega), betaAt_subst (show hrQ ≠ hrX1 by omega),
        betaAt_subst (show hrQ ≠ hrA2 by omega), betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
        hardyStepO_subst (x := hrA1) (Or.inl (by omega)), hardyStepO_subst (x := hrX1) (Or.inl (by omega)),
        hardyStepO_subst (x := hrA2) (Or.inl (by omega)), hardyStepO_subst (x := hrX2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ hrA1 by omega, show (11 : Nat) ≠ hrA1 by omega, show (24 : Nat) ≠ hrA1 by omega,
        show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega,
        show (10 : Nat) ≠ hrX1 by omega, show (11 : Nat) ≠ hrX1 by omega, show (24 : Nat) ≠ hrX1 by omega,
        show (30 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega,
        show (10 : Nat) ≠ hrA2 by omega, show (11 : Nat) ≠ hrA2 by omega, show (24 : Nat) ≠ hrA2 by omega,
        show (30 : Nat) ≠ hrA2 by omega, show (31 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega,
        show (10 : Nat) ≠ hrX2 by omega, show (11 : Nat) ≠ hrX2 by omega, show (24 : Nat) ≠ hrX2 by omega,
        show (30 : Nat) ≠ hrX2 by omega, show (31 : Nat) ≠ hrX2 by omega, show (32 : Nat) ≠ hrX2 by omega]
      haveP hNew1 := hShift (termBelow_var (by omega)) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
        (andER (weakHead (weakHead (weakHead assumeHead)))) (ltTransCtx (weakHead h24Lt4) (ltSuccSelf (.var 4))) (andEL assumeHead)
      haveP hNew2 := hShift (termBelow_succ (termBelow_var (by omega))) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
        (andER (weakHead (weakHead (weakHead assumeHead)))) (succLtSucc (weakHead h24Lt4)) (andEL (andER assumeHead))
      refine exI hrA1 (.var 30) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrX1 ≠ hrA1 by omega), form_subst_ex_ne (show hrA2 ≠ hrA1 by omega),
        form_subst_ex_ne (show hrX2 ≠ hrA1 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega),
        pairT_subst, hardyStepO_subst (x := hrA1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrA1 by omega, show (21 : Nat) ≠ hrA1 by omega, show hrI ≠ hrA1 by omega,
        show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega]
      refine exI hrX1 (.var 31) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrA2 ≠ hrX1 by omega), form_subst_ex_ne (show hrX2 ≠ hrX1 by omega),
        form_subst_and, betaAt_subst (show hrQ ≠ hrX1 by omega), pairT_subst,
        hardyStepO_subst (x := hrX1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrX1 by omega, show (21 : Nat) ≠ hrX1 by omega, show hrI ≠ hrX1 by omega,
        show (30 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega]
      refine exI hrA2 (.var 32) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [form_subst_ex_ne (show hrX2 ≠ hrA2 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA2 by omega),
        pairT_subst, hardyStepO_subst (x := hrA2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrA2 by omega, show (21 : Nat) ≠ hrA2 by omega, show hrI ≠ hrA2 by omega,
        show (30 : Nat) ≠ hrA2 by omega, show (31 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega]
      refine exI hrX2 (.var 33) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))) (termBelow_var (by omega))) ?_
      simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
        hardyStepO_subst (x := hrX2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (20 : Nat) ≠ hrX2 by omega, show (21 : Nat) ≠ hrX2 by omega, show hrI ≠ hrX2 by omega,
        show (30 : Nat) ≠ hrX2 by omega, show (31 : Nat) ≠ hrX2 by omega, show (32 : Nat) ≠ hrX2 by omega]
      exact andI
        (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqRefl _) hNew1)
        (andI
          (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
            (eqRefl _) (eqRefl _) (congrSucc (eqSymm (weakHead assumeHead))) (eqRefl _) hNew2)
          (andER (andER assumeHead)))
  · -- End entry at S 4
    have hCatHrY : hrY ∉ (Form.and
        (.bAll 22 (.succ .zero) (.all 23 (.imp (betaAt hrQ b1 c1 (.var 22) (.var 23)) (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))))
        (.bAll 22 (.succ (.var 4)) (.all 23 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 22) (.var 23))
          (betaAt hrQ (.var 20) (.var 21) (.add (.succ .zero) (.var 22)) (.var 23)))))).freeVars :=
      not_mem_freeVars_and
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [b1, pairT_vars, Term.vars]) (by simp [c1, b1, pairT_vars, Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
        (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
    refine exE_as hrY 24 (andER (andER (weakHead assumeHead))) (allBoundIn_betaAt (by omega) (by omega)) (by omega)
      (freshInCtx_cons hCatHrY (fun f hf => hCtx12 f hf hrY (by omega)))
      (not_mem_freeVars_ex_self _ _)
      (freshInCtx_cons (hCatNf 24 (Or.inl (by omega))) (fun f hf => hCtx12 f hf 24 (by omega)))
      (not_mem_freeVars_ex (Or.inr (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]))))
      (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) ?_
    simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ hrY by omega, show (11 : Nat) ≠ hrY by omega, show (4 : Nat) ≠ hrY by omega]
    refine exI hrY (.var 24) _ (betaAt_safe (Or.inr (by simp [Term.vars]))) ?_
    simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrY by omega, show (21 : Nat) ≠ hrY by omega, show (4 : Nat) ≠ hrY by omega]
    exact hShift (termBelow_var (by omega)) (by simp [Term.vars]) (termBelow_pairT (termBelow_zeroO 800) (termBelow_var (by omega)))
      (andER (weakHead assumeHead)) (ltSuccSelf (.var 4)) assumeHead

theorem haltsIn_step {Γ : List Form} {a x a' x' T : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (ha' : TermBelow 800 a')
    (hx' : TermBelow 800 x') (hT : TermBelow 800 T)
    (hstep : Prov Γ (HardyStepO a x a' x')) (hh : Prov Γ (HaltsIn a' x' T)) :
    Prov Γ (HaltsIn a x (.succ T)) := by
  have hi := inst01234 (Γ := Γ) haltsIn_step_closed
    (allBoundIn_imp (hardyStepO_boundIn _ _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (haltsIn_boundIn _ _ _)))
    ha hx ha' hx' hT
  simp only [Form.subst,
    hardyStepO_subst (x := 0) (Or.inl (by omega)), hardyStepO_subst (x := 1) (Or.inl (by omega)),
    hardyStepO_subst (x := 2) (Or.inl (by omega)), hardyStepO_subst (x := 3) (Or.inl (by omega)),
    hardyStepO_subst (x := 4) (Or.inl (by omega)),
    hardyStepO_subst (x := 906) (Or.inr (by omega)), hardyStepO_subst (x := 907) (Or.inr (by omega)),
    hardyStepO_subst (x := 908) (Or.inr (by omega)), hardyStepO_subst (x := 909) (Or.inr (by omega)),
    hardyStepO_subst (x := 910) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)),
    haltsIn_subst (x := 2) (Or.inl (by omega)), haltsIn_subst (x := 3) (Or.inl (by omega)),
    haltsIn_subst (x := 4) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)),
    haltsIn_subst (x := 908) (Or.inr (by omega)), haltsIn_subst (x := 909) (Or.inr (by omega)),
    haltsIn_subst (x := 910) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a' 909 _ (termBelow_not_mem ha' (by omega)), term_subst_of_not_free a' 910 _ (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free x' 910 _ (termBelow_not_mem hx' (by omega))] at hi
  exact impE (impE hi hstep) hh

theorem haltsIn_unstep_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (HaltsIn (.var 0) (.var 1) (.succ (.var 2)))
      (.ex hv0 (.ex hv1 (.and (HardyStepO (.var 0) (.var 1) (.var hv0) (.var hv1))
                              (HaltsIn (.var hv0) (.var hv1) (.var 2))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  let Q := Form.ex hv0 (.ex hv1 (.and (HardyStepO (.var 0) (.var 1) (.var hv0) (.var hv1))
                                      (HaltsIn (.var hv0) (.var hv1) (.var 2))))
  have hQnf : ∀ v, 3 ≤ v → v ∉ Q.freeVars := fun v hv => by
    by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
    by_cases h1 : v = hv1; · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
    exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars, h0]) (by simp [Term.vars, h1]))
      (haltsIn_not_free (by simp [Term.vars, h0]) (by simp [Term.vars, h1]) (by simp [Term.vars]; omega))))))
  have hCtx3 : ∀ f ∈ [HaltsIn (.var 0) (.var 1) (.succ (.var 2))], ∀ v, 3 ≤ v → v ∉ f.freeVars := by
    intro f hf v hv; have he := List.mem_singleton.mp hf; subst he
    exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
  -- Unpack HaltsIn 0 1 (S 2) into 10, 11
  refine exE2_as hrB hrC 10 11 assumeHead ⟨by omega, by omega⟩ (by omega) (hardyRun_boundIn _ _ _ _ _)
    (by omega) (by omega) (by omega)
    (fun f hf => hCtx3 f hf hrB (by omega)) (fun f hf => hCtx3 f hf hrC (by omega))
    (hQnf hrB (by omega)) (hQnf hrC (by omega))
    (fun f hf => hCtx3 f hf 10 (by omega)) (fun f hf => hCtx3 f hf 11 (by omega))
    (hQnf 10 (by omega)) (hQnf 11 (by omega))
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (hardyRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
  simp only [hardyRun_subst (x := hrB) (Or.inl (by omega)), hardyRun_subst (x := hrC) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (0 : Nat) ≠ hrB by omega, show (1 : Nat) ≠ hrB by omega,
    show (2 : Nat) ≠ hrB by omega, show (0 : Nat) ≠ hrC by omega, show (1 : Nat) ≠ hrC by omega,
    show (2 : Nat) ≠ hrC by omega, show (10 : Nat) ≠ hrC by omega]
  have hCtx12 : ∀ f ∈ [HardyRun (.var 10) (.var 11) (.succ (.var 2)) (.var 0) (.var 1),
      HaltsIn (.var 0) (.var 1) (.succ (.var 2))], ∀ v, 12 ≤ v → v ∉ f.freeVars := by
    intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
    · exact hardyRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    · exact hCtx3 f h1 v (by omega)
  -- Instantiate step 0 of HardyRun 10 11 (S 2) 0 1, unpack into 12, 13, 14, 15
  haveP hStep0 := bAllE hrI (.succ (.var 2)) .zero _ (by simp [Term.vars])
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))))) (termBelow_zero 800))
    (andEL (andER assumeHead)) (zeroLtSucc (.var 2))
  simp only [form_subst_ex_ne (show hrA1 ≠ hrI by omega), form_subst_ex_ne (show hrX1 ≠ hrI by omega),
    form_subst_ex_ne (show hrA2 ≠ hrI by omega), form_subst_ex_ne (show hrX2 ≠ hrI by omega),
    form_subst_and, betaAt_subst (show hrQ ≠ hrI by omega), pairT_subst,
    hardyStepO_subst (x := hrI) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (10 : Nat) ≠ hrI by omega, show (11 : Nat) ≠ hrI by omega,
    show hrA1 ≠ hrI by omega, show hrX1 ≠ hrI by omega, show hrA2 ≠ hrI by omega, show hrX2 ≠ hrI by omega] at hStep0
  have hB0nf : ∀ v, 12 ≤ v ∧ v < 850 →
      v ∉ (Form.and (betaAt hrQ (.var 10) (.var 11) .zero (pairT (.var hrA1) (.var hrX1)))
        (.and (betaAt hrQ (.var 10) (.var 11) (.succ .zero) (pairT (.var hrA2) (.var hrX2)))
              (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).freeVars := fun v hv =>
    not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]; omega))
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]; omega))
        (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  refine exE4_as hrA1 hrX1 hrA2 hrX2 12 13 14 15 hStep0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨fun f hf => hCtx12 f hf hrA1 (by omega), fun f hf => hCtx12 f hf hrX1 (by omega),
     fun f hf => hCtx12 f hf hrA2 (by omega), fun f hf => hCtx12 f hf hrX2 (by omega)⟩
    ⟨hQnf hrA1 (by omega), hQnf hrX1 (by omega), hQnf hrA2 (by omega), hQnf hrX2 (by omega)⟩
    ⟨fun f hf => hCtx12 f hf 12 (by omega), fun f hf => hCtx12 f hf 13 (by omega),
     fun f hf => hCtx12 f hf 14 (by omega), fun f hf => hCtx12 f hf 15 (by omega)⟩
    ⟨hQnf 12 (by omega), hQnf 13 (by omega), hQnf 14 (by omega), hQnf 15 (by omega)⟩
    ⟨hB0nf 12 (by omega), hB0nf 13 (by omega), hB0nf 14 (by omega), hB0nf 15 (by omega)⟩ ?_
  simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega), betaAt_subst (show hrQ ≠ hrX1 by omega),
    betaAt_subst (show hrQ ≠ hrA2 by omega), betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
    hardyStepO_subst (x := hrA1) (Or.inl (by omega)), hardyStepO_subst (x := hrX1) (Or.inl (by omega)),
    hardyStepO_subst (x := hrA2) (Or.inl (by omega)), hardyStepO_subst (x := hrX2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    show (10 : Nat) ≠ hrA1 by omega, show (11 : Nat) ≠ hrA1 by omega,
    show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega,
    show (10 : Nat) ≠ hrX1 by omega, show (11 : Nat) ≠ hrX1 by omega,
    show (12 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega,
    show (10 : Nat) ≠ hrA2 by omega, show (11 : Nat) ≠ hrA2 by omega,
    show (12 : Nat) ≠ hrA2 by omega, show (13 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega,
    show (10 : Nat) ≠ hrX2 by omega, show (11 : Nat) ≠ hrX2 by omega,
    show (12 : Nat) ≠ hrX2 by omega, show (13 : Nat) ≠ hrX2 by omega, show (14 : Nat) ≠ hrX2 by omega]
  have hCtx16 : ∀ f ∈ [Form.and (betaAt hrQ (.var 10) (.var 11) .zero (pairT (.var 12) (.var 13)))
        (.and (betaAt hrQ (.var 10) (.var 11) (.succ .zero) (pairT (.var 14) (.var 15)))
              (HardyStepO (.var 12) (.var 13) (.var 14) (.var 15))),
      HardyRun (.var 10) (.var 11) (.succ (.var 2)) (.var 0) (.var 1),
      HaltsIn (.var 0) (.var 1) (.succ (.var 2))], ∀ v, 16 ≤ v → v ∉ f.freeVars := by
    intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
    · exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]; omega))
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]; omega))
          (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    · exact hCtx12 f h1 v (by omega)
  -- Identify (12, 13) = (0, 1) via beta_unique + pair_inj
  haveP hEq01 := pair_inj (beta_unique hrQ hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
    (andEL assumeHead) (andEL (weakHead assumeHead)))
  haveP hStep01 := hardyStepO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    (andEL hEq01) (andER hEq01) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
  -- Slice (10, 11) starting at offset 1, length S 2, into (20, 21)
  haveP hSlice := beta_slice_exists 20 21 22 23 hrQ (.var 10) (.var 11) (.succ .zero) (.succ (.var 2))
    (by simp [List.nodup_cons])
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩)
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact fun f hf => hCtx16 f hf _ (by omega))
  refine exE2 20 21 (fun f hf => hCtx16 f hf 20 (by omega)) (fun f hf => hCtx16 f hf 21 (by omega))
    (hQnf 20 (by omega)) (hQnf 21 (by omega)) hSlice ?_
  have hSlNf : ∀ v, (24 ≤ v ∧ v < 850) ∨ (850 ≤ v ∧ v < 858) →
      v ∉ (Form.bAll 22 (.succ (.var 2)) (.all 23 (.imp
        (betaAt hrQ (.var 10) (.var 11) (.add (.succ .zero) (.var 22)) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23))))).freeVars := fun v hv =>
    not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)
  -- Helper: transport (10, 11) at S j (j < S 2) to (20, 21) at j
  have hUnshift : ∀ {Δ : List Form} {j v : Term}, TermBelow 800 j → 23 ∉ j.vars → TermBelow 800 v →
      Prov Δ (.bAll 22 (.succ (.var 2)) (.all 23 (.imp
        (betaAt hrQ (.var 10) (.var 11) (.add (.succ .zero) (.var 22)) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23))))) →
      Prov Δ (.lt j (.succ (.var 2))) →
      Prov Δ (betaAt hrQ (.var 10) (.var 11) (.succ j) v) →
      Prov Δ (betaAt hrQ (.var 20) (.var 21) j v) := by
    intro Δ j v hj hj23 hv hSl hLt hAt
    have hjQ : hrQ ∉ j.vars := termBelow_not_mem hj (by omega)
    have hvQ : hrQ ∉ v.vars := termBelow_not_mem hv (by omega)
    have h1 := bAllE 22 (.succ (.var 2)) j (.all 23 (.imp
        (betaAt hrQ (.var 10) (.var 11) (.add (.succ .zero) (.var 22)) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))) (by simp [Term.vars])
      (Or.inr ⟨hj23, ⟨betaAt_safe (Or.inr hjQ), betaAt_safe (Or.inr hjQ)⟩⟩) hSl hLt
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 22 by omega), Term.subst, ↓reduceIte,
      show (23 : Nat) ≠ 22 by omega, show (10 : Nat) ≠ 22 by omega, show (11 : Nat) ≠ 22 by omega,
      show (20 : Nat) ≠ 22 by omega, show (21 : Nat) ≠ 22 by omega] at h1
    have h2 := allE 23 v (.imp (betaAt hrQ (.var 10) (.var 11) (.add (.succ .zero) j) (.var 23))
        (betaAt hrQ (.var 20) (.var 21) j (.var 23)))
      ⟨betaAt_safe (Or.inr hvQ), betaAt_safe (Or.inr hvQ)⟩ h1
    simp only [Form.subst, betaAt_subst (show hrQ ≠ 23 by omega), Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ 23 by omega, show (11 : Nat) ≠ 23 by omega,
      show (20 : Nat) ≠ 23 by omega, show (21 : Nat) ≠ 23 by omega,
      term_subst_of_not_free j 23 _ hj23] at h2
    exact impE h2 (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars, hjQ]) hvQ
      (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars, hjQ]) hvQ
      (eqRefl _) (eqRefl _) (eqSymm (oneAdd j)) (eqRefl _) hAt)
  -- Witness hv0 := 14, hv1 := 15
  refine exI hv0 (.var 14) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (hardyStepO_boundIn _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and,
    hardyStepO_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega,
    show (2 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 15) _ (safe_of_boundIn_below
    (allBoundIn_and (hardyStepO_boundIn _ _ _ _) (haltsIn_boundIn _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, hardyStepO_subst (x := hv1) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega,
    show (2 : Nat) ≠ hv1 by omega, show (14 : Nat) ≠ hv1 by omega]
  refine andI (weakHead hStep01) ?_
  -- Witness hrB := 20, hrC := 21 for HaltsIn 14 15 2
  refine exI hrB (.var 20) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hardyRun_boundIn _ _ _ _ _)) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hrC ≠ hrB by omega), hardyRun_subst (x := hrB) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hrC ≠ hrB by omega, show (14 : Nat) ≠ hrB by omega, show (15 : Nat) ≠ hrB by omega, show (2 : Nat) ≠ hrB by omega]
  refine exI hrC (.var 21) _ (safe_of_boundIn_below (hardyRun_boundIn _ _ _ _ _) (termBelow_var (by omega))) ?_
  simp only [hardyRun_subst (x := hrC) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (14 : Nat) ≠ hrC by omega, show (15 : Nat) ≠ hrC by omega, show (2 : Nat) ≠ hrC by omega, show (20 : Nat) ≠ hrC by omega]
  refine andI ?_ (andI ?_ ?_)
  · -- Entry 0: from (10, 11) at 1
    exact hUnshift (termBelow_zero 800) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      assumeHead (zeroLtSucc (.var 2)) (andEL (andER (weakHead assumeHead)))
  · -- Step loop: ∀ hrI < 2
    refine bAllI hrI (.var 2) (freshInCtx_cons (hSlNf hrI (Or.inr (by omega))) (fun f hf => hCtx16 f hf hrI (by omega))) ?_
    have hGoalNf : ∀ v, 24 ≤ v ∧ v < 850 →
        v ∉ (Form.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
          (.and (betaAt hrQ (.var 20) (.var 21) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
          (.and (betaAt hrQ (.var 20) (.var 21) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
                (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))).freeVars := fun v hv =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
          (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
            (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))))
    -- Alias hrI to fresh 24 < 800 via ∃ 24, 24 = hrI
    haveP hEx24 : .ex 24 (.eq (.var 24) (.var hrI)) :=
      exI 24 (.var hrI) (.eq (.var 24) (.var hrI)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
    refine exE 24
      (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
        (freshInCtx_cons (hSlNf 24 (Or.inl (by omega))) (fun f hf => hCtx16 f hf 24 (by omega))))
      (hGoalNf 24 (by omega)) hEx24 ?_
    haveP h24Lt2 : .lt (.var 24) (.var 2) := ltRwL (.var 2) (eqSymm assumeHead) (weakHead assumeHead)
    haveP hStepS24 := bAllE hrI (.succ (.var 2)) (.succ (.var 24)) _ (by simp [Term.vars])
      (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
            (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))))) (termBelow_succ (termBelow_var (by omega))))
      (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (succLtSucc h24Lt2)
    simp only [form_subst_ex_ne (show hrA1 ≠ hrI by omega), form_subst_ex_ne (show hrX1 ≠ hrI by omega),
      form_subst_ex_ne (show hrA2 ≠ hrI by omega), form_subst_ex_ne (show hrX2 ≠ hrI by omega),
      form_subst_and, betaAt_subst (show hrQ ≠ hrI by omega), pairT_subst,
      hardyStepO_subst (x := hrI) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ hrI by omega, show (11 : Nat) ≠ hrI by omega,
      show hrA1 ≠ hrI by omega, show hrX1 ≠ hrI by omega, show hrA2 ≠ hrI by omega, show hrX2 ≠ hrI by omega] at hStepS24
    have hLoopCtxNf : ∀ v, (30 ≤ v ∧ v < 850) ∨ (853 ≤ v ∧ v < 857) →
        FreshInCtx v [.eq (.var 24) (.var hrI), .lt (.var hrI) (.var 2),
          .bAll 22 (.succ (.var 2)) (.all 23 (.imp
            (betaAt hrQ (.var 10) (.var 11) (.add (.succ .zero) (.var 22)) (.var 23))
            (betaAt hrQ (.var 20) (.var 21) (.var 22) (.var 23)))),
          Form.and (betaAt hrQ (.var 10) (.var 11) .zero (pairT (.var 12) (.var 13)))
            (.and (betaAt hrQ (.var 10) (.var 11) (.succ .zero) (pairT (.var 14) (.var 15)))
                  (HardyStepO (.var 12) (.var 13) (.var 14) (.var 15))),
          HardyRun (.var 10) (.var 11) (.succ (.var 2)) (.var 0) (.var 1),
          HaltsIn (.var 0) (.var 1) (.succ (.var 2))] := fun v hv =>
      freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
        (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
          (freshInCtx_cons (hSlNf v (by omega)) (fun f hf => hCtx16 f hf v (by omega))))
    have hBS24Nf : ∀ v, 30 ≤ v ∧ v < 850 →
        v ∉ (Form.and (betaAt hrQ (.var 10) (.var 11) (.succ (.var 24)) (pairT (.var hrA1) (.var hrX1)))
          (.and (betaAt hrQ (.var 10) (.var 11) (.succ (.succ (.var 24))) (pairT (.var hrA2) (.var hrX2)))
                (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).freeVars := fun v hv =>
      not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
          (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine exE4_as hrA1 hrX1 hrA2 hrX2 30 31 32 33 hStepS24 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨hLoopCtxNf hrA1 (Or.inr (by omega)), hLoopCtxNf hrX1 (Or.inr (by omega)), hLoopCtxNf hrA2 (Or.inr (by omega)), hLoopCtxNf hrX2 (Or.inr (by omega))⟩
      ⟨not_mem_freeVars_ex_self _ _, not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))⟩
      ⟨hLoopCtxNf 30 (Or.inl (by omega)), hLoopCtxNf 31 (Or.inl (by omega)), hLoopCtxNf 32 (Or.inl (by omega)), hLoopCtxNf 33 (Or.inl (by omega))⟩
      ⟨hGoalNf 30 (by omega), hGoalNf 31 (by omega), hGoalNf 32 (by omega), hGoalNf 33 (by omega)⟩
      ⟨hBS24Nf 30 (by omega), hBS24Nf 31 (by omega), hBS24Nf 32 (by omega), hBS24Nf 33 (by omega)⟩ ?_
    simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega), betaAt_subst (show hrQ ≠ hrX1 by omega),
      betaAt_subst (show hrQ ≠ hrA2 by omega), betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
      hardyStepO_subst (x := hrA1) (Or.inl (by omega)), hardyStepO_subst (x := hrX1) (Or.inl (by omega)),
      hardyStepO_subst (x := hrA2) (Or.inl (by omega)), hardyStepO_subst (x := hrX2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ hrA1 by omega, show (11 : Nat) ≠ hrA1 by omega, show (24 : Nat) ≠ hrA1 by omega,
      show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega,
      show (10 : Nat) ≠ hrX1 by omega, show (11 : Nat) ≠ hrX1 by omega, show (24 : Nat) ≠ hrX1 by omega,
      show (30 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega,
      show (10 : Nat) ≠ hrA2 by omega, show (11 : Nat) ≠ hrA2 by omega, show (24 : Nat) ≠ hrA2 by omega,
      show (30 : Nat) ≠ hrA2 by omega, show (31 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega,
      show (10 : Nat) ≠ hrX2 by omega, show (11 : Nat) ≠ hrX2 by omega, show (24 : Nat) ≠ hrX2 by omega,
      show (30 : Nat) ≠ hrX2 by omega, show (31 : Nat) ≠ hrX2 by omega, show (32 : Nat) ≠ hrX2 by omega]
    haveP hNew1 := hUnshift (termBelow_var (by omega)) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      (weakHead (weakHead (weakHead assumeHead))) (ltTransCtx (weakHead h24Lt2) (ltSuccSelf (.var 2))) (andEL assumeHead)
    haveP hNew2 := hUnshift (termBelow_succ (termBelow_var (by omega))) (by simp [Term.vars]) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      (weakHead (weakHead (weakHead assumeHead))) (succLtSucc (weakHead h24Lt2)) (andEL (andER assumeHead))
    refine exI hrA1 (.var 30) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))))) (termBelow_var (by omega))) ?_
    simp only [form_subst_ex_ne (show hrX1 ≠ hrA1 by omega), form_subst_ex_ne (show hrA2 ≠ hrA1 by omega),
      form_subst_ex_ne (show hrX2 ≠ hrA1 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by omega),
      pairT_subst, hardyStepO_subst (x := hrA1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrA1 by omega, show (21 : Nat) ≠ hrA1 by omega, show hrI ≠ hrA1 by omega,
      show hrX1 ≠ hrA1 by omega, show hrA2 ≠ hrA1 by omega, show hrX2 ≠ hrA1 by omega]
    refine exI hrX1 (.var 31) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))) (termBelow_var (by omega))) ?_
    simp only [form_subst_ex_ne (show hrA2 ≠ hrX1 by omega), form_subst_ex_ne (show hrX2 ≠ hrX1 by omega),
      form_subst_and, betaAt_subst (show hrQ ≠ hrX1 by omega), pairT_subst,
      hardyStepO_subst (x := hrX1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrX1 by omega, show (21 : Nat) ≠ hrX1 by omega, show hrI ≠ hrX1 by omega,
      show (30 : Nat) ≠ hrX1 by omega, show hrA2 ≠ hrX1 by omega, show hrX2 ≠ hrX1 by omega]
    refine exI hrA2 (.var 32) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))) (termBelow_var (by omega))) ?_
    simp only [form_subst_ex_ne (show hrX2 ≠ hrA2 by omega), form_subst_and, betaAt_subst (show hrQ ≠ hrA2 by omega),
      pairT_subst, hardyStepO_subst (x := hrA2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrA2 by omega, show (21 : Nat) ≠ hrA2 by omega, show hrI ≠ hrA2 by omega,
      show (30 : Nat) ≠ hrA2 by omega, show (31 : Nat) ≠ hrA2 by omega, show hrX2 ≠ hrA2 by omega]
    refine exI hrX2 (.var 33) _ (safe_of_boundIn_below
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))) (termBelow_var (by omega))) ?_
    simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrX2 by omega), pairT_subst,
      hardyStepO_subst (x := hrX2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrX2 by omega, show (21 : Nat) ≠ hrX2 by omega, show hrI ≠ hrX2 by omega,
      show (30 : Nat) ≠ hrX2 by omega, show (31 : Nat) ≠ hrX2 by omega, show (32 : Nat) ≠ hrX2 by omega]
    exact andI
      (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
        (eqRefl _) (eqRefl _) (weakHead assumeHead) (eqRefl _) hNew1)
      (andI
        (beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (eqRefl _) (eqRefl _) (congrSucc (weakHead assumeHead)) (eqRefl _) hNew2)
        (andER (andER assumeHead)))
  · -- End at 2: from (10, 11) at S 2
    refine exE_as hrY 24 (andER (andER (weakHead (weakHead assumeHead)))) (allBoundIn_betaAt (by omega) (by omega)) (by omega)
      (freshInCtx_cons (hSlNf hrY (Or.inr (by omega))) (fun f hf => hCtx16 f hf hrY (by omega)))
      (not_mem_freeVars_ex_self _ _)
      (freshInCtx_cons (hSlNf 24 (Or.inl (by omega))) (fun f hf => hCtx16 f hf 24 (by omega)))
      (not_mem_freeVars_ex (Or.inr (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]))))
      (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) ?_
    simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ hrY by omega, show (11 : Nat) ≠ hrY by omega, show (2 : Nat) ≠ hrY by omega]
    refine exI hrY (.var 24) _ (betaAt_safe (Or.inr (by simp [Term.vars]))) ?_
    simp only [betaAt_subst (show hrQ ≠ hrY by omega), pairT_subst, Term.subst, ↓reduceIte,
      show (20 : Nat) ≠ hrY by omega, show (21 : Nat) ≠ hrY by omega, show (2 : Nat) ≠ hrY by omega]
    exact hUnshift (termBelow_var (by omega)) (by simp [Term.vars]) (termBelow_pairT (termBelow_zeroO 800) (termBelow_var (by omega)))
      (weakHead assumeHead) (ltSuccSelf (.var 2)) assumeHead

theorem haltsIn_unstep {Γ : List Form} {a x T : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hT : TermBelow 800 T)
    (hh : Prov Γ (HaltsIn a x (.succ T))) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (HardyStepO a x (.var hv0) (.var hv1))
                                   (HaltsIn (.var hv0) (.var hv1) T)))) := by
  have hi := inst012 (Γ := Γ) haltsIn_unstep_closed
    (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (hardyStepO_boundIn _ _ _ _) (haltsIn_boundIn _ _ _))))) ha hx hT
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    hardyStepO_subst (x := 0) (Or.inl (by omega)), hardyStepO_subst (x := 1) (Or.inl (by omega)), hardyStepO_subst (x := 2) (Or.inl (by omega)),
    hardyStepO_subst (x := 906) (Or.inr (by omega)), hardyStepO_subst (x := 907) (Or.inr (by omega)), hardyStepO_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE hi hh

theorem H_Hardy_iff_exists : Derives (.iff H_Hardy H_Hardy_exists) := by
  have hHnf : ∀ v, v ∉ H_Hardy.freeVars := fun v => by
    by_cases h0 : v = 0; · subst h0; exact not_mem_freeVars_all (Or.inl rfl)
    by_cases h1 : v = 1; · subst h1; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))
    refine not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
      (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars, h0, h1])) ?_))))
    by_cases h2 : v = 2; · subst h2; exact not_mem_freeVars_ex_self _ _
    exact not_mem_freeVars_ex (Or.inr (haltsIn_not_free (by simp [Term.vars, h1]) (by simp [Term.vars, h0]) (by simp [Term.vars, h2])))
  have hEnf : ∀ v, v ∉ H_Hardy_exists.freeVars := fun v => by
    by_cases h0 : v = 0; · subst h0; exact not_mem_freeVars_all (Or.inl rfl)
    by_cases h1 : v = 1; · subst h1; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex_self _ _))
    by_cases h2 : v = 2; · subst h2; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))
    exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (not_mem_freeVars_and (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars, h0, h1]))
        (haltsIn_not_free (by simp [Term.vars, h1]) (by simp [Term.vars, h0]) (by simp [Term.vars, h2]))))))))
  refine iffI (Γ := []) ?_ ?_
  · -- H_Hardy → H_Hardy_exists
    refine allI 0 (freshInCtx_cons (hHnf 0) (freshInCtx_nil _)) ?_
    haveP hTauEx := tauO_total (k := .succ (.succ (.succ (.var 0))))
      (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega)))))
    refine exE_as hv0 1 hTauEx (tauO_boundIn _ _) (by omega)
      (freshInCtx_cons (hHnf hv0) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]))
        (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))
      (freshInCtx_cons (hHnf 1) (freshInCtx_nil _)) (not_mem_freeVars_ex_self _ _)
      (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) ?_
    simp only [tauO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    haveP hTEx := impE (allE_self 1 _ (allE_self 0 _ (weakHead assumeHead))) assumeHead
    refine exE 2
      (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]))
        (freshInCtx_cons (hHnf 2) (freshInCtx_nil _)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) hTEx ?_
    exact exI_self 1 _ (exI_self 2 _ (andI (weakHead assumeHead) assumeHead))
  · -- H_Hardy_exists → H_Hardy
    refine allI 0 (freshInCtx_cons (hEnf 0) (freshInCtx_nil _)) ?_
    haveP hFor10 : .all 10 (.imp (TauO (.succ (.succ (.succ (.var 0)))) (.var 10))
        (.ex 2 (HaltsIn (.var 10) (.var 0) (.var 2)))) := by
      refine allI 10 (freshInCtx_cons (hEnf 10) (freshInCtx_nil _)) (impI ?_)
      haveP hEx := allE_self 0 _ (weakHead assumeHead)
      refine exE2 1 2
        (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_cons (hEnf 1) (freshInCtx_nil _)))
        (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_cons (hEnf 2) (freshInCtx_nil _)))
        (not_mem_freeVars_ex (Or.inr (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_ex_self _ _) hEx ?_
      haveP hEq := tauO_unique (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega)))))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL assumeHead) (weakHead assumeHead)
      exact exI_self 2 _ (haltsIn_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        hEq (eqRefl _) (eqRefl _) (andER assumeHead))
    refine allI 1 (freshInCtx_cons (hEnf 1) (freshInCtx_nil _)) ?_
    haveP h1 := allE 10 (.var 1) _ (safe_of_boundIn_below (lo := 2) (hi := 906)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (haltsIn_boundIn _ _ _))))
      (termBelow_var (by omega))) hFor10
    simp only [Form.subst, form_subst_ex_ne (show (2 : Nat) ≠ 10 by omega),
      tauO_subst (x := 10) (Or.inl (by omega)), haltsIn_subst (x := 10) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 10 by omega, show (2 : Nat) ≠ 10 by omega] at h1
    exact h1

#print axioms cmpO_total
#print axioms cmpO_unique
#print axioms ltO_trans
#print axioms addO_isCNF
#print axioms repeatOmegaO_lt_omegaPow
#print axioms tauO_isCNF
#print axioms predSuccO_props
#print axioms fundO_props
#print axioms haltsIn_step
#print axioms haltsIn_unstep
#print axioms H_Hardy_iff_exists

end PAKit.CNF

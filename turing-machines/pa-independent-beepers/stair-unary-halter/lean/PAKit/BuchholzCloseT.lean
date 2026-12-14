import PAKit.BuchholzInst

/-!
# Term Closing (`CloseT`), Object Term Substitution (`SubstTO`), and Evaluation Bounds

Defines:
- `SubstTO x w a b` (Horn encoding of `ObjectCon`'s `gST` term substitution),
- `CloseT env t out` (closing `ObjectCon` terms under an environment `env` with eager constant folding),
and proves:
- `envEq_shadow_var_var`, `envEq_swap_var_var`, `pair_add_lt`,
- `CloseT` constructors and per-constructor inversions (`closeT_tv_inv`, `closeT_tz_inv`, `closeT_ts_inv`, `closeT_bin_inv`),
- `closeT_isTermO`, `closeT_unique`, `closeT_total`, `closeT_termOk`, `closeT_closed_isConst`,
- `closeT_envEq`, `closeT_notFreeTO`, `instT_closeT`, `closeT_substTO`,
- `closeT_eval_bound` (`EnvBound env s → CloseT env t (constF n) → Pow2O ((s + 2) * t) p → n + 2 ≤ p`).
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

/-! ## 0. Extra `EnvEq` and Arithmetic Helpers -/

theorem envEq_shadow_var_var {Γ : List Form} {x env : Term}
    (hx : TermBelow 800 x) (henv : TermBelow 800 env) :
    Prov Γ (EnvEq (consL (bindVar x) (consL (bindVar x) env)) (consL (bindVar x) env)) :=
  envAgreeExcept_cons_bindVar_eq_envEq hx (termBelow_consL (termBelow_bindVar hx) henv) henv
    (envAgreeExcept_of_bindVar hx henv)

theorem envEq_swap_var_var {Γ : List Form} {y x env : Term}
    (hy : TermBelow 800 y) (hx : TermBelow 800 x) (henv : TermBelow 800 env)
    (hne : Prov Γ (.neg (.eq y x))) :
    Prov Γ (EnvEq (consL (bindVar y) (consL (bindVar x) env)) (consL (bindVar x) (consL (bindVar y) env))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (.neg (.eq (.var 0) (.var 1)))
      (EnvEq (consL (bindVar (.var 0)) (consL (bindVar (.var 1)) (.var 2)))
             (consL (bindVar (.var 1)) (consL (bindVar (.var 0)) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hΓ3 : CtxFreeBelow 3 _ := ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 3)
    refine envEq_intro 10 11 ⟨by omega, by omega⟩
      (termBelow_consL (termBelow_bindVar (tbV8 0)) (termBelow_consL (termBelow_bindVar (tbV8 1)) (tbV8 2)))
      (termBelow_consL (termBelow_bindVar (tbV8 1)) (termBelow_consL (termBelow_bindVar (tbV8 0)) (tbV8 2)))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (ctxFreeBelow_fresh hΓ3 (by omega)) (ctxFreeBelow_fresh hΓ3 (by omega))
      (termBelow_not_mem (termBelow_consL (termBelow_bindVar (termBelow_var (N := 10) (x := 0) (by omega))) (termBelow_consL (termBelow_bindVar (termBelow_var (N := 10) (x := 1) (by omega))) (termBelow_var (N := 10) (x := 2) (by omega)))) (by omega))
      (termBelow_not_mem (termBelow_consL (termBelow_bindVar (termBelow_var (N := 10) (x := 1) (by omega))) (termBelow_consL (termBelow_bindVar (termBelow_var (N := 10) (x := 0) (by omega))) (termBelow_var (N := 10) (x := 2) (by omega)))) (by omega))
      (termBelow_not_mem (termBelow_consL (termBelow_bindVar (termBelow_var (N := 11) (x := 0) (by omega))) (termBelow_consL (termBelow_bindVar (termBelow_var (N := 11) (x := 1) (by omega))) (termBelow_var (N := 11) (x := 2) (by omega)))) (by omega))
      (termBelow_not_mem (termBelow_consL (termBelow_bindVar (termBelow_var (N := 11) (x := 1) (by omega))) (termBelow_consL (termBelow_bindVar (termBelow_var (N := 11) (x := 0) (by omega))) (termBelow_var (N := 11) (x := 2) (by omega)))) (by omega))
      ?_
    have hDir : ∀ {Δ} {a b e z r : Term}, TermBelow 800 a → TermBelow 800 b → TermBelow 800 e → TermBelow 800 z → TermBelow 800 r →
        Prov Δ (.neg (.eq a b)) → Prov Δ (LookupEnv (consL (bindVar a) (consL (bindVar b) e)) z r) →
        Prov Δ (LookupEnv (consL (bindVar b) (consL (bindVar a) e)) z r) := fun {Δ a b e z r} ha hb he hz hr hab hl => by
      refine orE (em (.eq z a)) ?_ ?_
      · have hResB : Prov (.eq z a :: Δ) (.eq r resBound) := lookupEnv_bindVar_eq_inv ha (termBelow_consL (termBelow_bindVar hb) he) hr
          (lookupEnv_congr (termBelow_consL (termBelow_bindVar ha) (termBelow_consL (termBelow_bindVar hb) he)) hz hr
            (termBelow_consL (termBelow_bindVar ha) (termBelow_consL (termBelow_bindVar hb) he)) ha hr
            (eqRefl _) assumeHead (eqRefl _) (weakHead hl))
        have hbz : Prov (.eq z a :: Δ) (.neg (.eq b z)) := negI (negE (weakHead (weakHead hab)) (eqTrans (eqSymm (weakHead assumeHead)) (eqSymm assumeHead)))
        exact lookupEnv_bindVar_ne hb (termBelow_consL (termBelow_bindVar ha) he) hz hr hbz
          (lookupEnv_congr (termBelow_consL (termBelow_bindVar ha) he) ha (termBelow_resBound 800)
            (termBelow_consL (termBelow_bindVar ha) he) hz hr (eqRefl _) (eqSymm assumeHead) (eqSymm hResB) (lookupEnv_bindVar_eq ha he))
      · have haz : Prov (.neg (.eq z a) :: Δ) (.neg (.eq a z)) := negI (negE (weakHead assumeHead) (eqSymm assumeHead))
        have hl1 := lookupEnv_bindVar_ne_inv ha (termBelow_consL (termBelow_bindVar hb) he) hz hr haz (weakHead hl)
        refine orE (em (.eq z b)) ?_ ?_
        · have hResB : Prov (.eq z b :: .neg (.eq z a) :: Δ) (.eq r resBound) := lookupEnv_bindVar_eq_inv hb he hr
            (lookupEnv_congr (termBelow_consL (termBelow_bindVar hb) he) hz hr (termBelow_consL (termBelow_bindVar hb) he) hb hr
              (eqRefl _) assumeHead (eqRefl _) (weakHead hl1))
          exact lookupEnv_congr (termBelow_consL (termBelow_bindVar hb) (termBelow_consL (termBelow_bindVar ha) he)) hb (termBelow_resBound 800)
            (termBelow_consL (termBelow_bindVar hb) (termBelow_consL (termBelow_bindVar ha) he)) hz hr
            (eqRefl _) (eqSymm assumeHead) (eqSymm hResB) (lookupEnv_bindVar_eq hb (termBelow_consL (termBelow_bindVar ha) he))
        · have hbz : Prov (.neg (.eq z b) :: .neg (.eq z a) :: Δ) (.neg (.eq b z)) := negI (negE (weakHead assumeHead) (eqSymm assumeHead))
          have hl2 := lookupEnv_bindVar_ne_inv hb he hz hr hbz (weakHead hl1)
          exact lookupEnv_bindVar_ne hb (termBelow_consL (termBelow_bindVar ha) he) hz hr hbz
            (lookupEnv_bindVar_ne ha he hz hr (weakHead haz) hl2)
    exact iffI (hDir (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 10) (tbV8 11) (weakHead assumeHead) assumeHead)
      (hDir (tbV8 1) (tbV8 0) (tbV8 2) (tbV8 10) (tbV8 11) (negI (negE (weakHead (weakHead assumeHead)) (eqSymm assumeHead))) assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (envEq_boundIn _ _)) hy hx henv
  simp only [Form.subst, consT_subst, tagT_subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free y 907 x (termBelow_not_mem hy (by omega)), term_subst_of_not_free y 908 env (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega))] at hi
  exact impE hi hne

/-- `a + b < pairT a b` (hence `a + b + 1 ≤ pairT a b`). -/
theorem pair_add_lt {Γ : List Form} (a b : Term) : Prov Γ (.lt (.add a b) (pairT a b)) := by
  refine orE (em (.eq (.add a b) .zero)) ?_ ?_
  · exact ltRwL (pairT a b) (eqSymm assumeHead) (pair_pos a b)
  · have h1 : Prov (.neg (.eq (.add a b) .zero) :: Γ) (.le (.succ .zero) (.add a b)) := succLeOfLt (posOfNeZero assumeHead)
    have hmul : Prov (.neg (.eq (.add a b) .zero) :: Γ) (.le (.add a b) (.mul (.add a b) (.add a b))) :=
      leRwL (.mul (.add a b) (.add a b)) (eqTrans (mulSucc (.add a b) .zero) (eqTrans (congrAddL (.add a b) (mulZero (.add a b))) (zeroAdd (.add a b))))
        (mulLeMulL (.add a b) h1)
    exact ltLeTransCtx (ltSuccSelf (.add a b))
      (succLeOfLt (leLtTransCtx (leTransCtx hmul (leftLeAdd (.mul (.add a b) (.add a b)) a)) (ltSuccSelf _)))

/-- `(a + 2) * (b + 2) ≥ a + b + 2`. -/
theorem add_two_le_mul_two {Γ : List Form} (a b : Term) :
    Prov Γ (.le (.succ (.succ (.add a b))) (.mul (.succ (.succ a)) (.succ (.succ b)))) := by
  have h1 : Prov Γ (.eq (.mul (.succ (.succ a)) (.succ (.succ b)))
      (.add (.add (.mul (.succ (.succ a)) b) (.succ (.succ a))) (.succ (.succ a)))) :=
    eqTrans (mulSucc (.succ (.succ a)) (.succ b)) (congrAddL (.succ (.succ a)) (mulSucc (.succ (.succ a)) b))
  have hb : Prov Γ (.le b (.mul (.succ (.succ a)) b)) :=
    leRwL (.mul (.succ (.succ a)) b) (eqTrans (succMul .zero b) (eqTrans (congrAddL b (zeroMul b)) (zeroAdd b)))
      (mulLeMulR b (succLeOfLt (zeroLtSucc (.succ a))))
  have h2 : Prov Γ (.le (.add b (.succ (.succ a))) (.add (.mul (.succ (.succ a)) b) (.succ (.succ a)))) :=
    addLeAddR (.succ (.succ a)) hb
  have h3 : Prov Γ (.eq (.add b (.succ (.succ a))) (.succ (.succ (.add a b)))) :=
    eqTrans (addComm b (.succ (.succ a))) (eqTrans (succAdd (.succ a) b) (congrSucc (succAdd a b)))
  exact leRwR (.succ (.succ (.add a b))) (eqSymm h1)
    (leTransCtx (leRwL _ h3 h2) (leftLeAdd (.add (.mul (.succ (.succ a)) b) (.succ (.succ a))) (.succ (.succ a))))

/-- `(a + 2) * (b + 2) ≥ a * b + 2`. -/
theorem mul_two_le_mul_two {Γ : List Form} (a b : Term) :
    Prov Γ (.le (.succ (.succ (.mul a b))) (.mul (.succ (.succ a)) (.succ (.succ b)))) := by
  have h1 : Prov Γ (.eq (.mul (.succ (.succ a)) (.succ (.succ b)))
      (.add (.add (.mul (.succ (.succ a)) b) (.succ (.succ a))) (.succ (.succ a)))) :=
    eqTrans (mulSucc (.succ (.succ a)) (.succ b)) (congrAddL (.succ (.succ a)) (mulSucc (.succ (.succ a)) b))
  have hm : Prov Γ (.le (.mul a b) (.mul (.succ (.succ a)) b)) :=
    mulLeMulR b (leTransCtx (leOfLt (ltSuccSelf a)) (leOfLt (ltSuccSelf (.succ a))))
  have h2 : Prov Γ (.le (.add (.mul a b) (.succ (.succ .zero))) (.add (.mul (.succ (.succ a)) b) (.succ (.succ a)))) :=
    leTransCtx (addLeAddR (.succ (.succ .zero)) hm)
      (addLeAddL (.mul (.succ (.succ a)) b) (succLeOfLt (succLtSucc (zeroLtSucc a))))
  have h3 : Prov Γ (.eq (.add (.mul a b) (.succ (.succ .zero))) (.succ (.succ (.mul a b)))) :=
    eqTrans (addSucc (.mul a b) (.succ .zero)) (congrSucc (eqTrans (addSucc (.mul a b) .zero) (congrSucc (addZero (.mul a b)))))
  exact leRwR (.succ (.succ (.mul a b))) (eqSymm h1)
    (leTransCtx (leRwL _ h3 h2) (leftLeAdd (.add (.mul (.succ (.succ a)) b) (.succ (.succ a))) (.succ (.succ a))))

/-! ## 1. Object-Level Term Substitution (`SubstTO x w a b`, matching `ObjectCon.gST`) -/

def substTOBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tvO (.var hv0)) (.var hv1)))) (.pure (IsTermO (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tvO (.var hv2)) (tvO (.var hv2)))))
        (.and (.pure (IsTermO (.var hv1))) (.pure (.neg (.eq (.var hv2) (.var hv0)))))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) tzO tzO))) (.pure (IsTermO (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tsO (.var hv2)) (tsO (.var hv3)))))
        (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (taO (.var hv2) (.var hv3)) (taO (.var hv4) (.var hv5)))))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tmO (.var hv2) (.var hv3)) (tmO (.var hv4) (.var hv5)))))
        (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))))

theorem substTOBody_valid : substTOBody.Valid [] := by
  have hBin : ∀ k, HornBody.Valid [] (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.pure (.eq (.var hornV) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5))))))
      (.and (.req (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))) (.req (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))) := fun k =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))))),
       ⟨valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp))))),
       ⟨valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp))), valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero) (valid_term_tag 1 valid_term_zero)),
       valid_pure_horn isTermOBody_valid (valid_term_var (Or.inr (by simp)))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 2 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 2 (valid_term_var (Or.inr (by simp))))),
       valid_term_pair4 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩,
    ⟨hBin 3, hBin 4⟩⟩⟩⟩⟩

def SubstTO (x w a b : Term) : Form := hornDerivable substTOBody (pair4T x w a b)

theorem substTO_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (x w a b s : Term) :
    (SubstTO x w a b).subst z s = SubstTO (x.subst z s) (w.subst z s) (a.subst z s) (b.subst z s) := by
  simp only [SubstTO, horn_subst substTOBody_valid hz, Code.pairT_subst]
theorem substTO_boundIn (x w a b : Term) : AllBoundIn 800 906 (SubstTO x w a b) := hornDerivable_boundIn substTOBody_valid _
theorem substTO_congr {Γ : List Form} {x1 w1 a1 b1 x2 w2 a2 b2 : Term}
    (hx1 : TermBelow 800 x1) (hw1 : TermBelow 800 w1) (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1)
    (hx2 : TermBelow 800 x2) (hw2 : TermBelow 800 w2) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (.eq x1 x2)) (h2 : Prov Γ (.eq w1 w2)) (h3 : Prov Γ (.eq a1 a2)) (h4 : Prov Γ (.eq b1 b2))
    (h : Prov Γ (SubstTO x1 w1 a1 b1)) : Prov Γ (SubstTO x2 w2 a2 b2) :=
  hornDerivable_congr substTOBody_valid (termBelow_pair4T hx1 hw1 ha1 hb1) (termBelow_pair4T hx2 hw2 ha2 hb2) (pair4_congr h1 h2 h3 h4) h

theorem substTO_eval_subst (u : Term) :
    (substTOBody.eval (hornDerivable substTOBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.and (.eq u (pair4T (.var hv0) (.var hv1) (tvO (.var hv0)) (.var hv1))) (IsTermO (.var hv1)))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair4T (.var hv0) (.var hv1) (tvO (.var hv2)) (tvO (.var hv2)))) (.and (IsTermO (.var hv1)) (.neg (.eq (.var hv2) (.var hv0))))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq u (pair4T (.var hv0) (.var hv1) tzO tzO)) (IsTermO (.var hv1)))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair4T (.var hv0) (.var hv1) (tsO (.var hv2)) (tsO (.var hv3)))) (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (taO (.var hv2) (.var hv3)) (taO (.var hv4) (.var hv5))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair4T (.var hv0) (.var hv1) (tmO (.var hv2) (.var hv3)) (tmO (.var hv4) (.var hv5))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold substTOBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hornV) (Or.inl (by omega)),
    horn_subst substTOBody_valid (x := hornV) (Or.inl (by omega)), SubstTO, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]

theorem substTO_tv_eq {Γ : List Form} {x w : Term} (hx : TermBelow 800 x) (hw : TermBelow 800 w)
    (htw : Prov Γ (IsTermO w)) : Prov Γ (SubstTO x w (tvO x) w) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_tvO hx) hw) ?_
  rw [substTO_eval_subst]; refine orIL ?_
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (isTermO_boundIn _))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega))]
  refine exI_b hv1 w _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (isTermO_boundIn _)) hw ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega))]
  exact andI (eqRefl _) htw

theorem substTO_tv_ne {Γ : List Form} {x w v : Term} (hx : TermBelow 800 x) (hw : TermBelow 800 w) (hv : TermBelow 800 v)
    (htw : Prov Γ (IsTermO w)) (hne : Prov Γ (.neg (.eq v x))) : Prov Γ (SubstTO x w (tvO v) (tvO v)) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_tvO hv) (termBelow_tvO hv)) ?_
  rw [substTO_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)), term_subst_of_not_free v hv0 x (termBelow_not_mem hv (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)), term_subst_of_not_free v hv1 w (termBelow_not_mem hv (by omega))]
  refine exI_b hv2 v _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (isTermO_boundIn _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))) hv ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv2 v (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 v (termBelow_not_mem hw (by omega)), term_subst_of_not_free v hv2 v (termBelow_not_mem hv (by omega))]
  exact andI (eqRefl _) (andI htw hne)

theorem substTO_tz {Γ : List Form} {x w : Term} (hx : TermBelow 800 x) (hw : TermBelow 800 w)
    (htw : Prov Γ (IsTermO w)) : Prov Γ (SubstTO x w tzO tzO) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_tzO 800) (termBelow_tzO 800)) ?_
  rw [substTO_eval_subst]; refine orIR (orIR (orIL ?_))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (isTermO_boundIn _))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    isTermO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega))]
  refine exI_b hv1 w _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (isTermO_boundIn _)) hw ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega))]
  exact andI (eqRefl _) htw

theorem substTO_ts {Γ : List Form} {x w a b : Term} (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (SubstTO x w a b)) : Prov Γ (SubstTO x w (tsO a) (tsO b)) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_tsO ha) (termBelow_tsO hb)) ?_
  rw [substTO_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (substTO_boundIn _ _ _ _))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv0 x (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv0 x (termBelow_not_mem hb (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (substTO_boundIn _ _ _ _)))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv1 w (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv1 w (termBelow_not_mem hb (by omega))]
  refine exI_b hv2 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (substTO_boundIn _ _ _ _))) ha ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv2 a (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv2 a (termBelow_not_mem hb (by omega))]
  refine exI_b hv3 b _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (substTO_boundIn _ _ _ _)) hb ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv3 b (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 b (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a hv3 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free b hv3 b (termBelow_not_mem hb (by omega))]
  exact andI (eqRefl _) h

private theorem substTO_bin_aux {Γ : List Form} (k : Nat) {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.eq (pair4T x w (tagT k (pairT a1 a2)) (tagT k (pairT b1 b2))) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
      (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))) := by
  refine exI_b hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))))))) hx ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv0 x (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv0 x (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv0 x (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv0 x (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv0 x (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv1 w _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))))))) hw ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free x hv1 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv1 w (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv1 w (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv1 w (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv1 w (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv2 a1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))))) ha1 ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free x hv2 a1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv2 a1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv2 a1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv2 a1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv2 a1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv2 a1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv3 a2 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))))) ha2 ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free x hv3 a2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv3 a2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv3 a2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv3 a2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv3 a2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv3 a2 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv4 b1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _)))) hb1 ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free x hv4 b1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv4 b1 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv4 b1 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv4 b1 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv4 b1 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv4 b1 (termBelow_not_mem hb2 (by omega))]
  refine exI_b hv5 b2 _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (substTO_boundIn _ _ _ _) (substTO_boundIn _ _ _ _))) hb2 ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, substTO_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free x hv5 b2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free w hv5 b2 (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a1 hv5 b2 (termBelow_not_mem ha1 (by omega)), term_subst_of_not_free a2 hv5 b2 (termBelow_not_mem ha2 (by omega)),
    term_subst_of_not_free b1 hv5 b2 (termBelow_not_mem hb1 (by omega)), term_subst_of_not_free b2 hv5 b2 (termBelow_not_mem hb2 (by omega))]
  exact andI (eqRefl _) (andI h1 h2)

theorem substTO_ta {Γ : List Form} {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) : Prov Γ (SubstTO x w (taO a1 a2) (taO b1 b2)) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_taO ha1 ha2) (termBelow_taO hb1 hb2)) ?_
  rw [substTO_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (substTO_bin_aux 3 hx hw ha1 ha2 hb1 hb2 h1 h2)))))

theorem substTO_tm {Γ : List Form} {x w a1 a2 b1 b2 : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (SubstTO x w a1 b1)) (h2 : Prov Γ (SubstTO x w a2 b2)) : Prov Γ (SubstTO x w (tmO a1 a2) (tmO b1 b2)) := by
  refine horn_intro substTOBody_valid (termBelow_pair4T hx hw (termBelow_tmO ha1 ha2) (termBelow_tmO hb1 hb2)) ?_
  rw [substTO_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (substTO_bin_aux 4 hx hw ha1 ha2 hb1 hb2 h1 h2)))))

/-! ## 2. Term Closing (`CloseT env t out`) -/

def closeTBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))))
        (.pure (LookupEnv (.var hv0) (.var hv1) resBound)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))))
        (.pure (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2))))))))
  (.or (.ex hv0 (.pure (.eq (.var hornV) (pair3T (.var hv0) tzO (constF .zero)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3))))
        (.and (.pure (FoldSucc (.var hv2) (.var hv3))) (.req (pair3T (.var hv0) (.var hv1) (.var hv2)))))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5))))
        (.and (.pure (FoldAdd (.var hv3) (.var hv4) (.var hv5)))
        (.and (.req (pair3T (.var hv0) (.var hv1) (.var hv3))) (.req (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5))))
        (.and (.pure (FoldMul (.var hv3) (.var hv4) (.var hv5)))
        (.and (.req (pair3T (.var hv0) (.var hv1) (.var hv3))) (.req (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))

theorem closeTBody_valid : closeTBody.Valid [] := by
  have hBin : ∀ (k : Nat) (isMul : Bool), HornBody.Valid []
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5))))
        (.and (.pure (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5)))
        (.and (.req (pair3T (.var hv0) (.var hv1) (.var hv3))) (.req (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))) := fun k isMul =>
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
    ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp)))
          (valid_term_tag k (valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_foldBinT k isMul (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        ⟨valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
         valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 1 (valid_term_var (Or.inr (by simp))))),
       valid_pure_horn lookupEnvBody_valid (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 valid_term_zero))⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp)))) (valid_term_tag 0 (valid_term_var (Or.inr (by simp))))),
       valid_pure_horn lookupEnvBody_valid (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 (valid_term_var (Or.inr (by simp)))))⟩⟩⟩⟩,
    ⟨⟨by omega, by omega, by simp,
      valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_tag 1 valid_term_zero) (valid_term_tag 0 valid_term_zero))⟩,
    ⟨⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp, ⟨by omega, by omega, by simp,
      ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_tag 2 (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
       ⟨valid_pure_foldSucc (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
        valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩⟩⟩⟩⟩⟩,
    ⟨hBin 3 false, hBin 4 true⟩⟩⟩⟩⟩

def CloseT (env t out : Term) : Form := hornDerivable closeTBody (pair3T env t out)

theorem closeT_subst {z : Nat} (hz : z < 900 ∨ 906 ≤ z) (env t out s : Term) :
    (CloseT env t out).subst z s = CloseT (env.subst z s) (t.subst z s) (out.subst z s) := by
  simp only [CloseT, horn_subst closeTBody_valid hz, Code.pairT_subst]
theorem closeT_boundIn (env t out : Term) : AllBoundIn 800 906 (CloseT env t out) := hornDerivable_boundIn closeTBody_valid _
theorem closeT_congr {Γ : List Form} {e1 t1 o1 e2 t2 o2 : Term}
    (he1 : TermBelow 800 e1) (ht1 : TermBelow 800 t1) (ho1 : TermBelow 800 o1)
    (he2 : TermBelow 800 e2) (ht2 : TermBelow 800 t2) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (.eq e1 e2)) (h2 : Prov Γ (.eq t1 t2)) (h3 : Prov Γ (.eq o1 o2))
    (h : Prov Γ (CloseT e1 t1 o1)) : Prov Γ (CloseT e2 t2 o2) :=
  hornDerivable_congr closeTBody_valid (termBelow_pair3T he1 ht1 ho1) (termBelow_pair3T he2 ht2 ho2) (pair3_congr h1 h2 h3) h

theorem closeT_eval_subst (u : Term) :
    (closeTBody.eval (hornDerivable closeTBody)).subst hornV u =
    .or (.ex hv0 (.ex hv1 (.and (.eq u (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq u (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
    (.or (.ex hv0 (.eq u (pair3T (.var hv0) tzO (constF .zero))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq u (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3))) (.and (FoldSucc (.var hv2) (.var hv3)) (CloseT (.var hv0) (.var hv1) (.var hv2))))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5)) (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (CloseT (.var hv0) (.var hv2) (.var hv4)))))))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq u (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
          (.and (FoldMul (.var hv3) (.var hv4) (.var hv5)) (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (CloseT (.var hv0) (.var hv2) (.var hv4))))))))))))))) := by
  conv => lhs; arg 1; arg 2; unfold closeTBody
  simp only [HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
    Form.subst, tagT_subst, Code.pairT_subst,
    lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
    foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)),
    CloseT, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
    show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]

/-! ### `CloseT` Constructors -/

theorem closeT_tv_bound {Γ : List Form} {env v : Term} (henv : TermBelow 800 env) (hv : TermBelow 800 v)
    (hl : Prov Γ (LookupEnv env v resBound)) : Prov Γ (CloseT env (tvO v) (varF v)) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_tvO hv) (termBelow_varF hv)) ?_
  rw [closeT_eval_subst]; refine orIL ?_
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (lookupEnv_boundIn _ _ _))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    lookupEnv_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv0 env (termBelow_not_mem hv (by omega))]
  refine exI_b hv1 v _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (lookupEnv_boundIn _ _ _)) hv ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega))]
  exact andI (eqRefl _) hl

theorem closeT_tv_val {Γ : List Form} {env v n : Term} (henv : TermBelow 800 env) (hv : TermBelow 800 v) (hn : TermBelow 800 n)
    (hl : Prov Γ (LookupEnv env v (resVal n))) : Prov Γ (CloseT env (tvO v) (constF n)) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_tvO hv) (termBelow_constF hn)) ?_
  rw [closeT_eval_subst]; refine orIR (orIL ?_)
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (lookupEnv_boundIn _ _ _)))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    lookupEnv_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv0 env (termBelow_not_mem hv (by omega)), term_subst_of_not_free n hv0 env (termBelow_not_mem hn (by omega))]
  refine exI_b hv1 v _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (lookupEnv_boundIn _ _ _))) hv ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    lookupEnv_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv1 v (termBelow_not_mem hv (by omega)), term_subst_of_not_free n hv1 v (termBelow_not_mem hn (by omega))]
  refine exI_b hv2 n _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (lookupEnv_boundIn _ _ _)) hn ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv2 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free v hv2 n (termBelow_not_mem hv (by omega)), term_subst_of_not_free n hv2 n (termBelow_not_mem hn (by omega))]
  exact andI (eqRefl _) hl

theorem closeT_tz {Γ : List Form} {env : Term} (henv : TermBelow 800 env) : Prov Γ (CloseT env tzO (constF .zero)) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_tzO 800) (termBelow_constF (termBelow_zero 800))) ?_
  rw [closeT_eval_subst]; refine orIR (orIR (orIL (exI_b hv0 env _ (allBoundIn_eq _ _ _ _) henv ?_)))
  simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega))]
  exact eqRefl _

theorem closeT_ts {Γ : List Form} {env a a' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ha' : TermBelow 800 a') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldSucc a' out)) (hc : Prov Γ (CloseT env a a')) : Prov Γ (CloseT env (tsO a) out) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_tsO ha) ho) ?_
  rw [closeT_eval_subst]; refine orIR (orIR (orIR (orIL ?_)))
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (closeT_boundIn _ _ _)))))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv0) (by omega), closeT_subst (z := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv0 env (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (closeT_boundIn _ _ _))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldSucc_subst (z := hv1) (by omega), closeT_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv1 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (closeT_boundIn _ _ _)))) ha' ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldSucc_subst (z := hv2) (by omega), closeT_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free env hv2 a' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv2 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv2 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldSucc_boundIn _ _) (closeT_boundIn _ _ _))) ho ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldSucc_subst (z := hv3) (by omega), closeT_subst (z := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, term_subst_of_not_free env hv3 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free a hv3 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free a' hv3 out (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) (andI hf hc)

private theorem closeT_bin_aux {Γ : List Form} (k : Nat) (isMul : Bool) {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldBinT k isMul a' b' out)) (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.eq (pair3T env (tagT k (pairT a b)) out) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
      (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5)) (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (CloseT (.var hv0) (.var hv2) (.var hv4))))))))))) := by
  refine exI_b hv0 env _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))))))))) henv ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega), form_subst_ex_ne (show hv3 ≠ hv0 by omega),
    form_subst_ex_ne (show hv4 ≠ hv0 by omega), form_subst_ex_ne (show hv5 ≠ hv0 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldBinT_subst (z := hv0) (by omega) (by omega), closeT_subst (z := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
    term_subst_of_not_free env hv0 env (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv0 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 env (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv0 env (termBelow_not_mem ho (by omega))]
  refine exI_b hv1 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _)))))))) ha ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_ex_ne (show hv4 ≠ hv1 by omega), form_subst_ex_ne (show hv5 ≠ hv1 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv1) (by omega) (by omega), closeT_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
    term_subst_of_not_free env hv1 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 a (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv1 a (termBelow_not_mem ho (by omega))]
  refine exI_b hv2 b _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))))))) hb ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_ex_ne (show hv4 ≠ hv2 by omega), form_subst_ex_ne (show hv5 ≠ hv2 by omega),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv2) (by omega) (by omega), closeT_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega,
    term_subst_of_not_free env hv2 b (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv2 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 b (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv2 b (termBelow_not_mem ho (by omega))]
  refine exI_b hv3 a' _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _)))))) ha' ?_
  simp only [form_subst_ex_ne (show hv4 ≠ hv3 by omega), form_subst_ex_ne (show hv5 ≠ hv3 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldBinT_subst (z := hv3) (by omega) (by omega), closeT_subst (z := hv3) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega,
    term_subst_of_not_free env hv3 a' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv3 a' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv3 a' (termBelow_not_mem hb (by omega)), term_subst_of_not_free out hv3 a' (termBelow_not_mem ho (by omega))]
  refine exI_b hv4 b' _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))))) hb' ?_
  simp only [form_subst_ex_ne (show hv5 ≠ hv4 by omega), form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    foldBinT_subst (z := hv4) (by omega) (by omega), closeT_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv5 ≠ hv4 by omega,
    term_subst_of_not_free env hv4 b' (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv4 b' (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv4 b' (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv4 b' (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free out hv4 b' (termBelow_not_mem ho (by omega))]
  refine exI_b hv5 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (foldBinT_boundIn k isMul _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (closeT_boundIn _ _ _)))) ho ?_
  simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, foldBinT_subst (z := hv5) (by omega) (by omega), closeT_subst (z := hv5) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free env hv5 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a hv5 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv5 out (termBelow_not_mem hb (by omega)), term_subst_of_not_free a' hv5 out (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free b' hv5 out (termBelow_not_mem hb' (by omega)), term_subst_of_not_free out hv5 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) (andI hf (andI h1 h2))

theorem closeT_ta {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldAdd a' b' out)) (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) : Prov Γ (CloseT env (taO a b) out) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_taO ha hb) ho) ?_
  rw [closeT_eval_subst]; exact orIR (orIR (orIR (orIR (orIL (closeT_bin_aux 3 false henv ha hb ha' hb' ho hf h1 h2)))))

theorem closeT_tm {Γ : List Form} {env a b a' b' out : Term}
    (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b') (ho : TermBelow 800 out)
    (hf : Prov Γ (FoldMul a' b' out)) (h1 : Prov Γ (CloseT env a a')) (h2 : Prov Γ (CloseT env b b')) : Prov Γ (CloseT env (tmO a b) out) := by
  refine horn_intro closeTBody_valid (termBelow_pair3T henv (termBelow_tmO ha hb) ho) ?_
  rw [closeT_eval_subst]; exact orIR (orIR (orIR (orIR (orIR (closeT_bin_aux 4 true henv ha hb ha' hb' ho hf h1 h2)))))

/-! ### `CloseT` Per-Constructor Inversions -/

private theorem closeT_d1 {Γ : List Form} {k1 k2 : Nat} (hk : k1 ≠ k2) {e a o b1 b2 b3 : Term} {Q : Form}
    (hΓ : CtxFreeBelow 800 Γ) (hQ : AllFreeBelow 800 Q) :
    Prov (.ex hv0 (.eq (pair3T e (tagT k1 a) o) (pair3T b1 (tagT k2 b2) b3)) :: Γ) Q :=
  exE1_high_head hv0 (by omega) hΓ hQ (tag_contra hk (pair_injR (pair_injL assumeHead)))

private theorem closeT_d2 {Γ : List Form} {k1 k2 : Nat} (hk : k1 ≠ k2) {e a o b1 b2 b3 : Term} {P Q : Form}
    (hΓ : CtxFreeBelow 800 Γ) (hQ : AllFreeBelow 800 Q) :
    Prov (.ex hv0 (.ex hv1 (.and (.eq (pair3T e (tagT k1 a) o) (pair3T b1 (tagT k2 b2) b3)) P)) :: Γ) Q :=
  exE2_high_head hv0 hv1 (by omega) (by omega) hΓ hQ (tag_contra hk (pair_injR (pair_injL (andEL assumeHead))))

private theorem closeT_d3 {Γ : List Form} {k1 k2 : Nat} (hk : k1 ≠ k2) {e a o b1 b2 b3 : Term} {P Q : Form}
    (hΓ : CtxFreeBelow 800 Γ) (hQ : AllFreeBelow 800 Q) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pair3T e (tagT k1 a) o) (pair3T b1 (tagT k2 b2) b3)) P))) :: Γ) Q :=
  exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) hΓ hQ (tag_contra hk (pair_injR (pair_injL (andEL assumeHead))))

private theorem closeT_d4 {Γ : List Form} {k1 k2 : Nat} (hk : k1 ≠ k2) {e a o b1 b2 b3 : Term} {P Q : Form}
    (hΓ : CtxFreeBelow 800 Γ) (hQ : AllFreeBelow 800 Q) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pair3T e (tagT k1 a) o) (pair3T b1 (tagT k2 b2) b3)) P)))) :: Γ) Q :=
  exE4_high_head hv0 hv1 hv2 hv3 (by omega) (by omega) (by omega) (by omega) hΓ hQ (tag_contra hk (pair_injR (pair_injL (andEL assumeHead))))

private theorem closeT_d6 {Γ : List Form} {k1 k2 : Nat} (hk : k1 ≠ k2) {e a o b1 b2 b3 : Term} {P Q : Form}
    (hΓ : CtxFreeBelow 800 Γ) (hQ : AllFreeBelow 800 Q) :
    Prov (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (pair3T e (tagT k1 a) o) (pair3T b1 (tagT k2 b2) b3)) P)))))) :: Γ) Q :=
  exE6_high_head hv0 hv1 hv2 hv3 hv4 hv5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hΓ hQ
    (tag_contra hk (pair_injR (pair_injL (andEL assumeHead))))

theorem closeT_tv_inv {Γ : List Form} {env v out : Term} (henv : TermBelow 800 env) (hv : TermBelow 800 v) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env (tvO v) out)) :
    Prov Γ (.or (.and (LookupEnv env v resBound) (.eq out (varF v)))
                (.ex fb2 (.and (LookupEnv env v (resVal (.var fb2))) (.eq out (constF (.var fb2)))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (tvO (.var 1)) (.var 2))
      (.or (.and (LookupEnv (.var 0) (.var 1) resBound) (.eq (.var 2) (varF (.var 1))))
           (.ex fb2 (.and (LookupEnv (.var 0) (.var 1) (resVal (.var fb2))) (.eq (.var 2) (constF (.var fb2)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hG3 : AllFreeBelow 3 (.or (.and (LookupEnv (.var 0) (.var 1) resBound) (.eq (.var 2) (varF (.var 1))))
        (.ex fb2 (.and (LookupEnv (.var 0) (.var 1) (resVal (.var fb2))) (.eq (.var 2) (constF (.var fb2)))))) :=
      allFreeBelow_or
        (allFreeBelow_and (allFreeBelow_horn lookupEnvBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_resBound 3)))
          (allFreeBelow_eq (termBelow_var (x := 2) (by omega)) (termBelow_varF (termBelow_var (x := 1) (by omega)))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl
          · have h := (pair3T_vars (.var 0) (.var 1) (resVal (.var fb2)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
            simp only [tagT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | rfl | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact Or.inl rfl)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG3
    have hEv : AllFreeBelow 3 ((closeTBody.eval (hornDerivable closeTBody)).subst hornV (pair3T (.var 0) (tvO (.var 1)) (.var 2))) :=
      allFreeBelow_horn_eval closeTBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_tvO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega)))
    refine horn_elim_head closeTBody_valid (termBelow_pair3T (tbV8 0) (termBelow_tvO (tbV8 1)) (tbV8 2)) ?_
    rw [closeT_eval_subst] at hEv ⊢
    refine orE6_head ?_ ?_ (closeT_d1 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d4 (by omega) (ctxFreeBelow_nil 800) hG8)
      (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)))
        (ctxFreeBelow_nil 3) hG3 (allFreeBelow_or_left hEv) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
        show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega]
      exact orIL (andI (lookupEnv_congr (tbV8 10) (tbV8 11) (termBelow_resBound 800) (tbV8 0) (tbV8 1) (termBelow_resBound 800)
          (eqSymm (pair_injL (pair_injL (andEL assumeHead)))) (eqSymm (tag_inj (pair_injR (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead))
        (eqTrans (pair_injR (andEL assumeHead)) (tag_congr 1 (eqSymm (tag_inj (pair_injR (pair_injL (andEL assumeHead))))))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _)))
        (ctxFreeBelow_nil 3) hG3 (allFreeBelow_or_left (allFreeBelow_or_right hEv)) fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
        show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega,
        show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
      refine orIR (exI_b fb2 (.var 12) _ (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (tbV8 12) ?_)
      simp only [form_subst_and, Form.subst, tagT_subst, lookupEnv_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega]
      exact andI (lookupEnv_congr (tbV8 10) (tbV8 11) (termBelow_resVal (tbV8 12)) (tbV8 0) (tbV8 1) (termBelow_resVal (tbV8 12))
          (eqSymm (pair_injL (pair_injL (andEL assumeHead)))) (eqSymm (tag_inj (pair_injR (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead))
        (pair_injR (andEL assumeHead))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (closeT_boundIn _ _ _)
    (allBoundIn_or (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) henv hv ho
  simp only [Form.subst, form_subst_or, form_subst_and,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    tagT_subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    lookupEnv_subst (z := 0) (Or.inl (by omega)), lookupEnv_subst (z := 1) (Or.inl (by omega)), lookupEnv_subst (z := 2) (Or.inl (by omega)),
    lookupEnv_subst (z := 906) (Or.inr (by omega)), lookupEnv_subst (z := 907) (Or.inr (by omega)), lookupEnv_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 v (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free v 908 out (termBelow_not_mem hv (by omega))] at hi
  exact impE hi hc

theorem closeT_tz_inv {Γ : List Form} {env out : Term} (henv : TermBelow 800 env) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env tzO out)) : Prov Γ (.eq out (constF .zero)) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (CloseT (.var 0) tzO (.var 1)) (.eq (.var 1) (constF .zero))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    have hG8 : AllFreeBelow 800 (.eq (.var 1) (constF .zero)) := allFreeBelow_eq (tbV8 1) (termBelow_constF (termBelow_zero 800))
    refine horn_elim_head closeTBody_valid (termBelow_pair3T (tbV8 0) (termBelow_tzO 800) (tbV8 1)) ?_
    rw [closeT_eval_subst]
    exact orE6_head (closeT_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
      (exE1_high_head hv0 (by omega) (ctxFreeBelow_nil 800) hG8 (pair_injR assumeHead))
      (closeT_d4 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
  have hi := inst01 (Γ := Γ) hClosed (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) henv ho
  simp only [Form.subst, tagT_subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free env 907 out (termBelow_not_mem henv (by omega))] at hi
  exact impE hi hc

theorem closeT_ts_inv {Γ : List Form} {env a out : Term} (henv : TermBelow 800 env) (ha : TermBelow 800 a) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env (tsO a) out)) : Prov Γ (.ex fb2 (.and (CloseT env a (.var fb2)) (FoldSucc (.var fb2) out))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (tsO (.var 1)) (.var 2)) (.ex fb2 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (FoldSucc (.var fb2) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hG3 : AllFreeBelow 3 (.ex fb2 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (FoldSucc (.var fb2) (.var 2)))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair3T_vars (.var 0) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · rcases foldSucc_freeVars (.var fb2) (.var 2) z h2 with h | h <;> simp [Term.vars] at h
          exact Or.inl h; exact Or.inr (by omega)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG3
    have hEv : AllFreeBelow 3 ((closeTBody.eval (hornDerivable closeTBody)).subst hornV (pair3T (.var 0) (tsO (.var 1)) (.var 2))) :=
      allFreeBelow_horn_eval closeTBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_tsO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega)))
    refine horn_elim_head closeTBody_valid (termBelow_pair3T (tbV8 0) (termBelow_tsO (tbV8 1)) (tbV8 2)) ?_
    rw [closeT_eval_subst] at hEv ⊢
    refine orE6_head (closeT_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
      (closeT_d1 (by omega) (ctxFreeBelow_nil 800) hG8) ?_ (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
    refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))
      (ctxFreeBelow_nil 3) hG3 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv)))) fun _ => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
      closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega,
      show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega,
      show (0 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega]
    refine exI_b fb2 (.var 12) _ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _)) (tbV8 12) ?_
    simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega]
    exact andI (closeT_congr (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 0) (tbV8 1) (tbV8 12)
        (eqSymm (pair_injL (pair_injL (andEL assumeHead)))) (eqSymm (tag_inj (pair_injR (pair_injL (andEL assumeHead))))) (eqRefl _) (andER (andER assumeHead)))
      (foldSucc_congr (tbV8 12) (tbV8 13) (tbV8 12) (tbV8 2) (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andEL (andER assumeHead)))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _)))) henv ha ho
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    tagT_subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    foldSucc_subst (z := 0) (by omega), foldSucc_subst (z := 1) (by omega), foldSucc_subst (z := 2) (by omega),
    foldSucc_subst (z := 906) (by omega), foldSucc_subst (z := 907) (by omega), foldSucc_subst (z := 908) (by omega),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free a 908 out (termBelow_not_mem ha (by omega))] at hi
  exact impE hi hc

theorem closeT_bin_inv {Γ : List Form} (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
    {env a b out : Term} (henv : TermBelow 800 env) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env (tagT k (pairT a b)) out)) :
    Prov Γ (.ex fb2 (.ex fb3 (.and (CloseT env a (.var fb2)) (.and (CloseT env b (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) out))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseT (.var 0) (tagT k (pairT (.var 1) (.var 2))) (.var 3))
      (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 3))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
    have hG4 : AllFreeBelow 4 (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 3)))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
        rcases hz.1 with h1 | h2 | h3
        · have h := (pair3T_vars (.var 0) (.var 1) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair3T_vars (.var 0) (.var 2) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
        · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 3) z h3 with h | h | h
          · simp [Term.vars] at h; exact Or.inl h
          · simp [Term.vars] at h; exact absurd h hz.2
          · simp [Term.vars] at h; exact Or.inr (by omega)
    have hG8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hG4
    have hEv : AllFreeBelow 4 ((closeTBody.eval (hornDerivable closeTBody)).subst hornV (pair3T (.var 0) (tagT k (pairT (.var 1) (.var 2))) (.var 3))) :=
      allFreeBelow_horn_eval closeTBody_valid (termBelow_pair3T (termBelow_var (x := 0) (by omega))
        (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))) (termBelow_var (x := 3) (by omega)))
    refine horn_elim_head closeTBody_valid (termBelow_pair3T (tbV8 0) (termBelow_tagT k (termBelow_pairT (tbV8 1) (tbV8 2))) (tbV8 3)) ?_
    rw [closeT_eval_subst] at hEv ⊢
    have hLive : AllFreeBelow 4 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.eq (pair3T (.var 0) (tagT k (pairT (.var 1) (.var 2))) (.var 3)) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5)) (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (CloseT (.var hv0) (.var hv2) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
          (.and (.eq (pair3T (.var 0) (tagT k (pairT (.var 1) (.var 2))) (.var 3)) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5)) (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (CloseT (.var hv0) (.var hv2) (.var hv4))))))))))]
        (.ex fb2 (.ex fb3 (.and (CloseT (.var 0) (.var 1) (.var fb2)) (.and (CloseT (.var 0) (.var 2) (.var fb3)) (FoldBinT k isMul (.var fb2) (.var fb3) (.var 3)))))) := fun hEvL => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))
        (ctxFreeBelow_nil 4) hG4 hEvL fun _ => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega,
        show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega,
        show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv2 by omega,
        show (0 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv3 by omega, show (3 : Nat) ≠ hv3 by omega,
        show (0 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv4 by omega, show (2 : Nat) ≠ hv4 by omega, show (3 : Nat) ≠ hv4 by omega,
        show (0 : Nat) ≠ hv5 by omega, show (1 : Nat) ≠ hv5 by omega, show (2 : Nat) ≠ hv5 by omega, show (3 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega]
      refine exI_b fb2 (.var 13) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _)))) (tbV8 13) ?_
      simp only [form_subst_ex_ne (show fb3 ≠ fb2 by omega), form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldBinT_subst (z := fb2) (by omega) (by omega),
        Term.subst, ↓reduceIte, show fb3 ≠ fb2 by omega, show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega]
      refine exI_b fb3 (.var 14) _ (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _))) (tbV8 14) ?_
      simp only [form_subst_and, closeT_subst (z := fb3) (Or.inl (by omega)), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb3 by omega, show (1 : Nat) ≠ fb3 by omega, show (2 : Nat) ≠ fb3 by omega, show (3 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega]
      exact andI
        (closeT_congr (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 0) (tbV8 1) (tbV8 13)
          (eqSymm (pair_injL (pair_injL (andEL assumeHead)))) (eqSymm (pair_injL (tag_inj (pair_injR (pair_injL (andEL assumeHead)))))) (eqRefl _) (andEL (andER (andER assumeHead))))
        (andI (closeT_congr (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 0) (tbV8 2) (tbV8 14)
            (eqSymm (pair_injL (pair_injL (andEL assumeHead)))) (eqSymm (pair_injR (tag_inj (pair_injR (pair_injL (andEL assumeHead)))))) (eqRefl _) (andER (andER (andER assumeHead))))
          (foldBinT_congr k isMul (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 13) (tbV8 14) (tbV8 3) (eqRefl _) (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andEL (andER assumeHead))))
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact orE6_head (closeT_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (closeT_d1 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d4 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
        (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
    · exact orE6_head (closeT_d2 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d3 (by omega) (ctxFreeBelow_nil 800) hG8)
        (closeT_d1 (by omega) (ctxFreeBelow_nil 800) hG8) (closeT_d4 (by omega) (ctxFreeBelow_nil 800) hG8)
        (closeT_d6 (by omega) (ctxFreeBelow_nil 800) hG8)
        (hLive (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv))))))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (closeT_boundIn _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _))))))
    henv ha hb ho
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega),
    form_subst_ex_ne (show fb3 ≠ 0 by omega), form_subst_ex_ne (show fb3 ≠ 1 by omega), form_subst_ex_ne (show fb3 ≠ 2 by omega), form_subst_ex_ne (show fb3 ≠ 3 by omega),
    form_subst_ex_ne (show fb3 ≠ 906 by omega), form_subst_ex_ne (show fb3 ≠ 907 by omega), form_subst_ex_ne (show fb3 ≠ 908 by omega), form_subst_ex_ne (show fb3 ≠ 909 by omega),
    tagT_subst, Code.pairT_subst,
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    foldBinT_subst (z := 0) (by omega) (by omega), foldBinT_subst (z := 1) (by omega) (by omega), foldBinT_subst (z := 2) (by omega) (by omega), foldBinT_subst (z := 3) (by omega) (by omega),
    foldBinT_subst (z := 906) (by omega) (by omega), foldBinT_subst (z := 907) (by omega) (by omega), foldBinT_subst (z := 908) (by omega) (by omega), foldBinT_subst (z := 909) (by omega) (by omega),
    Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega,
    show fb3 ≠ 0 by omega, show fb3 ≠ 1 by omega, show fb3 ≠ 2 by omega, show fb3 ≠ 3 by omega, show fb3 ≠ 906 by omega, show fb3 ≠ 907 by omega, show fb3 ≠ 908 by omega, show fb3 ≠ 909 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 b (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)), term_subst_of_not_free a 908 b (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 out (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 909 out (termBelow_not_mem hb (by omega))] at hi
  exact impE hi hc

/-! ### `CloseT` Core Properties (`isTermO`, `unique`, `total`, `termOk`, `closed_isConst`) -/

theorem closeT_isTermO_closed : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (.var 1) (.var 2)) (IsTermO (.var 1)))))) := by
  let Q : Form := IsTermO (.var 1)
  have hBQ : AllBoundIn 703 906 Q := allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)
  have hQ795 : 795 ∉ boundVars Q := fun hm => by have := isTermO_boundIn (.var 1) 795 hm; omega
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_horn isTermOBody_valid (termBelow_var (x := 1) (by omega))
  have hQ3AtEq : ∀ e t o, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o → Q3At Q e t o = IsTermO t := fun e t o he ht ho => by
    simp only [Q3At, Q, isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)),
      isTermO_subst (x := 700) (Or.inl (by omega)), isTermO_subst (x := 701) (Or.inl (by omega)), isTermO_subst (x := 702) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free t 702 o (termBelow_not_mem ht (by omega))]
  refine horn_ind3_closed closeTBody_valid Q hBQ hQ795 hQ3 ?_
  have hEv2 := allFreeBelow_horn_ind_eval closeTBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
  have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
    simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
      Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb; have := p3_freeBelow1 hQ3 z ha.1; omega; simp [Term.vars] at hb; omega)]
  have hEvEq : ((closeTBody.eval (fun u => .and (hornDerivable closeTBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
      .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
      (.or (.ex hv0 (.eq (.var 1) (pair3T (.var hv0) tzO (constF .zero))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3)))
            (.and (FoldSucc (.var hv2) (.var hv3)) (.and (CloseT (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv2))))))))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5))
              (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))))
           (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
            (.and (FoldMul (.var hv3) (.var hv4) (.var hv5))
              (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))) := by
    conv => lhs; arg 1; arg 2; unfold closeTBody
    simp only [HornBody.eval, form_subst_or, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
      form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
      Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
      foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)), CloseT,
      hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
      show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
  have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
  have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
  have hBinStep : ∀ (k : Nat) (isMul : Bool)
      (hMk : ∀ {Δ} {a b}, TermBelow 800 a → TermBelow 800 b → Prov Δ (IsTermO a) → Prov Δ (IsTermO b) → Prov Δ (IsTermO (tagT k (pairT a b)))),
      AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
          (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))) →
      Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
        (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
          (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))] ((P3 Q).subst 0 (.var 1)) := fun k isMul hMk hEvk => by
    refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
        (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _)))))
      (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
      foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
      closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
      closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
      hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
      show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
      show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
      show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
      show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
    have hIH1 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER (andER assumeHead))))
    have hIH2 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER (andER assumeHead))))
    rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1; rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
    exact hMk (tbV8 11) (tbV8 12) hIH1 hIH2
  rw [hEvEq] at hEv2 ⊢
  refine orE6_head ?_ ?_ ?_ ?_ (hBinStep 3 false isTermO_ta (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    (hBinStep 4 true isTermO_tm (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
  · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11))]; exact isTermO_tv (tbV8 11)
  · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12)) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12))]; exact isTermO_tv (tbV8 11)
  · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
    simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700)) assumeHead ?_
    rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700))]; exact isTermO_tz
  · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))))
      (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
    simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
      closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
      hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
      show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
    have hIH := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
    rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
    refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13) (andEL assumeHead) ?_
    rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13)]; exact isTermO_ts (tbV8 11) hIH

theorem closeT_isTermO {Γ : List Form} {env t out : Term} (henv : TermBelow 800 env) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env t out)) : Prov Γ (IsTermO t) := by
  have hi := inst012 (Γ := Γ) closeT_isTermO_closed (allBoundIn_imp (closeT_boundIn _ _ _) (isTermO_boundIn _)) henv ht ho
  simp only [Form.subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)),
    isTermO_subst (x := 906) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free env 907 t (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free t 908 out (termBelow_not_mem ht (by omega))] at hi
  exact impE hi hc

theorem closeT_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseT (.var 0) (.var 1) (.var 2)) (.imp (CloseT (.var 0) (.var 1) (.var 3)) (.eq (.var 2) (.var 3)))))))) := by
  let Q : Form := .all 705 (.imp (CloseT (.var 0) (.var 1) (.var 705)) (.eq (.var 2) (.var 705)))
  have hBQ : AllBoundIn 703 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | (h | h); omega; have := closeT_boundIn (.var 0) (.var 1) (.var 705) 795 h; omega; exact nomatch h
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with h1 | rfl | rfl
    · have h := (pair3T_vars (.var 0) (.var 1) (.var 705) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  have hQ3AtEq : ∀ e t o, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o →
      Q3At Q e t o = .all 705 (.imp (CloseT e t (.var 705)) (.eq o (.var 705))) := fun e t o he ht ho => by
    simp only [Q3At, Q, Form.subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
      closeT_subst (z := 700) (Or.inl (by omega)), closeT_subst (z := 701) (Or.inl (by omega)), closeT_subst (z := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 t (termBelow_not_mem he (by omega)), term_subst_of_not_free e 702 o (termBelow_not_mem he (by omega)), term_subst_of_not_free t 702 o (termBelow_not_mem ht (by omega))]
  have hUse : ∀ {Δ} {e t o1 o2 : Term}, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o1 → TermBelow 800 o2 →
      Prov Δ (.all 705 (.imp (CloseT e t (.var 705)) (.eq o1 (.var 705)))) → Prov Δ (CloseT e t o2) → Prov Δ (.eq o1 o2) := fun {Δ e t o1 o2} he ht ho1 ho2 hall hc => by
    have a1 := allE 705 o2 _ (safe_of_boundIn_below (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) ho2) hall
    simp only [Form.subst, closeT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free e 705 o2 (termBelow_not_mem he (by omega)), term_subst_of_not_free t 705 o2 (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free o1 705 o2 (termBelow_not_mem ho1 (by omega))] at a1
    exact impE a1 hc
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (.var 1) (.var 2)) Q)))) := by
    refine horn_ind3_closed closeTBody_valid Q hBQ hQ795 hQ3 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeTBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb; have := p3_freeBelow1 hQ3 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeTBody.eval (fun u => .and (hornDerivable closeTBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
        (.or (.ex hv0 (.eq (.var 1) (pair3T (.var hv0) tzO (constF .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3)))
              (.and (FoldSucc (.var hv2) (.var hv3)) (.and (CloseT (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv2))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldMul (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeTBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
        foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)), CloseT,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))] ((P3 Q).subst 0 (.var 1)) := fun k isMul hk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER (andER assumeHead))))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1; rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      refine exE2_low fb2 fb3 710 711 (closeT_bin_inv k isMul hk (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_mono (N := 710) (by omega) hCtx16))
        (allFreeBelow_eq (termBelow_var (x := 15) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (.var 10) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (.var 10) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 705) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega,
        show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact foldBinT_unique k isMul (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 705) (andEL (andER (weakHead (weakHead assumeHead))))
        (foldBinT_congr k isMul (tbV8 710) (tbV8 711) (tbV8 705) (tbV8 13) (tbV8 14) (tbV8 705)
          (eqSymm (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead)))
          (eqSymm (hUse (tbV7 10) (tbV7 12) (tbV7 14) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead))))
          (eqRefl _) (andER (andER assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_
      (hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (orE (closeT_tv_inv (tbV8 10) (tbV8 11) (tbV8 705) assumeHead) ?_ ?_))
      · exact eqSymm (andER assumeHead)
      · refine exE1_low_head fb2 710 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_tvO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 705) (by omega))))
            (ctxFreeBelow_mono (N := 710) (by omega) hCtx12))
          (allFreeBelow_eq (termBelow_varF (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 705) (by omega)))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl
            · have h := (pair3T_vars (.var 10) (.var 11) (resVal (.var fb2)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
              simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inl rfl) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, lookupEnv_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
        exact tag_contra (by omega) (lookupEnv_unique (tbV8 10) (tbV8 11) (termBelow_resBound 800) (termBelow_resVal (tbV8 710)) (andER (weakHead (weakHead assumeHead))) (andEL assumeHead))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (orE (closeT_tv_inv (tbV8 10) (tbV8 11) (tbV8 705) assumeHead) ?_ ?_))
      · exact tag_contra (by omega) (lookupEnv_unique (tbV8 10) (tbV8 11) (termBelow_resBound 800) (termBelow_resVal (tbV8 12)) (andEL assumeHead) (andER (weakHead (weakHead assumeHead))))
      · refine exE1_low_head fb2 710 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_tvO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 705) (by omega))))
            (ctxFreeBelow_mono (N := 710) (by omega) hCtx13))
          (allFreeBelow_eq (termBelow_constF (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 705) (by omega)))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl
            · have h := (pair3T_vars (.var 10) (.var 11) (resVal (.var fb2)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
              simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inl rfl) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, lookupEnv_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
        exact eqTrans (tag_congr 0 (tag_inj (lookupEnv_unique (tbV8 10) (tbV8 11) (termBelow_resVal (tbV8 12)) (termBelow_resVal (tbV8 710)) (andER (weakHead (weakHead assumeHead))) (andEL assumeHead)))) (eqSymm (andER assumeHead))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700)) assumeHead ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700))]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (eqSymm (closeT_tz_inv (tbV8 10) (tbV8 705) assumeHead)))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13)]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      refine exE1_low fb2 710 (closeT_ts_inv (tbV8 10) (tbV8 11) (tbV8 705) assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_tsO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 705) (by omega))))
          (ctxFreeBelow_mono (N := 710) (by omega) hCtx14))
        (allFreeBelow_eq (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 705) (by omega)))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair3T_vars (.var 10) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 705) z h2 with h | h <;> simp [Term.vars] at h
            exact Or.inl h; exact Or.inr (by omega)) fun _ => ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
      exact foldSucc_unique (tbV8 12) (tbV8 13) (tbV8 705) (andEL (andER (weakHead (weakHead assumeHead))))
        (foldSucc_congr (tbV8 710) (tbV8 705) (tbV8 12) (tbV8 705) (eqSymm (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead))) (eqRefl _) (andER assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [CloseT (.var 0) (.var 1) (.var 3), CloseT (.var 0) (.var 1) (.var 2)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV8 3) (impE h2 (weakHead assumeHead)) assumeHead

theorem closeT_unique {Γ : List Form} {env t o1 o2 : Term}
    (henv : TermBelow 800 env) (ht : TermBelow 800 t) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (CloseT env t o1)) (h2 : Prov Γ (CloseT env t o2)) : Prov Γ (.eq o1 o2) := by
  have hi := inst0123 (Γ := Γ) closeT_unique_closed
    (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) henv ht ho1 ho2
  simp only [Form.subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 t (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 o1 (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 o2 (termBelow_not_mem henv (by omega)), term_subst_of_not_free t 908 o1 (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 o2 (termBelow_not_mem ht (by omega)), term_subst_of_not_free o1 909 o2 (termBelow_not_mem ho1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem closeT_total_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsTermO (.var 0)) (.imp (EnvBound (.var 1) (.var 2)) (.ex fb2 (CloseT (.var 1) (.var 0) (.var fb2)))))))) := by
  let P : Form := .all 705 (.all 706 (.imp (EnvBound (.var 705) (.var 706)) (.ex fb2 (CloseT (.var 705) (.var 0) (.var fb2)))))
  have hBP : AllBoundIn 700 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    simp only [P, Form.ex, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h; omega; omega
    · have := envBound_boundIn (.var 705) (.var 706) 795 h; omega
    · omega
    · have := closeT_boundIn (.var 705) (.var 0) (.var fb2) 795 h; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1 with h1 | h2
    · have h := (pairT_vars (.var 705) (.var 706) z).mp (hornDerivable_freeVars envBoundBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2
    · have h := (pair3T_vars (.var 705) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2.1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl h2.2
  have hPSub : ∀ t, TermBelow 700 t → P.subst 0 t = .all 705 (.all 706 (.imp (EnvBound (.var 705) (.var 706)) (.ex fb2 (CloseT (.var 705) t (.var fb2))))) := fun t ht => by
    simp only [P, Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), envBound_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 0 by omega, show fb2 ≠ 0 by omega]
  have hInd : Derives (.all 0 (.imp (IsTermO (.var 0)) P)) := by
    refine horn_ind_closed isTermOBody_valid P hBP hP795 hP1 ?_
    have hEv2 := allFreeBelow_horn_ind_eval isTermOBody_valid P hP1 (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 (P.subst 0 (.var 795)) t).subst z s = PAt 795 (P.subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free (P.subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub P 0 (.var 795) hm with ha | hb; have := hP1 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((isTermOBody.eval (fun u => .and (hornDerivable isTermOBody u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (tvO (.var hv0))))
        (.or (.eq (.var 1) tzO)
        (.or (.ex hv0 (.and (.eq (.var 1) (tsO (.var hv0))) (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (taO (.var hv0) (.var hv1))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))
             (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tmO (.var hv0) (.var hv1))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))))) := by
      conv => lhs; arg 1; arg 2; unfold isTermOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and, form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, horn_subst isTermOBody_valid (x := hornV) (Or.inl (by omega)), IsTermO,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 (P.subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := hP1 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 (P.subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz))
    have hGoalSub : ∀ {Δ} {t : Term}, TermBelow 700 t → Prov Δ (.eq (.var 1) t) → Prov Δ (P.subst 0 t) → Prov Δ (P.subst 0 (.var 1)) := fun {Δ t} ht heq hp =>
      eqSubstCtx 0 t (.var 1) P (safe_of_boundIn_below hBP ht) (safe_of_boundIn_below hBP (tbV7 1)) (eqSymm heq) hp
    have hBinStep : ∀ (k : Nat) (isMul : Bool)
        (hMk : ∀ {Δ} {e a b a' b' out}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (CloseT e (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT k (pairT (.var hv0) (.var hv1)))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
          (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))) →
        Prov [.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT k (pairT (.var hv0) (.var hv1)))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
          (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))] (P.subst 0 (.var 1)) := fun k isMul hMk hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH1 := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andEL (andER assumeHead)))
      have hIH2 := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hPSub _ (tbV7 10)] at hIH1; rw [hPSub _ (tbV7 11)] at hIH2
      refine hGoalSub (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hG707 : AllFreeBelow 707 (.ex fb2 (CloseT (.var 705) (tagT k (pairT (.var 10) (.var 11))) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (tagT k (pairT (.var 10) (.var 11))) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | (rfl | rfl) | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (impE (allE_self 706 _ (allE_self 705 _ (weakHead hIH1))) assumeHead) (by omega) ⟨by omega, by omega⟩ (closeT_boundIn _ _ _) hCtx707 hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (impE (allE_self 706 _ (allE_self 705 _ (weakHead (weakHead hIH2)))) (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩ (closeT_boundIn _ _ _)
        hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx712 => ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega] at hCtx712 ⊢
      refine exE1_low fb2 712 (foldBinT_total k isMul (tbV8 710) (tbV8 711)) (by omega) ⟨by omega, by omega⟩ (foldBinT_boundIn k isMul _ _ _)
        hCtx712 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          rcases foldBinT_freeVars k isMul (.var 710) (.var 711) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h) fun _ => ?_
      simp only [foldBinT_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (.var 712) _ (closeT_boundIn _ _ _) (tbV8 712) ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
      exact hMk (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 710) (tbV8 711) (tbV8 712) assumeHead (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_ (hBinStep 3 false closeT_ta (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hBinStep 4 true closeT_tm (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine hGoalSub (termBelow_tvO (tbV7 10)) assumeHead ?_
      rw [hPSub _ (termBelow_tvO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx11)
      have hG707 : AllFreeBelow 707 (.ex fb2 (CloseT (.var 705) (tvO (.var 10)) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (tvO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb0 710 (lookupEnv_total (tbV8 705) (tbV8 706) (tbV8 10) assumeHead) (by omega) ⟨by omega, by omega⟩ (lookupEnv_boundIn _ _ _) hCtx707 hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 10) (.var fb0) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
      simp only [lookupEnv_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb0 by omega, show (10 : Nat) ≠ fb0 by omega] at hCtx711 ⊢
      refine orE (lookupEnv_res_cases (tbV8 705) (tbV8 10) (tbV8 710) assumeHead) ?_ ?_
      · refine exI_b fb2 (varF (.var 10)) _ (closeT_boundIn _ _ _) (termBelow_varF (tbV8 10)) ?_
        simp only [closeT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact closeT_tv_bound (tbV8 705) (tbV8 10) (lookupEnv_congr (tbV8 705) (tbV8 10) (tbV8 710) (tbV8 705) (tbV8 10) (termBelow_resBound 800) (eqRefl _) (eqRefl _) assumeHead (weakHead assumeHead))
      · refine exE1_low_head fb0 711 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) hCtx711 (allFreeBelow_mono (by omega) hG707)
          (allFreeBelow_ex fun z hz => by simp only [Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz; rcases hz with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) ?_
        simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb0 by omega]
        refine exI_b fb2 (constF (.var 711)) _ (closeT_boundIn _ _ _) (termBelow_constF (tbV8 711)) ?_
        simp only [closeT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact closeT_tv_val (tbV8 705) (tbV8 10) (tbV8 711)
          (lookupEnv_congr (tbV8 705) (tbV8 10) (tbV8 710) (tbV8 705) (tbV8 10) (termBelow_resVal (tbV8 711)) (eqRefl _) (eqRefl _) assumeHead (weakHead assumeHead))
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_tzO 700)) (ctxFreeBelow_nil 700)
      refine hGoalSub (termBelow_tzO 700) assumeHead ?_
      rw [hPSub _ (termBelow_tzO 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega)) (impI ?_))
      refine exI_b fb2 (constF .zero) _ (closeT_boundIn _ _ _) (termBelow_constF (termBelow_zero 800)) ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega]
      exact closeT_tz (tbV8 705)
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), hPAtSub (show hv0 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      have hIH := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx11) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 10)] at hIH
      refine hGoalSub (termBelow_tsO (tbV7 10)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tsO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_))
      have hCtx707 : CtxFreeBelow 707 _ := ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx11)
      have hG707 : AllFreeBelow 707 (.ex fb2 (CloseT (.var 705) (tsO (.var 10)) (.var fb2))) :=
        allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (tsO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (impE (allE_self 706 _ (allE_self 705 _ (weakHead hIH))) assumeHead) (by omega) ⟨by omega, by omega⟩ (closeT_boundIn _ _ _) hCtx707 hG707
        (allFreeBelow_ex fun z hz => by
          have h := (pair3T_vars (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z hz)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx711 => ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (foldSucc_total (tbV8 710)) (by omega) ⟨by omega, by omega⟩ (foldSucc_boundIn _ _) hCtx711 (allFreeBelow_mono (by omega) hG707)
        (allFreeBelow_ex fun z hz => by
          rcases foldSucc_freeVars (.var 710) (.var fb2) z hz with h | h <;> simp [Term.vars] at h
          exact Or.inr (by omega); exact Or.inl h) fun _ => ?_
      simp only [foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb2 by omega]
      refine exI_b fb2 (.var 711) _ (closeT_boundIn _ _ _) (tbV8 711) ?_
      simp only [closeT_subst (z := fb2) (Or.inl (by omega)), tagT_subst, Term.subst, ↓reduceIte, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
      exact closeT_ts (tbV8 705) (tbV8 10) (tbV8 710) (tbV8 711) assumeHead (weakHead assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
  have h0 := allE (Γ := [EnvBound (.var 1) (.var 2), IsTermO (.var 0)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 705 (.var 1) _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _)) (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))) (termBelow_var (x := 1) (by omega))) (impE h0 (weakHead assumeHead))
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 705 by omega), envBound_subst (z := 705) (Or.inl (by omega)), closeT_subst (z := 705) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (706 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega, show (0 : Nat) ≠ 705 by omega] at h1
  have h2 := allE 706 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (closeT_boundIn _ _ _))) (tbV8 2)) h1
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 706 by omega), envBound_subst (z := 706) (Or.inl (by omega)), closeT_subst (z := 706) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show fb2 ≠ 706 by omega, show (0 : Nat) ≠ 706 by omega, show (1 : Nat) ≠ 706 by omega] at h2
  exact impE h2 assumeHead

theorem closeT_total {Γ : List Form} {t env s : Term} (ht : TermBelow 800 t) (henv : TermBelow 800 env) (hs : TermBelow 800 s)
    (h1 : Prov Γ (IsTermO t)) (h2 : Prov Γ (EnvBound env s)) : Prov Γ (.ex fb2 (CloseT env t (.var fb2))) := by
  have hi := inst012 (Γ := Γ) closeT_total_closed
    (allBoundIn_imp (isTermO_boundIn _) (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (closeT_boundIn _ _ _)))) ht henv hs
  simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)),
    isTermO_subst (x := 906) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)),
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free t 907 env (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 908 s (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free env 908 s (termBelow_not_mem henv (by omega))] at hi
  exact impE (impE hi h1) h2

theorem closeT_termOk_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseT (.var 0) (.var 1) (.var 2)) (.imp (EnvOk (.var 3) (.var 0)) (TermOk (.var 3) (.var 2)))))))) := by
  let Q : Form := .all 705 (.imp (EnvOk (.var 705) (.var 0)) (TermOk (.var 705) (.var 2)))
  have hBQ : AllBoundIn 703 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (termOk_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := envOk_boundIn (.var 705) (.var 0) 795 h; omega
    · have := termOk_boundIn (.var 705) (.var 2) 795 h; omega
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases envOk_freeVars (.var 705) (.var 0) z h1 with h | h <;> simp [Term.vars] at h
      exact Or.inl h; exact Or.inr (by omega)
    · have h := (pairT_vars (.var 705) (.var 2) z).mp (hornDerivable_freeVars termOkBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
  have hQ3AtEq : ∀ e t o, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o →
      Q3At Q e t o = .all 705 (.imp (EnvOk (.var 705) e) (TermOk (.var 705) o)) := fun e t o he ht ho => by
    simp only [Q3At, Q, Form.subst,
      envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)), envOk_subst (z := 2) (by omega) (Or.inl (by omega)),
      envOk_subst (z := 700) (by omega) (Or.inl (by omega)), envOk_subst (z := 701) (by omega) (Or.inl (by omega)), envOk_subst (z := 702) (by omega) (Or.inl (by omega)),
      termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)),
      termOk_subst (z := 700) (Or.inl (by omega)), termOk_subst (z := 701) (Or.inl (by omega)), termOk_subst (z := 702) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega,
      show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 t (termBelow_not_mem he (by omega)), term_subst_of_not_free e 702 o (termBelow_not_mem he (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (.var 1) (.var 2)) Q)))) := by
    refine horn_ind3_closed closeTBody_valid Q hBQ hQ795 hQ3 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeTBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb; have := p3_freeBelow1 hQ3 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeTBody.eval (fun u => .and (hornDerivable closeTBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
        (.or (.ex hv0 (.eq (.var 1) (pair3T (.var hv0) tzO (constF .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3)))
              (.and (FoldSucc (.var hv2) (.var hv3)) (.and (CloseT (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv2))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldMul (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeTBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
        foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)), CloseT,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool)
        (hFoldOk : ∀ {Δ} {vs a b out}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b → TermBelow 800 out →
          Prov Δ (TermOk vs a) → Prov Δ (TermOk vs b) → Prov Δ (FoldBinT k isMul a b out) → Prov Δ (TermOk vs out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))] ((P3 Q).subst 0 (.var 1)) := fun k isMul hFoldOk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER (andER assumeHead))))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1; rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      exact hFoldOk (tbV8 705) (tbV8 13) (tbV8 14) (tbV8 15) (impE (allE_self 705 _ (weakHead hIH1)) assumeHead)
        (impE (allE_self 705 _ (weakHead hIH2)) assumeHead) (andEL (andER (weakHead assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_
      (hBinStep 3 false foldAdd_termOk (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hBinStep 4 true foldMul_termOk (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11))]
      exact allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (termOk_var (tbV8 705) (tbV8 11) (envOk_lookup_mem (tbV8 705) (tbV8 10) (tbV8 11) assumeHead (andER (weakHead assumeHead)))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12))]
      exact allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (termOk_const (tbV8 705) (tbV8 12)))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700)) assumeHead ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700))]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (termOk_const (tbV8 705) (termBelow_zero 800)))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13)]
      exact allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (foldSucc_termOk (tbV8 705) (tbV8 12) (tbV8 13) (impE (allE_self 705 _ (weakHead hIH)) assumeHead) (andEL (andER (weakHead assumeHead)))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [EnvOk (.var 3) (.var 0), CloseT (.var 0) (.var 1) (.var 2)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 705 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (envOk_boundIn _ _) (termOk_boundIn _ _)) (tbV8 3)) (impE h2 (weakHead assumeHead))
  simp only [Form.subst, envOk_subst (z := 705) (by omega) (Or.inl (by omega)), termOk_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega] at h3
  exact impE h3 assumeHead

theorem closeT_termOk {Γ : List Form} {env t out vs : Term}
    (henv : TermBelow 800 env) (ht : TermBelow 800 t) (ho : TermBelow 800 out) (hvs : TermBelow 800 vs)
    (hc : Prov Γ (CloseT env t out)) (hok : Prov Γ (EnvOk vs env)) : Prov Γ (TermOk vs out) := by
  have hi := inst0123 (Γ := Γ) closeT_termOk_closed
    (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (envOk_boundIn _ _) (termOk_boundIn _ _))) henv ht ho hvs
  simp only [Form.subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)), envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 3) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 906) (by omega) (Or.inr (by omega)), envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)), envOk_subst (z := 909) (by omega) (Or.inr (by omega)),
    termOk_subst (z := 0) (Or.inl (by omega)), termOk_subst (z := 1) (Or.inl (by omega)), termOk_subst (z := 2) (Or.inl (by omega)), termOk_subst (z := 3) (Or.inl (by omega)),
    termOk_subst (z := 906) (Or.inr (by omega)), termOk_subst (z := 907) (Or.inr (by omega)), termOk_subst (z := 908) (Or.inr (by omega)), termOk_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 t (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 vs (termBelow_not_mem henv (by omega)), term_subst_of_not_free t 908 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 vs (termBelow_not_mem ht (by omega)), term_subst_of_not_free out 909 vs (termBelow_not_mem ho (by omega))] at hi
  exact impE (impE hi hc) hok

theorem closeT_closed_isConst {Γ : List Form} {env t out : Term}
    (henv : TermBelow 800 env) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hc : Prov Γ (CloseT env t out)) (hok : Prov Γ (EnvOk nilL env)) : Prov Γ (IsConstF out) :=
  termOk_nil_isConst ho (closeT_termOk henv ht ho (termBelow_nilL 800) hc hok)

/-! ### `CloseT` Environment Congruence, `NotFreeTO`, `InstT`, `SubstTO`, and Evaluation Bound -/

theorem closeT_envEq_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseT (.var 0) (.var 1) (.var 2)) (.imp (EnvEq (.var 0) (.var 3)) (CloseT (.var 3) (.var 1) (.var 2)))))))) := by
  let Q : Form := .all 705 (.imp (EnvEq (.var 0) (.var 705)) (CloseT (.var 705) (.var 1) (.var 2)))
  have hBQ : AllBoundIn 703 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envEq_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := envEq_boundIn (.var 0) (.var 705) 795 h; omega
    · have := closeT_boundIn (.var 705) (.var 1) (.var 2) 795 h; omega
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases envEq_freeVars (.var 0) (.var 705) z h1 with h | h <;> simp [Term.vars] at h
      exact Or.inr (by omega); exact Or.inl h
    · have h := (pair3T_vars (.var 705) (.var 1) (.var 2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact Or.inr (by omega)
  have hQ3AtEq : ∀ e t o, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o →
      Q3At Q e t o = .all 705 (.imp (EnvEq e (.var 705)) (CloseT (.var 705) t o)) := fun e t o he ht ho => by
    simp only [Q3At, Q, Form.subst,
      envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)),
      envEq_subst (z := 700) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 701) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 702) (by omega) (by omega) (Or.inl (by omega)),
      closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
      closeT_subst (z := 700) (Or.inl (by omega)), closeT_subst (z := 701) (Or.inl (by omega)), closeT_subst (z := 702) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 t (termBelow_not_mem he (by omega)), term_subst_of_not_free e 702 o (termBelow_not_mem he (by omega)), term_subst_of_not_free t 702 o (termBelow_not_mem ht (by omega))]
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (.var 1) (.var 2)) Q)))) := by
    refine horn_ind3_closed closeTBody_valid Q hBQ hQ795 hQ3 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeTBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb; have := p3_freeBelow1 hQ3 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeTBody.eval (fun u => .and (hornDerivable closeTBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
        (.or (.ex hv0 (.eq (.var 1) (pair3T (.var hv0) tzO (constF .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3)))
              (.and (FoldSucc (.var hv2) (.var hv3)) (.and (CloseT (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv2))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldMul (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeTBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
        foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)), CloseT,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool)
        (hMk : ∀ {Δ} {e a b a' b' out}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (CloseT e (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))] ((P3 Q).subst 0 (.var 1)) := fun k isMul hMk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER (andER assumeHead))))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1; rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      exact allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI (hMk (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (tbV8 15)
        (andEL (andER (weakHead assumeHead))) (impE (allE_self 705 _ (weakHead hIH1)) assumeHead) (impE (allE_self 705 _ (weakHead hIH2)) assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_
      (hBinStep 3 false closeT_ta (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hBinStep 4 true closeT_tm (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11))]
      exact allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (closeT_tv_bound (tbV8 705) (tbV8 11)
        (impE (andEL (envEq_lookup_iff (tbV8 10) (tbV8 705) (tbV8 11) (termBelow_resBound 800) assumeHead)) (andER (weakHead assumeHead)))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12))]
      exact allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (closeT_tv_val (tbV8 705) (tbV8 11) (tbV8 12)
        (impE (andEL (envEq_lookup_iff (tbV8 10) (tbV8 705) (tbV8 11) (termBelow_resVal (tbV8 12)) assumeHead)) (andER (weakHead assumeHead)))))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700)) assumeHead ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700))]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (closeT_tz (tbV8 705)))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13)]
      exact allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (closeT_ts (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 13) (andEL (andER (weakHead assumeHead))) (impE (allE_self 705 _ (weakHead hIH)) assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [EnvEq (.var 0) (.var 3), CloseT (.var 0) (.var 1) (.var 2)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 705 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (envEq_boundIn _ _) (closeT_boundIn _ _ _)) (tbV8 3)) (impE h2 (weakHead assumeHead))
  simp only [Form.subst, envEq_subst (z := 705) (by omega) (by omega) (Or.inl (by omega)), closeT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega] at h3
  exact impE h3 assumeHead

theorem closeT_envEq {Γ : List Form} {e1 t out e2 : Term}
    (he1 : TermBelow 800 e1) (ht : TermBelow 800 t) (ho : TermBelow 800 out) (he2 : TermBelow 800 e2)
    (hc : Prov Γ (CloseT e1 t out)) (heq : Prov Γ (EnvEq e1 e2)) : Prov Γ (CloseT e2 t out) := by
  have hi := inst0123 (Γ := Γ) closeT_envEq_closed
    (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (envEq_boundIn _ _) (closeT_boundIn _ _ _))) he1 ht ho he2
  simp only [Form.subst, closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free e1 907 t (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e1 908 out (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 909 e2 (termBelow_not_mem he1 (by omega)), term_subst_of_not_free t 908 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 e2 (termBelow_not_mem ht (by omega)), term_subst_of_not_free out 909 e2 (termBelow_not_mem ho (by omega))] at hi
  exact impE (impE hi hc) heq

theorem closeT_notFreeTO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (NotFreeTO (.var 0) (.var 1)) (.imp (EnvAgreeExcept (.var 0) (.var 2) (.var 3))
        (.imp (CloseT (.var 2) (.var 1) (.var 4)) (CloseT (.var 3) (.var 1) (.var 4)))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707
    (.imp (EnvAgreeExcept (.var 0) (.var 705) (.var 706)) (.imp (CloseT (.var 705) (.var 1) (.var 707)) (CloseT (.var 706) (.var 1) (.var 707))))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h; omega; omega; omega
    · have := envAgreeExcept_boundIn (.var 0) (.var 705) (.var 706) 795 h; omega
    · have := closeT_boundIn (.var 705) (.var 1) (.var 707) 795 h; omega
    · have := closeT_boundIn (.var 706) (.var 1) (.var 707) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1 with h1 | h2 | h3
    · rcases envAgreeExcept_freeVars (.var 0) (.var 705) (.var 706) z h1 with h | h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h
      · exact absurd h hz.2
    · have h := (pair3T_vars (.var 705) (.var 1) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair3T_vars (.var 706) (.var 1) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.2
  have hQ2AtEq : ∀ x t, TermBelow 700 x → TermBelow 700 t →
      Q2At Q x t = .all 705 (.all 706 (.all 707 (.imp (EnvAgreeExcept x (.var 705) (.var 706)) (.imp (CloseT (.var 705) t (.var 707)) (CloseT (.var 706) t (.var 707)))))) := fun x t hx ht => by
    simp only [Q2At, Q, Form.subst,
      envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
      envAgreeExcept_subst (z := 700) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 701) (by omega) (by omega) (Or.inl (by omega)),
      closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 700) (Or.inl (by omega)), closeT_subst (z := 701) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free x 701 t (termBelow_not_mem hx (by omega))]
  have hUse : ∀ {Δ} {x t e1 e2 o : Term}, TermBelow 700 x → TermBelow 700 t → TermBelow 706 e1 → TermBelow 707 e2 → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.imp (EnvAgreeExcept x (.var 705) (.var 706)) (.imp (CloseT (.var 705) t (.var 707)) (CloseT (.var 706) t (.var 707))))))) →
      Prov Δ (EnvAgreeExcept x e1 e2) → Prov Δ (CloseT e1 t o) → Prov Δ (CloseT e2 t o) := fun {Δ x t e1 e2 o} hx ht he1 he2 ho hall hag hc => by
    have a1 := allE 705 e1 _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))) he1) hall
    simp only [Form.subst, envAgreeExcept_subst (z := 705) (by omega) (by omega) (Or.inl (by omega)), closeT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega,
      term_subst_of_not_free x 705 e1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free t 705 e1 (termBelow_not_mem ht (by omega))] at a1
    have a2 := allE 706 e2 _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))) he2) a1
    simp only [Form.subst, envAgreeExcept_subst (z := 706) (by omega) (by omega) (Or.inl (by omega)), closeT_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, term_subst_of_not_free x 706 e2 (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free t 706 e2 (termBelow_not_mem ht (by omega)), term_subst_of_not_free e1 706 e2 (termBelow_not_mem he1 (by omega))] at a2
    have a3 := allE 707 o _ (safe_of_boundIn_below (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))) ho) a2
    simp only [Form.subst, envAgreeExcept_subst (z := 707) (by omega) (by omega) (Or.inl (by omega)), closeT_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 707 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free t 707 o (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free e1 707 o (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e2 707 o (termBelow_not_mem he2 (by omega))] at a3
    exact impE (impE a3 hag) hc
  have hInd : Derives (.all 0 (.all 1 (.imp (NotFreeTO (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed notFreeTOBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval notFreeTOBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb; have := p2_freeBelow1 hQ2 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((notFreeTOBody.eval (fun u => .and (hornDerivable notFreeTOBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (tvO (.var hv1)))) (.neg (.eq (.var hv1) (.var hv0))))))
        (.or (.ex hv0 (.eq (.var 1) (pairT (.var hv0) tzO)))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (tsO (.var hv1))))
              (.and (NotFreeTO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1)))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (taO (.var hv1) (.var hv2))))
              (.and (.and (NotFreeTO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (NotFreeTO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tmO (.var hv1) (.var hv2))))
              (.and (.and (NotFreeTO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (NotFreeTO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold notFreeTOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, horn_subst notFreeTOBody_valid (x := hornV) (Or.inl (by omega)), NotFreeTO,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
        (hMk : ∀ {Δ} {e a b a' b' out}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (CloseT e (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (NotFreeTO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (NotFreeTO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT k (pairT (.var hv1) (.var hv2)))))
          (.and (.and (NotFreeTO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                (.and (NotFreeTO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))] ((P2 Q).subst 0 (.var 1)) := fun k isMul hk hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeTO_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeTO_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        notFreeTO_subst (z := hv0) (Or.inl (by omega)), notFreeTO_subst (z := hv1) (Or.inl (by omega)), notFreeTO_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_))))
      refine exE2_low fb2 fb3 710 711 (closeT_bin_inv k isMul hk (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 707) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _)))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)))
            (ctxFreeBelow_mono (N := 710) (by omega) hCtx13)))
        (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 707) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (.var 705) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      exact hMk (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (tbV8 707) (andER (andER assumeHead))
        (hUse (tbV7 10) (tbV7 11) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH1))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
        (hUse (tbV7 10) (tbV7 12) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) (weakHead (weakHead assumeHead)) (andEL (andER assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_
      (hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) closeT_ta (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) closeT_tm (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tvO (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (impI (impI (orE (closeT_tv_inv (tbV8 705) (tbV8 11) (tbV8 707) assumeHead) ?_ ?_)))))
      · exact closeT_congr (tbV8 706) (termBelow_tvO (tbV8 11)) (termBelow_varF (tbV8 11)) (tbV8 706) (termBelow_tvO (tbV8 11)) (tbV8 707) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
          (closeT_tv_bound (tbV8 706) (tbV8 11) (impE (andEL (envAgreeExcept_lookup_iff (tbV8 10) (tbV8 705) (tbV8 706) (tbV8 11) (termBelow_resBound 800)
            (weakHead (weakHead assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead)))))) (andEL assumeHead)))
      · refine exE1_low_head fb2 710 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_tvO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)))
              (ctxFreeBelow_mono (N := 710) (by omega) hCtx12)))
          (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_tvO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl
            · have h := (pair3T_vars (.var 705) (.var 11) (resVal (.var fb2)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
              simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inl rfl) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, lookupEnv_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
        exact closeT_congr (tbV8 706) (termBelow_tvO (tbV8 11)) (termBelow_constF (tbV8 710)) (tbV8 706) (termBelow_tvO (tbV8 11)) (tbV8 707) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
          (closeT_tv_val (tbV8 706) (tbV8 11) (tbV8 710) (impE (andEL (envAgreeExcept_lookup_iff (tbV8 10) (tbV8 705) (tbV8 706) (tbV8 11) (termBelow_resVal (tbV8 710))
            (weakHead (weakHead assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead)))))) (andEL assumeHead)))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) assumeHead ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tzO 700)]
      exact allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (impI
        (closeT_congr (tbV8 706) (termBelow_tzO 800) (termBelow_constF (termBelow_zero 800)) (tbV8 706) (termBelow_tzO 800) (tbV8 707) (eqRefl _) (eqRefl _)
          (eqSymm (closeT_tz_inv (tbV8 705) (tbV8 707) assumeHead)) (closeT_tz (tbV8 706)))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeTO_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hv0) (Or.inl (by omega)), notFreeTO_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tsO (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tsO (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_))))
      refine exE1_low fb2 710 (closeT_ts_inv (tbV8 705) (tbV8 11) (tbV8 707) assumeHead) (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_tsO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)))
            (ctxFreeBelow_mono (N := 710) (by omega) hCtx12)))
        (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_tsO (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair3T_vars (.var 705) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 707) z h2 with h | h <;> simp [Term.vars] at h
            exact Or.inl h; exact Or.inr (by omega)) fun _ => ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
      exact closeT_ts (tbV8 706) (tbV8 11) (tbV8 710) (tbV8 707) (andER assumeHead)
        (hUse (tbV7 10) (tbV7 11) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH))) (weakHead (weakHead assumeHead)) (andEL assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI (impI ?_)))))))
  have h0 := allE (Γ := [CloseT (.var 2) (.var 1) (.var 4), EnvAgreeExcept (.var 0) (.var 2) (.var 3), NotFreeTO (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (tbV8 4)
    (impE h1 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem closeT_notFreeTO {Γ : List Form} {x t e1 e2 out : Term}
    (hx : TermBelow 800 x) (ht : TermBelow 800 t) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (ho : TermBelow 800 out)
    (hnf : Prov Γ (NotFreeTO x t)) (hag : Prov Γ (EnvAgreeExcept x e1 e2)) (hc : Prov Γ (CloseT e1 t out)) : Prov Γ (CloseT e2 t out) := by
  have hi := inst01234 (Γ := Γ) closeT_notFreeTO_closed
    (allBoundIn_imp (notFreeTO_boundIn _ _) (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))))
    hx ht he1 he2 ho
  simp only [Form.subst,
    notFreeTO_subst (z := 0) (Or.inl (by omega)), notFreeTO_subst (z := 1) (Or.inl (by omega)), notFreeTO_subst (z := 2) (Or.inl (by omega)), notFreeTO_subst (z := 3) (Or.inl (by omega)), notFreeTO_subst (z := 4) (Or.inl (by omega)),
    notFreeTO_subst (z := 906) (Or.inr (by omega)), notFreeTO_subst (z := 907) (Or.inr (by omega)), notFreeTO_subst (z := 908) (Or.inr (by omega)), notFreeTO_subst (z := 909) (Or.inr (by omega)), notFreeTO_subst (z := 910) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 4) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 910) (by omega) (by omega) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free x 907 t (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 e1 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 e2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free t 908 e1 (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 909 e2 (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 910 out (termBelow_not_mem ht (by omega)), term_subst_of_not_free e1 909 e2 (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 910 out (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e2 910 out (termBelow_not_mem he2 (by omega))] at hi
  exact impE (impE (impE hi hnf) hag) hc

/-- Numeral instantiation commutes with closing a term under a bound variable (combined existence + commutation). -/
theorem instT_closeT_exists_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsTermO (.var 0)) (.imp (CloseT (consL (bindVar (.var 1)) (.var 2)) (.var 0) (.var 4))
        (.ex fb2 (.and (InstT (.var 1) (.var 3) (.var 4) (.var fb2))
                       (CloseT (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 0) (.var fb2))))))))))) := by
  let P : Form := .all 705 (.all 706 (.all 707 (.all 708
    (.imp (CloseT (consL (bindVar (.var 705)) (.var 706)) (.var 0) (.var 708))
      (.ex fb2 (.and (InstT (.var 705) (.var 707) (.var 708) (.var fb2))
                     (CloseT (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 0) (.var fb2))))))))
  have hBP : AllBoundIn 700 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))))))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    simp only [P, Form.ex, Form.and, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h | h; omega; omega; omega; omega
    · have := closeT_boundIn (consL (bindVar (.var 705)) (.var 706)) (.var 0) (.var 708) 795 h; omega
    · omega
    · have := instT_boundIn (.var 705) (.var 707) (.var 708) (.var fb2) 795 h; omega
    · have := closeT_boundIn (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 0) (.var fb2) 795 h; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with h1 | h2
    · have h := (pair3T_vars (consL (bindVar (.var 705)) (.var 706)) (.var 0) (.var 708) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
      simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h
      rcases h with (rfl | rfl) | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · rcases h2.1 with h2a | h2b
      · have h := (pair4T_vars (.var 705) (.var 707) (.var 708) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h2a)
        simp only [Term.vars, List.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.1.2; exact absurd rfl hz.1.1.2; exact absurd rfl h2.2
      · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2b)
        simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
        rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.1.2; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl h2.2
  have hPSub : ∀ t, TermBelow 700 t → P.subst 0 t = .all 705 (.all 706 (.all 707 (.all 708
      (.imp (CloseT (consL (bindVar (.var 705)) (.var 706)) t (.var 708))
        (.ex fb2 (.and (InstT (.var 705) (.var 707) (.var 708) (.var fb2))
                       (CloseT (consL (bindVal (.var 705) (.var 707)) (.var 706)) t (.var fb2)))))))) := fun t ht => by
    simp only [P, Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 0 by omega, show fb2 ≠ 0 by omega]
  have hUse : ∀ {Δ} {t x e n a : Term}, TermBelow 700 t → TermBelow 706 x → TermBelow 707 e → TermBelow 708 n → TermBelow 800 a →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (CloseT (consL (bindVar (.var 705)) (.var 706)) t (.var 708))
        (.ex fb2 (.and (InstT (.var 705) (.var 707) (.var 708) (.var fb2)) (CloseT (consL (bindVal (.var 705) (.var 707)) (.var 706)) t (.var fb2))))))))) →
      Prov Δ (CloseT (consL (bindVar x) e) t a) → Prov Δ (.ex fb2 (.and (InstT x n a (.var fb2)) (CloseT (consL (bindVal x n) e) t (.var fb2)))) := fun {Δ t x e n a} ht hx he hn ha hall hc => by
    have s1 := allE 705 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))))) hx) hall
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 705 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 705) (Or.inl (by omega)), instT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega,
      term_subst_of_not_free t 705 x (termBelow_not_mem ht (by omega))] at s1
    have s2 := allE 706 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))))) he) s1
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 706 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 706) (Or.inl (by omega)), instT_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega, show fb2 ≠ 706 by omega,
      term_subst_of_not_free t 706 e (termBelow_not_mem ht (by omega)), term_subst_of_not_free x 706 e (termBelow_not_mem hx (by omega))] at s2
    have s3 := allE 707 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instT_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))) hn) s2
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 707 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 707) (Or.inl (by omega)), instT_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega, show fb2 ≠ 707 by omega,
      term_subst_of_not_free t 707 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free x 707 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free e 707 n (termBelow_not_mem he (by omega))] at s3
    have s4 := allE 708 a _ (safe_of_boundIn_below (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)))) ha) s3
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 708 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 708) (Or.inl (by omega)), instT_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb2 ≠ 708 by omega,
      term_subst_of_not_free t 708 a (termBelow_not_mem ht (by omega)), term_subst_of_not_free x 708 a (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free e 708 a (termBelow_not_mem he (by omega)), term_subst_of_not_free n 708 a (termBelow_not_mem hn (by omega))] at s4
    exact impE s4 hc
  have hInd : Derives (.all 0 (.imp (IsTermO (.var 0)) P)) := by
    refine horn_ind_closed isTermOBody_valid P hBP hP795 hP1 ?_
    have hEv2 := allFreeBelow_horn_ind_eval isTermOBody_valid P hP1 (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 (P.subst 0 (.var 795)) t).subst z s = PAt 795 (P.subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free (P.subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub P 0 (.var 795) hm with ha | hb; have := hP1 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((isTermOBody.eval (fun u => .and (hornDerivable isTermOBody u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.eq (.var 1) (tvO (.var hv0))))
        (.or (.eq (.var 1) tzO)
        (.or (.ex hv0 (.and (.eq (.var 1) (tsO (.var hv0))) (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (taO (.var hv0) (.var hv1))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))
             (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tmO (.var hv0) (.var hv1))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))))) := by
      conv => lhs; arg 1; arg 2; unfold isTermOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and, form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, horn_subst isTermOBody_valid (x := hornV) (Or.inl (by omega)), IsTermO,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 (P.subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := hP1 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 (P.subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz))
    have hGoalSub : ∀ {Δ} {t : Term}, TermBelow 700 t → Prov Δ (.eq (.var 1) t) → Prov Δ (P.subst 0 t) → Prov Δ (P.subst 0 (.var 1)) := fun {Δ t} ht heq hp =>
      eqSubstCtx 0 t (.var 1) P (safe_of_boundIn_below hBP ht) (safe_of_boundIn_below hBP (tbV7 1)) (eqSymm heq) hp
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
        (hMkC : ∀ {Δ} {e a b a' b' out}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (CloseT e (tagT k (pairT a b)) out))
        (hMkI : ∀ {Δ} {x n a b a' b' out}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstT x n (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT k (pairT (.var hv0) (.var hv1)))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
          (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))) →
        Prov [.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT k (pairT (.var hv0) (.var hv1)))) (.and (.and (IsTermO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
          (.and (IsTermO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))] (P.subst 0 (.var 1)) := fun k isMul hk hMkC hMkI hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH1 := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andEL (andER assumeHead)))
      have hIH2 := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hPSub _ (tbV7 10)] at hIH1; rw [hPSub _ (tbV7 11)] at hIH2
      refine hGoalSub (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11))) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tagT k (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 705) (by omega))) (termBelow_var (x := 706) (by omega)))
          (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hG709 : AllFreeBelow 709 (.ex fb2 (.and (InstT (.var 705) (.var 707) (.var 708) (.var fb2))
          (CloseT (consL (bindVal (.var 705) (.var 707)) (.var 706)) (tagT k (pairT (.var 10) (.var 11))) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 707) (.var 708) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (tagT k (pairT (.var 10) (.var 11))) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with ((rfl | rfl) | rfl) | (rfl | rfl) | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE2_low fb2 fb3 710 711 (closeT_bin_inv k isMul hk (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (tbV8 10) (tbV8 11) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _))) hCtx709 hG709
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (consL (bindVar (.var 705)) (.var 706)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVar (.var 705)) (.var 706)) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h
            · simp [Term.vars] at h; exact Or.inl h
            · simp [Term.vars] at h; exact absurd h hz.2
            · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 705) (by omega))) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 705) (by omega))) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
            (allFreeBelow_foldBinT k isMul (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 708) (by omega)))))
        (ctxFreeBelow_mono (by omega) hCtx709)
      refine exE1_low fb2 712 (hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) hCtx712 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 707) (.var 710) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx713 => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega] at hCtx713 ⊢
      refine exE1_low fb2 713 (hUse (tbV7 11) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) (andEL (andER (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) hCtx713 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 707) (.var 711) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx714 => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega] at hCtx714 ⊢
      refine exE1_low fb2 714 (foldBinT_total k isMul (tbV8 712) (tbV8 713)) (by omega) ⟨by omega, by omega⟩ (foldBinT_boundIn k isMul _ _ _) hCtx714 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          rcases foldBinT_freeVars k isMul (.var 712) (.var 713) (.var fb2) z hz with h | h | h
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inr (by omega)
          · simp [Term.vars] at h; exact Or.inl h) fun hCtx715 => ?_
      simp only [foldBinT_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (712 : Nat) ≠ fb2 by omega, show (713 : Nat) ≠ fb2 by omega] at hCtx715 ⊢
      refine exI_b fb2 (.var 714) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (tbV8 714) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
      refine andI ?_ (hMkC (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (tbV8 10) (tbV8 11) (tbV8 712) (tbV8 713) (tbV8 714) assumeHead (andER (weakHead (weakHead assumeHead))) (andER (weakHead assumeHead)))
      refine orE (andER (andER (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · refine exE2_low_head fb0 fb1 715 716 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
          hCtx715 (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)) (termBelow_var (x := 714) (by omega))))
          (allFreeBelow_or_left (allFreeBelow_foldBinT k isMul (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 708) (by omega)))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
          show (710 : Nat) ≠ fb0 by omega, show (711 : Nat) ≠ fb0 by omega, show (708 : Nat) ≠ fb0 by omega,
          show (710 : Nat) ≠ fb1 by omega, show (711 : Nat) ≠ fb1 by omega, show (708 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (715 : Nat) ≠ fb1 by omega]
        exact instT_congr (tbV8 705) (tbV8 707) (termBelow_constF (termBelow_termOp isMul (tbV8 715) (tbV8 716))) (termBelow_constF (termBelow_termOp isMul (tbV8 715) (tbV8 716)))
          (tbV8 705) (tbV8 707) (tbV8 708) (tbV8 714) (eqRefl _) (eqRefl _) (eqSymm (andER (andER assumeHead)))
          (eqSymm (foldBinT_const_inv k isMul (tbV8 715) (tbV8 716) (tbV8 714)
            (foldBinT_congr k isMul (tbV8 712) (tbV8 713) (tbV8 714) (termBelow_constF (tbV8 715)) (termBelow_constF (tbV8 716)) (tbV8 714)
              (instT_const_inv (tbV8 705) (tbV8 707) (tbV8 715) (tbV8 712)
                (instT_congr (tbV8 705) (tbV8 707) (tbV8 710) (tbV8 712) (tbV8 705) (tbV8 707) (termBelow_constF (tbV8 715)) (tbV8 712) (eqRefl _) (eqRefl _) (andEL assumeHead) (eqRefl _) (andEL (weakHead (weakHead (weakHead assumeHead))))))
              (instT_const_inv (tbV8 705) (tbV8 707) (tbV8 716) (tbV8 713)
                (instT_congr (tbV8 705) (tbV8 707) (tbV8 711) (tbV8 713) (tbV8 705) (tbV8 707) (termBelow_constF (tbV8 716)) (tbV8 713) (eqRefl _) (eqRefl _) (andEL (andER assumeHead)) (eqRefl _) (andEL (weakHead (weakHead assumeHead)))))
              (eqRefl _) (weakHead assumeHead))))
          (instT_const (tbV8 705) (tbV8 707) (termBelow_termOp isMul (tbV8 715) (tbV8 716)))
      · exact instT_congr (tbV8 705) (tbV8 707) (termBelow_tagT k (termBelow_pairT (tbV8 710) (tbV8 711))) (tbV8 714)
          (tbV8 705) (tbV8 707) (tbV8 708) (tbV8 714) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _)
          (hMkI (tbV8 705) (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 712) (tbV8 713) (tbV8 714) (weakHead assumeHead) (andEL (weakHead (weakHead (weakHead assumeHead)))) (andEL (weakHead (weakHead assumeHead))))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head ?_ ?_ ?_
      (hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) closeT_ta instT_add (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) closeT_tm instT_mul (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine hGoalSub (termBelow_tvO (tbV7 10)) assumeHead ?_
      rw [hPSub _ (termBelow_tvO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (orE (em (.eq (.var 10) (.var 705))) ?_ ?_)))))
      · refine exI_b fb2 (constF (.var 707)) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (termBelow_constF (tbV8 707)) ?_
        simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact andI (instT_congr (tbV8 705) (tbV8 707) (termBelow_varF (tbV8 705)) (termBelow_constF (tbV8 707)) (tbV8 705) (tbV8 707) (tbV8 708) (termBelow_constF (tbV8 707))
            (eqRefl _) (eqRefl _)
            (eqSymm (closeT_unique (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (termBelow_tvO (tbV8 705)) (tbV8 708) (termBelow_varF (tbV8 705))
              (closeT_congr (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (termBelow_tvO (tbV8 10)) (tbV8 708)
                (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (termBelow_tvO (tbV8 705)) (tbV8 708) (eqRefl _) (tag_congr 0 assumeHead) (eqRefl _) (weakHead assumeHead))
              (closeT_tv_bound (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (tbV8 705) (lookupEnv_bindVar_eq (tbV8 705) (tbV8 706)))))
            (eqRefl _) (instT_var_eq (tbV8 705) (tbV8 707)))
          (closeT_congr (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (termBelow_tvO (tbV8 705)) (termBelow_constF (tbV8 707))
            (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (termBelow_tvO (tbV8 10)) (termBelow_constF (tbV8 707)) (eqRefl _) (tag_congr 0 (eqSymm assumeHead)) (eqRefl _)
            (closeT_tv_val (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (tbV8 705) (tbV8 707) (lookupEnv_bindVal_eq (tbV8 705) (tbV8 707) (tbV8 706))))
      · refine orE (closeT_tv_inv (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (tbV8 10) (tbV8 708) (weakHead assumeHead)) ?_ ?_
        · refine exI_b fb2 (varF (.var 10)) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (termBelow_varF (tbV8 10)) ?_
          simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
            show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
          exact andI (instT_congr (tbV8 705) (tbV8 707) (termBelow_varF (tbV8 10)) (termBelow_varF (tbV8 10)) (tbV8 705) (tbV8 707) (tbV8 708) (termBelow_varF (tbV8 10))
              (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (instT_var_ne (tbV8 705) (tbV8 707) (tbV8 10) (weakHead assumeHead)))
            (closeT_tv_bound (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (tbV8 10)
              (lookupEnv_bindVal_ne (tbV8 705) (tbV8 707) (tbV8 706) (tbV8 10) (termBelow_resBound 800) (negI (negE (weakHead (weakHead assumeHead)) (eqSymm assumeHead)))
                (lookupEnv_bindVar_ne_inv (tbV8 705) (tbV8 706) (tbV8 10) (termBelow_resBound 800) (negI (negE (weakHead (weakHead assumeHead)) (eqSymm assumeHead))) (andEL assumeHead))))
        · refine exE1_low_head fb2 710 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (lookupEnv_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
            (ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
              (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 705) (by omega))) (termBelow_var (x := 706) (by omega))) (termBelow_tvO (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 708) (by omega))))
                (ctxFreeBelow_mono (N := 710) (by omega) hCtx11)))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.and, Form.freeVars, List.mem_append] at hz
              rcases hz with h1 | h2
              · have h := (pair4T_vars (.var 705) (.var 707) (.var 708) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
                simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (tvO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
                simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
                rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl)
            (allFreeBelow_ex fun z hz => by
              simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz with h1 | rfl | rfl
              · have h := (pair3T_vars (consL (bindVar (.var 705)) (.var 706)) (.var 10) (resVal (.var fb2)) z).mp (hornDerivable_freeVars lookupEnvBody_valid _ z h1)
                simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · exact Or.inr (by omega)
              · exact Or.inl rfl) ?_
          simp only [form_subst_and, Form.subst, tagT_subst, consT_subst, lookupEnv_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
          refine exI_b fb2 (constF (.var 710)) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (termBelow_constF (tbV8 710)) ?_
          simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
            show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
          exact andI (instT_congr (tbV8 705) (tbV8 707) (termBelow_constF (tbV8 710)) (termBelow_constF (tbV8 710)) (tbV8 705) (tbV8 707) (tbV8 708) (termBelow_constF (tbV8 710))
              (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (instT_const (tbV8 705) (tbV8 707) (tbV8 710)))
            (closeT_tv_val (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (tbV8 10) (tbV8 710)
              (lookupEnv_bindVal_ne (tbV8 705) (tbV8 707) (tbV8 706) (tbV8 10) (termBelow_resVal (tbV8 710)) (negI (negE (weakHead (weakHead assumeHead)) (eqSymm assumeHead)))
                (lookupEnv_bindVar_ne_inv (tbV8 705) (tbV8 706) (tbV8 10) (termBelow_resVal (tbV8 710)) (negI (negE (weakHead (weakHead assumeHead)) (eqSymm assumeHead))) (andEL assumeHead))))
    · have hC : CtxFreeBelow 700 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 1) (by omega)) (termBelow_tzO 700)) (ctxFreeBelow_nil 700)
      refine hGoalSub (termBelow_tzO 700) assumeHead ?_
      rw [hPSub _ (termBelow_tzO 700)]
      refine allI 705 (ctxFreeBelow_fresh hC (by omega)) (allI 706 (ctxFreeBelow_fresh hC (by omega)) (allI 707 (ctxFreeBelow_fresh hC (by omega)) (allI 708 (ctxFreeBelow_fresh hC (by omega)) (impI ?_))))
      refine exI_b fb2 (constF .zero) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (termBelow_constF (termBelow_zero 800)) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
      exact andI (instT_congr (tbV8 705) (tbV8 707) (termBelow_constF (termBelow_zero 800)) (termBelow_constF (termBelow_zero 800)) (tbV8 705) (tbV8 707) (tbV8 708) (termBelow_constF (termBelow_zero 800))
          (eqRefl _) (eqRefl _) (eqSymm (closeT_tz_inv (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (tbV8 708) assumeHead)) (eqRefl _) (instT_const (tbV8 705) (tbV8 707) (termBelow_zero 800)))
        (closeT_tz (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), hPAtSub (show hv0 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      have hIH := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx11) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 10)] at hIH
      refine hGoalSub (termBelow_tsO (tbV7 10)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tsO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_))))
      have hCtx709 : CtxFreeBelow 709 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 705) (by omega))) (termBelow_var (x := 706) (by omega))) (termBelow_tsO (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx11)
      have hG709 : AllFreeBelow 709 (.ex fb2 (.and (InstT (.var 705) (.var 707) (.var 708) (.var fb2)) (CloseT (consL (bindVal (.var 705) (.var 707)) (.var 706)) (tsO (.var 10)) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 707) (.var 708) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (tsO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      refine exE1_low fb2 710 (closeT_ts_inv (termBelow_consL (termBelow_bindVar (tbV8 705)) (tbV8 706)) (tbV8 10) (tbV8 708) assumeHead)
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _)) hCtx709 hG709
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair3T_vars (consL (bindVar (.var 705)) (.var 706)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · rcases foldSucc_freeVars (.var fb2) (.var 708) z h2 with h | h <;> simp [Term.vars] at h
            exact Or.inl h; exact Or.inr (by omega)) fun hCtx711 => ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), consT_subst, tagT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) hCtx711 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 705) (.var 707) (.var 710) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (consL (bindVal (.var 705) (.var 707)) (.var 706)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx712 => ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega] at hCtx712 ⊢
      refine exE1_low fb2 712 (foldSucc_total (tbV8 711)) (by omega) ⟨by omega, by omega⟩ (foldSucc_boundIn _ _) hCtx712 (allFreeBelow_mono (by omega) hG709)
        (allFreeBelow_ex fun z hz => by
          rcases foldSucc_freeVars (.var 711) (.var fb2) z hz with h | h <;> simp [Term.vars] at h
          exact Or.inr (by omega); exact Or.inl h) fun hCtx713 => ?_
      simp only [foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte, show (711 : Nat) ≠ fb2 by omega] at hCtx713 ⊢
      refine exI_b fb2 (.var 712) _ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) (tbV8 712) ?_
      simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
      refine andI ?_ (closeT_ts (termBelow_consL (termBelow_bindVal (tbV8 705) (tbV8 707)) (tbV8 706)) (tbV8 10) (tbV8 711) (tbV8 712) assumeHead (andER (weakHead assumeHead)))
      refine orE (andER (weakHead (weakHead assumeHead))) ?_ ?_
      · refine exE1_low_head fb0 713 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) hCtx713
          (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)) (termBelow_var (x := 712) (by omega))))
          (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 708) (by omega)))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (710 : Nat) ≠ fb0 by omega, show (708 : Nat) ≠ fb0 by omega]
        exact instT_congr (tbV8 705) (tbV8 707) (termBelow_constF (termBelow_succ (tbV8 713))) (termBelow_constF (termBelow_succ (tbV8 713))) (tbV8 705) (tbV8 707) (tbV8 708) (tbV8 712)
          (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
          (eqSymm (foldSucc_const_inv (tbV8 713) (tbV8 712)
            (foldSucc_congr (tbV8 711) (tbV8 712) (termBelow_constF (tbV8 713)) (tbV8 712)
              (instT_const_inv (tbV8 705) (tbV8 707) (tbV8 713) (tbV8 711)
                (instT_congr (tbV8 705) (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 705) (tbV8 707) (termBelow_constF (tbV8 713)) (tbV8 711) (eqRefl _) (eqRefl _) (andEL assumeHead) (eqRefl _) (andEL (weakHead (weakHead assumeHead)))))
              (eqRefl _) (weakHead assumeHead))))
          (instT_const (tbV8 705) (tbV8 707) (termBelow_succ (tbV8 713)))
      · exact instT_congr (tbV8 705) (tbV8 707) (termBelow_succF (tbV8 710)) (tbV8 712) (tbV8 705) (tbV8 707) (tbV8 708) (tbV8 712)
          (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (instT_succ (tbV8 705) (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 712) (weakHead assumeHead) (andEL (weakHead (weakHead assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [CloseT (consL (bindVar (.var 1)) (.var 2)) (.var 0) (.var 4), IsTermO (.var 0)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  exact hUse (tbV7 0) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (tbV8 4) (impE h0 (weakHead assumeHead)) assumeHead

theorem instT_closeT {Γ : List Form} {x env n t a b : Term}
    (hx : TermBelow 800 x) (henv : TermBelow 800 env) (hn : TermBelow 800 n) (ht : TermBelow 800 t) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : Prov Γ (CloseT (consL (bindVar x) env) t a)) (hi : Prov Γ (InstT x n a b)) :
    Prov Γ (CloseT (consL (bindVal x n) env) t b) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (CloseT (consL (bindVar (.var 1)) (.var 2)) (.var 0) (.var 4))
        (.imp (InstT (.var 1) (.var 3) (.var 4) (.var 5))
          (CloseT (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 0) (.var 5)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI ?_)))))))
    have hEx : Prov [InstT (.var 1) (.var 3) (.var 4) (.var 5), CloseT (consL (bindVar (.var 1)) (.var 2)) (.var 0) (.var 4)]
        (.ex fb2 (.and (InstT (.var 1) (.var 3) (.var 4) (.var fb2)) (CloseT (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 0) (.var fb2)))) := by
      have h0 := inst01234 (Γ := [InstT (.var 1) (.var 3) (.var 4) (.var 5), CloseT (consL (bindVar (.var 1)) (.var 2)) (.var 0) (.var 4)])
        instT_closeT_exists_closed (allBoundIn_imp (isTermO_boundIn _) (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)))))
        (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 4)
      simp only [Form.subst, form_subst_and,
        form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega), form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
        form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega), form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
        consT_subst, tagT_subst, Code.pairT_subst,
        isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)), isTermO_subst (x := 3) (Or.inl (by omega)), isTermO_subst (x := 4) (Or.inl (by omega)),
        isTermO_subst (x := 906) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), isTermO_subst (x := 910) (Or.inr (by omega)),
        closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)),
        closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)),
        instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)),
        instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)),
        Term.subst, ↓reduceIte,
        show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 4 by omega,
        show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega, show fb2 ≠ 910 by omega,
        show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
        show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
        show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
        show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
        show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
        show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega] at h0
      exact impE (impE h0 (closeT_isTermO (termBelow_consL (termBelow_bindVar (tbV8 1)) (tbV8 2)) (tbV8 0) (tbV8 4) (weakHead assumeHead))) (weakHead assumeHead)
    refine exE1_low fb2 10 hEx (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn instTBody_valid (termBelow_pair4T (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 4) (by omega)))) (ctxFreeBelow_nil 6)))
      (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega))) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 5) (by omega))))
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair4T_vars (.var 1) (.var 3) (.var 4) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair3T_vars (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
          simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [form_subst_and, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega]
    exact closeT_congr (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 3)) (tbV8 2)) (tbV8 0) (tbV8 10)
      (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 3)) (tbV8 2)) (tbV8 0) (tbV8 5)
      (eqRefl _) (eqRefl _) (instT_unique (tbV8 1) (tbV8 3) (tbV8 4) (tbV8 10) (tbV8 5) (andEL assumeHead) (weakHead assumeHead)) (andER assumeHead)
  have h0 := inst012345 (Γ := Γ) hClosed (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _))) ht hx henv hn ha hb
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)), closeT_subst (z := 5) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)), closeT_subst (z := 911) (Or.inr (by omega)),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)), instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)), instT_subst (z := 5) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)), instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)), instT_subst (z := 911) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free t 907 x (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 908 env (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 910 a (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 911 b (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free env 909 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 910 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 911 b (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free n 910 a (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 b (termBelow_not_mem hn (by omega)), term_subst_of_not_free a 911 b (termBelow_not_mem ha (by omega))] at h0
  exact impE (impE h0 hc) hi

/-- Object-level term substitution commutes with `CloseT`: if `SubstTO x w a b` and `CloseT env w (constF n)`,
    then `CloseT (consL (bindVal x n) env) a out ↔ CloseT env b out`. -/
theorem closeT_substTO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (SubstTO (.var 0) (.var 1) (.var 2) (.var 3))
        (.imp (CloseT (.var 4) (.var 1) (constF (.var 5)))
          (.iff (CloseT (consL (bindVal (.var 0) (.var 5)) (.var 4)) (.var 2) (.var 6))
                (CloseT (.var 4) (.var 3) (.var 6)))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707
    (.imp (CloseT (.var 705) (.var 1) (constF (.var 706)))
      (.iff (CloseT (consL (bindVal (.var 0) (.var 706)) (.var 705)) (.var 2) (.var 707))
            (CloseT (.var 705) (.var 3) (.var 707))))))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.iff, Form.and, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | ((h | h) | (h | h))
    · omega
    · omega
    · omega
    · have := closeT_boundIn (.var 705) (.var 1) (constF (.var 706)) 795 h; omega
    · have := closeT_boundIn (consL (bindVal (.var 0) (.var 706)) (.var 705)) (.var 2) (.var 707) 795 h; omega
    · have := closeT_boundIn (.var 705) (.var 3) (.var 707) 795 h; omega
    · have := closeT_boundIn (.var 705) (.var 3) (.var 707) 795 h; omega
    · have := closeT_boundIn (consL (bindVal (.var 0) (.var 706)) (.var 705)) (.var 2) (.var 707) 795 h; omega
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.iff, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1 with h1 | ((h2 | h3) | (h4 | h5))
    · have h := (pair3T_vars (.var 705) (.var 1) (constF (.var 706)) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
      simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.2
    · have h := (pair3T_vars (consL (bindVal (.var 0) (.var 706)) (.var 705)) (.var 2) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
      simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
      exact Or.inr (by omega); exact absurd rfl hz.2; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair3T_vars (.var 705) (.var 3) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair3T_vars (.var 705) (.var 3) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h4)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair3T_vars (consL (bindVal (.var 0) (.var 706)) (.var 705)) (.var 2) (.var 707) z).mp (hornDerivable_freeVars closeTBody_valid _ z h5)
      simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
      exact Or.inr (by omega); exact absurd rfl hz.2; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
  have hQ4AtEq : ∀ x w a b, TermBelow 700 x → TermBelow 700 w → TermBelow 700 a → TermBelow 700 b →
      Q4At Q x w a b = .all 705 (.all 706 (.all 707 (.imp (CloseT (.var 705) w (constF (.var 706)))
        (.iff (CloseT (consL (bindVal x (.var 706)) (.var 705)) a (.var 707)) (CloseT (.var 705) b (.var 707)))))) := fun x w a b hx hw ha hb => by
    simp only [Q4At, Q, Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
      closeT_subst (z := 700) (Or.inl (by omega)), closeT_subst (z := 701) (Or.inl (by omega)), closeT_subst (z := 702) (Or.inl (by omega)), closeT_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 2 by omega, show (706 : Nat) ≠ 3 by omega,
      show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega, show (706 : Nat) ≠ 702 by omega, show (706 : Nat) ≠ 703 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 2 by omega, show (707 : Nat) ≠ 3 by omega,
      show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega, show (707 : Nat) ≠ 702 by omega, show (707 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free x 701 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 702 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 703 b (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free w 702 a (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 703 b (termBelow_not_mem hw (by omega)), term_subst_of_not_free a 703 b (termBelow_not_mem ha (by omega))]
  have hUse : ∀ {Δ} {x w a b e n o : Term}, TermBelow 700 x → TermBelow 700 w → TermBelow 700 a → TermBelow 700 b →
      TermBelow 706 e → TermBelow 707 n → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.imp (CloseT (.var 705) w (constF (.var 706)))
        (.iff (CloseT (consL (bindVal x (.var 706)) (.var 705)) a (.var 707)) (CloseT (.var 705) b (.var 707))))))) →
      Prov Δ (CloseT e w (constF n)) →
      Prov Δ (.iff (CloseT (consL (bindVal x n) e) a o) (CloseT e b o)) := fun {Δ x w a b e n o} hx hw ha hb he hn ho hall hcw => by
    have s1 := allE 705 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)))))) he) hall
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega,
      term_subst_of_not_free x 705 e (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 705 e (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free a 705 e (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 705 e (termBelow_not_mem hb (by omega))] at s1
    have s2 := allE 706 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))))) hn) s1
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, term_subst_of_not_free x 706 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 706 n (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free a 706 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 706 n (termBelow_not_mem hb (by omega)), term_subst_of_not_free e 706 n (termBelow_not_mem he (by omega))] at s2
    have s3 := allE 707 o _ (safe_of_boundIn_below (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_iff (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))) ho) s2
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 707 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 707 o (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free a 707 o (termBelow_not_mem ha (by omega)), term_subst_of_not_free b 707 o (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free e 707 o (termBelow_not_mem he (by omega)), term_subst_of_not_free n 707 o (termBelow_not_mem hn (by omega))] at s3
    exact impE s3 hcw
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (SubstTO (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed substTOBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval substTOBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((substTOBody.eval (fun u => .and (hornDerivable substTOBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tvO (.var hv0)) (.var hv1))) (IsTermO (.var hv1)))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tvO (.var hv2)) (tvO (.var hv2)))) (.and (IsTermO (.var hv1)) (.neg (.eq (.var hv2) (.var hv0))))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) tzO tzO)) (IsTermO (.var hv1)))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tsO (.var hv2)) (tsO (.var hv3))))
              (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (taO (.var hv2) (.var hv3)) (taO (.var hv4) (.var hv5))))
              (.and (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tmO (.var hv2) (.var hv3)) (tmO (.var hv4) (.var hv5))))
              (.and (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold substTOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hornV) (Or.inl (by omega)),
        horn_subst substTOBody_valid (x := hornV) (Or.inl (by omega)), SubstTO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : (k = 3 ∧ isMul = false) ∨ (k = 4 ∧ isMul = true))
        (hMk : ∀ {Δ} {e a b a' b' out}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 out →
          Prov Δ (FoldBinT k isMul a' b' out) → Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (CloseT e (tagT k (pairT a b)) out)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
          (.and (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT k (pairT (.var hv2) (.var hv3))) (tagT k (pairT (.var hv4) (.var hv5)))))
          (.and (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                (.and (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))))] ((P4 Q).subst 0 (.var 1)) := fun k isMul hk hMk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substTO_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substTO_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substTO_subst (z := hv0) (Or.inl (by omega)), substTO_subst (z := hv1) (Or.inl (by omega)), substTO_subst (z := hv2) (Or.inl (by omega)),
        substTO_subst (z := hv3) (Or.inl (by omega)), substTO_subst (z := hv4) (Or.inl (by omega)), substTO_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14)] at hIH1; rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 14) (tbV7 15))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT k (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT k (termBelow_pairT (tbV7 14) (tbV7 15)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI (iffI ?_ ?_))))
      · refine exE2_low fb2 fb3 710 711 (closeT_bin_inv k isMul hk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 12) (tbV8 13) (tbV8 707) assumeHead)
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _)))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 705) (by omega)))
            (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega)))))
              (ctxFreeBelow_mono (N := 710) (by omega) hCtx16)))
          (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) (termBelow_var (x := 707) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
            rcases hz.1 with h1 | h2 | h3
            · have h := (pair3T_vars (consL (bindVal (.var 10) (.var 706)) (.var 705)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
              exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (consL (bindVal (.var 10) (.var 706)) (.var 705)) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
              exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h
              · simp [Term.vars] at h; exact Or.inl h
              · simp [Term.vars] at h; exact absurd h hz.2
              · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
        simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
          foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
          show (10 : Nat) ≠ fb3 by omega, show (705 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        exact hMk (tbV8 705) (tbV8 14) (tbV8 15) (tbV8 710) (tbV8 711) (tbV8 707) (andER (andER assumeHead))
          (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH1))) (weakHead (weakHead assumeHead)))) (andEL assumeHead))
          (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) (weakHead (weakHead assumeHead)))) (andEL (andER assumeHead)))
      · refine exE2_low fb2 fb3 710 711 (closeT_bin_inv k isMul hk (tbV8 705) (tbV8 14) (tbV8 15) (tbV8 707) assumeHead)
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinT_boundIn k isMul _ _ _)))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega))
            (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega)))))
              (ctxFreeBelow_mono (N := 710) (by omega) hCtx16)))
          (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 705) (by omega)))
            (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 707) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
            rcases hz.1 with h1 | h2 | h3
            · have h := (pair3T_vars (.var 705) (.var 14) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (.var 705) (.var 15) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · rcases foldBinT_freeVars k isMul (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h
              · simp [Term.vars] at h; exact Or.inl h
              · simp [Term.vars] at h; exact absurd h hz.2
              · simp [Term.vars] at h; exact Or.inr (by omega)) ?_
        simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
          foldBinT_subst (z := fb2) (by omega) (by omega), foldBinT_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (14 : Nat) ≠ fb2 by omega, show (15 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
          show (705 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega, show (15 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        exact hMk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 12) (tbV8 13) (tbV8 710) (tbV8 711) (tbV8 707) (andER (andER assumeHead))
          (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH1))) (weakHead (weakHead assumeHead)))) (andEL assumeHead))
          (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 711) (weakHead (weakHead (weakHead hIH2))) (weakHead (weakHead assumeHead)))) (andEL (andER assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_
      (hBinStep 3 false (Or.inl ⟨rfl, rfl⟩) closeT_ta (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hBinStep 4 true (Or.inr ⟨rfl, rfl⟩) closeT_tm (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (tbV7 11) (termBelow_tvO (tbV7 10)) (tbV7 11) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tvO (tbV7 10)) (tbV7 11)]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (iffI ?_ ?_))))
      · exact closeT_congr (tbV8 705) (tbV8 11) (termBelow_constF (tbV8 706)) (tbV8 705) (tbV8 11) (tbV8 707) (eqRefl _) (eqRefl _)
          (closeT_unique (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (termBelow_tvO (tbV8 10)) (termBelow_constF (tbV8 706)) (tbV8 707)
            (closeT_tv_val (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 10) (tbV8 706) (lookupEnv_bindVal_eq (tbV8 10) (tbV8 706) (tbV8 705))) assumeHead)
          (weakHead assumeHead)
      · exact closeT_congr (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (termBelow_tvO (tbV8 10)) (termBelow_constF (tbV8 706))
          (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (termBelow_tvO (tbV8 10)) (tbV8 707) (eqRefl _) (eqRefl _)
          (closeT_unique (tbV8 705) (tbV8 11) (termBelow_constF (tbV8 706)) (tbV8 707) (weakHead assumeHead) assumeHead)
          (closeT_tv_val (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 10) (tbV8 706) (lookupEnv_bindVal_eq (tbV8 10) (tbV8 706) (tbV8 705)))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)), isTermO_subst (x := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (tbV7 11) (termBelow_tvO (tbV7 12)) (termBelow_tvO (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tvO (tbV7 12)) (termBelow_tvO (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (iffI ?_ ?_))))
      · exact closeT_notFreeTO (tbV8 10) (termBelow_tvO (tbV8 12)) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 705) (tbV8 707)
          (notFreeTO_tv (tbV8 10) (tbV8 12) (andER (andER (weakHead (weakHead assumeHead)))))
          (envAgreeExcept_of_bindVal (tbV8 10) (tbV8 706) (tbV8 705)) assumeHead
      · exact closeT_notFreeTO (tbV8 10) (termBelow_tvO (tbV8 12)) (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 707)
          (notFreeTO_tv (tbV8 10) (tbV8 12) (andER (andER (weakHead (weakHead assumeHead)))))
          (envAgreeExcept_symm (tbV8 10) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 705) (envAgreeExcept_of_bindVal (tbV8 10) (tbV8 706) (tbV8 705))) assumeHead
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (tbV7 11) (termBelow_tzO 700) (termBelow_tzO 700) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tzO 700) (termBelow_tzO 700)]
      exact allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (iffI
        (closeT_congr (tbV8 705) (termBelow_tzO 800) (termBelow_constF (termBelow_zero 800)) (tbV8 705) (termBelow_tzO 800) (tbV8 707) (eqRefl _) (eqRefl _)
          (eqSymm (closeT_tz_inv (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 707) assumeHead)) (closeT_tz (tbV8 705)))
        (closeT_congr (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (termBelow_tzO 800) (termBelow_constF (termBelow_zero 800))
          (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (termBelow_tzO 800) (tbV8 707) (eqRefl _) (eqRefl _)
          (eqSymm (closeT_tz_inv (tbV8 705) (tbV8 707) assumeHead)) (closeT_tz (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705))))))))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substTO_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substTO_subst (z := hv0) (Or.inl (by omega)), substTO_subst (z := hv1) (Or.inl (by omega)), substTO_subst (z := hv2) (Or.inl (by omega)), substTO_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (tbV7 11) (termBelow_tsO (tbV7 12)) (termBelow_tsO (tbV7 13)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tsO (tbV7 12)) (termBelow_tsO (tbV7 13))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (iffI ?_ ?_))))
      · refine exE1_low fb2 710 (closeT_ts_inv (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 12) (tbV8 707) assumeHead)
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 705) (by omega))) (termBelow_tsO (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega)))))
              (ctxFreeBelow_mono (N := 710) (by omega) hCtx14)))
          (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_tsO (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 707) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair3T_vars (consL (bindVal (.var 10) (.var 706)) (.var 705)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h; rcases h with ((rfl | rfl) | rfl) | rfl | rfl
              exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · rcases foldSucc_freeVars (.var fb2) (.var 707) z h2 with h | h <;> simp [Term.vars] at h
              exact Or.inl h; exact Or.inr (by omega)) fun _ => ?_
        simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), consT_subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
        exact closeT_ts (tbV8 705) (tbV8 13) (tbV8 710) (tbV8 707) (andER assumeHead)
          (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH))) (weakHead (weakHead assumeHead)))) (andEL assumeHead))
      · refine exE1_low fb2 710 (closeT_ts_inv (tbV8 705) (tbV8 13) (tbV8 707) assumeHead)
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeT_boundIn _ _ _) (foldSucc_boundIn _ _))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_tsO (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 707) (by omega))))
            (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega)))))
              (ctxFreeBelow_mono (N := 710) (by omega) hCtx14)))
          (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 705) (by omega))) (termBelow_tsO (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 707) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair3T_vars (.var 705) (.var 13) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · rcases foldSucc_freeVars (.var fb2) (.var 707) z h2 with h | h <;> simp [Term.vars] at h
              exact Or.inl h; exact Or.inr (by omega)) fun _ => ?_
        simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), foldSucc_subst (z := fb2) (by omega), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
        exact closeT_ts (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 706)) (tbV8 705)) (tbV8 12) (tbV8 710) (tbV8 707) (andER assumeHead)
          (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead hIH))) (weakHead (weakHead assumeHead)))) (andEL assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (impI (impI ?_))))))))
  have h0 := allE (Γ := [CloseT (.var 4) (.var 1) (constF (.var 5)), SubstTO (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)) (tbV8 6) (impE h3 (weakHead assumeHead)) assumeHead

theorem closeT_substTO {Γ : List Form} {x w a b env n out : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (henv : TermBelow 800 env) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hs : Prov Γ (SubstTO x w a b)) (hcw : Prov Γ (CloseT env w (constF n))) :
    Prov Γ (.iff (CloseT (consL (bindVal x n) env) a out) (CloseT env b out)) := by
  have hi := inst0123456 (Γ := Γ) closeT_substTO_closed
    (allBoundIn_imp (substTO_boundIn _ _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_iff (closeT_boundIn _ _ _) (closeT_boundIn _ _ _))))
    hx hw ha hb henv hn ho
  simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    substTO_subst (z := 0) (Or.inl (by omega)), substTO_subst (z := 1) (Or.inl (by omega)), substTO_subst (z := 2) (Or.inl (by omega)), substTO_subst (z := 3) (Or.inl (by omega)),
    substTO_subst (z := 4) (Or.inl (by omega)), substTO_subst (z := 5) (Or.inl (by omega)), substTO_subst (z := 6) (Or.inl (by omega)),
    substTO_subst (z := 906) (Or.inr (by omega)), substTO_subst (z := 907) (Or.inr (by omega)), substTO_subst (z := 908) (Or.inr (by omega)), substTO_subst (z := 909) (Or.inr (by omega)),
    substTO_subst (z := 910) (Or.inr (by omega)), substTO_subst (z := 911) (Or.inr (by omega)), substTO_subst (z := 912) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 4) (Or.inl (by omega)), closeT_subst (z := 5) (Or.inl (by omega)), closeT_subst (z := 6) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    closeT_subst (z := 910) (Or.inr (by omega)), closeT_subst (z := 911) (Or.inr (by omega)), closeT_subst (z := 912) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega,
    term_subst_of_not_free x 907 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 912 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 908 a (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 909 b (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free w 910 env (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 911 n (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 912 out (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 910 env (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 n (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 912 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 910 env (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 911 n (termBelow_not_mem hb (by omega)), term_subst_of_not_free b 912 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free env 911 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 912 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free n 912 out (termBelow_not_mem hn (by omega))] at hi
  exact impE (impE hi hs) hcw

/-- Exponential evaluation bound for closed terms:
    `CloseT env t out → EnvBound env s → out = constF n → Pow2O ((s + 2) * t) p → n + 2 ≤ p`. -/
theorem closeT_eval_bound_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (CloseT (.var 0) (.var 1) (.var 2)) (.imp (EnvBound (.var 0) (.var 3))
        (.imp (.eq (.var 2) (constF (.var 4))) (.imp (Pow2O (.mul (.succ (.succ (.var 3))) (.var 1)) (.var 5))
          (.le (.succ (.succ (.var 4))) (.var 5)))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707
    (.imp (EnvBound (.var 0) (.var 705)) (.imp (.eq (.var 2) (constF (.var 706)))
      (.imp (Pow2O (.mul (.succ (.succ (.var 705))) (.var 1)) (.var 707)) (.le (.succ (.succ (.var 706))) (.var 707)))))))
  have hBQ : AllBoundIn 703 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _))
        (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (pow2O_boundIn _ _)) (allBoundIn_lt _ _ _ _))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.le, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h; omega; omega; omega
    · have := envBound_boundIn (.var 0) (.var 705) 795 h; omega
    · exact nomatch h
    · have := pow2O_boundIn (.mul (.succ (.succ (.var 705))) (.var 1)) (.var 707) 795 h; omega
    · exact nomatch h
  have hQ3 : AllFreeBelow 3 Q := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, Term.vars, List.mem_singleton] at hz
    rcases hz.1.1 with h1 | (rfl | rfl) | h3 | (rfl | rfl)
    · have h := (pairT_vars (.var 0) (.var 705) z).mp (hornDerivable_freeVars envBoundBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact absurd rfl hz.2
    · have h := (pairT_vars (.mul (.succ (.succ (.var 705))) (.var 1)) (.var 707) z).mp (hornDerivable_freeVars pow2Body_valid _ z h3)
      simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · exact absurd rfl hz.2
    · exact absurd rfl hz.1.2
  have hQ3AtEq : ∀ e t o, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o →
      Q3At Q e t o = .all 705 (.all 706 (.all 707 (.imp (EnvBound e (.var 705)) (.imp (.eq o (constF (.var 706)))
        (.imp (Pow2O (.mul (.succ (.succ (.var 705))) t) (.var 707)) (.le (.succ (.succ (.var 706))) (.var 707))))))) := fun e t o he ht ho => by
    simp only [Q3At, Q, Form.le, Form.subst, tagT_subst,
      envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
      envBound_subst (z := 700) (Or.inl (by omega)), envBound_subst (z := 701) (Or.inl (by omega)), envBound_subst (z := 702) (Or.inl (by omega)),
      pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)), pow2O_subst (x := 2) (Or.inl (by omega)),
      pow2O_subst (x := 700) (Or.inl (by omega)), pow2O_subst (x := 701) (Or.inl (by omega)), pow2O_subst (x := 702) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 2 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega, show (706 : Nat) ≠ 702 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 2 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega, show (707 : Nat) ≠ 702 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega,
      term_subst_of_not_free e 701 t (termBelow_not_mem he (by omega)), term_subst_of_not_free e 702 o (termBelow_not_mem he (by omega)), term_subst_of_not_free t 702 o (termBelow_not_mem ht (by omega))]
  have hUse : ∀ {Δ} {e t o s n p : Term}, TermBelow 700 e → TermBelow 700 t → TermBelow 700 o → TermBelow 706 s → TermBelow 800 n → 707 ∉ n.vars → TermBelow 800 p →
      Prov Δ (.all 705 (.all 706 (.all 707 (.imp (EnvBound e (.var 705)) (.imp (.eq o (constF (.var 706)))
        (.imp (Pow2O (.mul (.succ (.succ (.var 705))) t) (.var 707)) (.le (.succ (.succ (.var 706))) (.var 707)))))))) →
      Prov Δ (EnvBound e s) → Prov Δ (.eq o (constF n)) → Prov Δ (Pow2O (.mul (.succ (.succ s)) t) p) → Prov Δ (.le (.succ (.succ n)) p) := fun {Δ e t o s n p} he ht ho hs hn hn707 hp hall heb heo hpw => by
    have a1 := allE 705 s _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envBound_boundIn _ _))
        (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (pow2O_boundIn _ _)) (allBoundIn_lt _ _ _ _)))))) hs) hall
    simp only [Form.subst, tagT_subst, envBound_subst (z := 705) (Or.inl (by omega)), pow2O_subst (x := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega,
      term_subst_of_not_free e 705 s (termBelow_not_mem he (by omega)), term_subst_of_not_free t 705 s (termBelow_not_mem ht (by omega)), term_subst_of_not_free o 705 s (termBelow_not_mem ho (by omega))] at a1
    have a2 := allE 706 n _ (safe_of_not_bound fun z hz hm => by
      simp only [boundVars, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | h1' | h2' | h3' | h4'
      · exact hn707 hm
      · have := envBound_boundIn e s z h1'; have := hn z hm; omega
      · exact nomatch h2'
      · have := pow2O_boundIn (.mul (.succ (.succ s)) t) (.var 707) z h3'; have := hn z hm; omega
      · exact nomatch h4') a1
    simp only [Form.subst, tagT_subst, envBound_subst (z := 706) (Or.inl (by omega)), pow2O_subst (x := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega,
      term_subst_of_not_free e 706 n (termBelow_not_mem he (by omega)), term_subst_of_not_free t 706 n (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free o 706 n (termBelow_not_mem ho (by omega)), term_subst_of_not_free s 706 n (termBelow_not_mem hs (by omega))] at a2
    have a3 := allE 707 p _ (safe_of_boundIn_below (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))) hp) a2
    simp only [Form.subst, tagT_subst, envBound_subst (z := 707) (Or.inl (by omega)), pow2O_subst (x := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free e 707 p (termBelow_not_mem he (by omega)), term_subst_of_not_free t 707 p (termBelow_not_mem ht (by omega)),
      term_subst_of_not_free o 707 p (termBelow_not_mem ho (by omega)), term_subst_of_not_free s 707 p (termBelow_not_mem hs (by omega)),
      term_subst_of_not_free n 707 p hn707] at a3
    exact impE (impE (impE a3 heb) heo) hpw
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.imp (CloseT (.var 0) (.var 1) (.var 2)) Q)))) := by
    refine horn_ind3_closed closeTBody_valid Q hBQ hQ795 hQ3 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeTBody_valid (P3 Q) (p3_freeBelow1 hQ3) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P3 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P3 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P3 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P3 Q) 0 (.var 795) hm with ha | hb; have := p3_freeBelow1 hQ3 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeTBody.eval (fun u => .and (hornDerivable closeTBody u) (PAt 795 ((P3 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (varF (.var hv1)))) (LookupEnv (.var hv0) (.var hv1) resBound))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair3T (.var hv0) (tvO (.var hv1)) (constF (.var hv2)))) (LookupEnv (.var hv0) (.var hv1) (resVal (.var hv2)))))))
        (.or (.ex hv0 (.eq (.var 1) (pair3T (.var hv0) tzO (constF .zero))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair3T (.var hv0) (tsO (.var hv1)) (.var hv3)))
              (.and (FoldSucc (.var hv2) (.var hv3)) (.and (CloseT (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv2))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (taO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldAdd (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4)))))))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tmO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (FoldMul (.var hv3) (.var hv4) (.var hv5))
                (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                      (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeTBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hornV) (Or.inl (by omega)), foldSucc_subst (z := hornV) (by omega),
        foldBinT_subst (z := hornV) (by omega) (by omega), horn_subst closeTBody_valid (x := hornV) (Or.inl (by omega)), CloseT,
        hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P3 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p3_freeBelow1 hQ3 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P3 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p3_boundIn hBQ z hz))
    have hBinStep : ∀ (k : Nat) (isMul : Bool) (hk : k ≠ 0)
        (hOpLe : ∀ {Δ} (a b : Term), Prov Δ (.le (.succ (.succ (termOp isMul a b))) (.mul (.succ (.succ a)) (.succ (.succ b))))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair3T (.var hv0) (tagT k (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (FoldBinT k isMul (.var hv3) (.var hv4) (.var hv5))
            (.and (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv1) (.var hv3))))
                  (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P3 Q).subst 0 (.var 795)) (pair3T (.var hv0) (.var hv2) (.var hv4))))))))))))] ((P3 Q).subst 0 (.var 1)) := fun k isMul hk hOpLe hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldBinT_boundIn k isMul _ _ _))
          (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))
            (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldBinT_subst (z := hv0) (by omega) (by omega), foldBinT_subst (z := hv1) (by omega) (by omega), foldBinT_subst (z := hv2) (by omega) (by omega),
        foldBinT_subst (z := hv3) (by omega) (by omega), foldBinT_subst (z := hv4) (by omega) (by omega), foldBinT_subst (z := hv5) (by omega) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), hPAtSub (show hv5 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      have hIH1 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andEL (andER (andER assumeHead))))
      have hIH2 := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx16) (andER (andER (andER (andER assumeHead))))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1; rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tagT k (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI (impI (impI ?_)))))
      have hCtx708 : CtxFreeBelow 708 _ := ctxFreeBelow_cons
        (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_var (x := 705) (by omega)))) (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 15) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
            (ctxFreeBelow_mono (by omega) hCtx16)))
      have hG708 : AllFreeBelow 708 (.le (.succ (.succ (.var 706))) (.var 707)) := allFreeBelow_le (termBelow_succ (termBelow_succ (termBelow_var (x := 706) (by omega)))) (termBelow_var (x := 707) (by omega))
      refine orE (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · refine exE2_low_head fb0 fb1 710 711 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
          hCtx708 hG708 (allFreeBelow_or_left (allFreeBelow_foldBinT k isMul (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, termOp_subst, Term.subst, ↓reduceIte,
          show (13 : Nat) ≠ fb0 by omega, show (14 : Nat) ≠ fb0 by omega, show (15 : Nat) ≠ fb0 by omega,
          show (13 : Nat) ≠ fb1 by omega, show (14 : Nat) ≠ fb1 by omega, show (15 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (710 : Nat) ≠ fb1 by omega]
        have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
          (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 13) (by omega)) (termBelow_constF (termBelow_var (x := 710) (by omega))))
            (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 14) (by omega)) (termBelow_constF (termBelow_var (x := 711) (by omega))))
              (allFreeBelow_eq (termBelow_var (x := 15) (by omega)) (termBelow_constF (termBelow_termOp isMul (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)))))))
          (ctxFreeBelow_mono (by omega) hCtx708)
        refine exE1_low hv0 712 (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11))) (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx712 (allFreeBelow_mono (by omega) hG708)
          (allFreeBelow_ex fun z hz => by
            have h := (pairT_vars (.mul (.succ (.succ (.var 705))) (.var 11)) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
            simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx713 => ?_
        simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega] at hCtx713 ⊢
        refine exE1_low hv0 713 (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 12))) (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx713 (allFreeBelow_mono (by omega) hG708)
          (allFreeBelow_ex fun z hz => by
            have h := (pairT_vars (.mul (.succ (.succ (.var 705))) (.var 12)) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
            simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega]
        exact leRwL (.var 707)
          (congrSucc (congrSucc (tag_inj (eqTrans (eqSymm (andER (andER (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (leTransCtx (hOpLe (.var 710) (.var 711))
            (leTransCtx
              (leTransCtx
                (mulLeMulR (.succ (.succ (.var 711)))
                  (hUse (tbV7 10) (tbV7 11) (tbV7 13) (termBelow_var (x := 705) (by omega)) (tbV8 710) (by simp [Term.vars]) (tbV8 712)
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hIH1)))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (weakHead (weakHead assumeHead))) (weakHead assumeHead)))
                (mulLeMulL (.var 712)
                  (hUse (tbV7 10) (tbV7 12) (tbV7 14) (termBelow_var (x := 705) (by omega)) (tbV8 711) (by simp [Term.vars]) (tbV8 713)
                    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hIH2)))))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead (weakHead assumeHead)))) assumeHead)))
              (pow2O_mono (termBelow_add (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11)) (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 12)))
                (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (termBelow_tagT k (termBelow_pairT (tbV8 11) (tbV8 12))))
                (termBelow_mul (tbV8 712) (tbV8 713)) (tbV8 707)
                (leRwL _ (mulAddL (.succ (.succ (.var 705))) (.var 11) (.var 12))
                  (mulLeMulL (.succ (.succ (.var 705))) (leOfLt (ltTransCtx (pair_add_lt (.var 11) (.var 12)) (tag_arg_lt k _)))))
                (pow2O_add_mul (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11)) (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 12))
                  (tbV8 712) (tbV8 713) (weakHead assumeHead) assumeHead)
                (weakHead (weakHead (weakHead assumeHead))))))
      · exact tag_contra hk (eqTrans (eqSymm (andER assumeHead)) (weakHead (weakHead assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head ?_ ?_ ?_ ?_
      (hBinStep 3 false (by omega) add_two_le_mul_two (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hBinStep 4 true (by omega) mul_two_le_mul_two (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
    · refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left hEv2) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_varF (tbV7 11))]
      exact allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (impI (impI (impI (tag_contra (by omega) (weakHead assumeHead)))))))
    · refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (lookupEnv_boundIn _ _ _))) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right hEv2)) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, lookupEnv_subst (z := hv0) (Or.inl (by omega)), lookupEnv_subst (z := hv1) (Or.inl (by omega)), lookupEnv_subst (z := hv2) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tvO (tbV7 11)) (termBelow_constF (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI (impI ?_)))))
      exact leTransCtx
        (leRwL _ (congrSucc (congrSucc (tag_inj (weakHead assumeHead))))
          (succLeOfLt (succLtSucc (leLtTransCtx (envBound_lookup_le (tbV8 10) (tbV8 705) (tbV8 11) (tbV8 12) (weakHead (weakHead assumeHead)) (andER (weakHead (weakHead (weakHead assumeHead))))) (ltSuccSelf _)))))
        (leTransCtx
          (leRwL _ (eqTrans (mulSucc (.succ (.succ (.var 705))) .zero) (eqTrans (congrAddL _ (mulZero _)) (zeroAdd _)))
            (mulLeMulL (.succ (.succ (.var 705))) (succLeOfLt (pair_pos .zero (.var 11)))))
          (leOfLt (pow2O_gt (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (termBelow_tvO (tbV8 11))) (tbV8 707) assumeHead)))
    · refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_eq _ _ _ _) (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx11 => ?_
      simp only [Form.subst, tagT_subst, Code.pairT_subst, Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx11) (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700)) assumeHead ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tzO 700) (termBelow_constF (termBelow_zero 700))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (impI (impI ?_)))))
      exact leTransCtx
        (leRwL _ (congrSucc (congrSucc (tag_inj (weakHead assumeHead)))) (succLeOfLt (succLtSucc (zeroLtSucc (.var 705)))))
        (leTransCtx
          (leRwL _ (eqTrans (mulSucc (.succ (.succ (.var 705))) .zero) (eqTrans (congrAddL _ (mulZero _)) (zeroAdd _)))
            (mulLeMulL (.succ (.succ (.var 705))) (succLeOfLt (pair_pos (.num 1) .zero))))
          (leOfLt (pow2O_gt (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (termBelow_tzO 800)) (tbV8 707) assumeHead)))
    · refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (foldSucc_boundIn _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        foldSucc_subst (z := hv0) (by omega), foldSucc_subst (z := hv1) (by omega), foldSucc_subst (z := hv2) (by omega), foldSucc_subst (z := hv3) (by omega),
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)), closeT_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt3_use hBQ hQ795 hQ3 (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER (andER assumeHead)))
      rw [hQ3AtEq _ _ _ (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p3_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13) (andEL assumeHead) ?_
      rw [hQ3AtEq _ _ _ (tbV7 10) (termBelow_tsO (tbV7 11)) (tbV7 13)]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (impI (impI ?_)))))
      have hCtx708 : CtxFreeBelow 708 _ := ctxFreeBelow_cons
        (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_var (x := 705) (by omega)))) (termBelow_tsO (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 13) (by omega)) (termBelow_constF (termBelow_var (x := 706) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 705) (by omega))))
            (ctxFreeBelow_mono (by omega) hCtx14)))
      have hG708 : AllFreeBelow 708 (.le (.succ (.succ (.var 706))) (.var 707)) := allFreeBelow_le (termBelow_succ (termBelow_succ (termBelow_var (x := 706) (by omega)))) (termBelow_var (x := 707) (by omega))
      refine orE (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
      · refine exE1_low_head fb0 710 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)) hCtx708 hG708
          (allFreeBelow_or_left (allFreeBelow_foldSucc (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) ?_
        simp only [form_subst_and, Form.subst, tagT_subst, Term.subst, ↓reduceIte, show (12 : Nat) ≠ fb0 by omega, show (13 : Nat) ≠ fb0 by omega]
        have hCtx711 : CtxFreeBelow 711 _ := ctxFreeBelow_cons
          (allFreeBelow_and (allFreeBelow_eq (termBelow_var (x := 12) (by omega)) (termBelow_constF (termBelow_var (x := 710) (by omega))))
            (allFreeBelow_eq (termBelow_var (x := 13) (by omega)) (termBelow_constF (termBelow_succ (termBelow_var (x := 710) (by omega))))))
          (ctxFreeBelow_mono (by omega) hCtx708)
        refine exE1_low hv0 711 (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11))) (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx711 (allFreeBelow_mono (by omega) hG708)
          (allFreeBelow_ex fun z hz => by
            have h := (pairT_vars (.mul (.succ (.succ (.var 705))) (.var 11)) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
            simp only [Term.vars, List.mem_append, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (705 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega]
        exact leRwL (.var 707)
          (congrSucc (congrSucc (tag_inj (eqTrans (eqSymm (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))))))
          (leTransCtx
            (succLeOfLt (leLtTransCtx
              (hUse (tbV7 10) (tbV7 11) (tbV7 12) (termBelow_var (x := 705) (by omega)) (tbV8 710) (by simp [Term.vars]) (tbV8 711)
                (weakHead (weakHead (weakHead (weakHead (weakHead hIH))))) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (weakHead assumeHead)) assumeHead)
              (ltSuccSelf _)))
            (leTransCtx
              (leRwL _ (eqTrans (addSucc (.var 711) .zero) (congrSucc (addZero (.var 711))))
                (addLeAddL (.var 711) (pow2O_pos (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11)) (tbV8 711) assumeHead)))
              (pow2O_mono (termBelow_succ (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11)))
                (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (termBelow_tsO (tbV8 11)))
                (termBelow_add (tbV8 711) (tbV8 711)) (tbV8 707)
                (leTransCtx
                  (leRwR _ (eqSymm (mulSucc (.succ (.succ (.var 705))) (.var 11)))
                    (leRwL _ (eqTrans (addSucc _ .zero) (congrSucc (addZero _))) (addLeAddL _ (succLeOfLt (zeroLtSucc (.succ (.var 705)))))))
                  (mulLeMulL (.succ (.succ (.var 705))) (succLeOfLt (tag_arg_lt 2 (.var 11)))))
                (pow2O_succ (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 705))) (tbV8 11)) (tbV8 711) assumeHead)
                (weakHead (weakHead assumeHead)))))
      · exact tag_contra (by omega) (eqTrans (eqSymm (andER assumeHead)) (weakHead (weakHead assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))))
  have h0 := allE (Γ := [Pow2O (.mul (.succ (.succ (.var 3))) (.var 1)) (.var 5), .eq (.var 2) (constF (.var 4)), EnvBound (.var 0) (.var 3), CloseT (.var 0) (.var 1) (.var 2)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (termBelow_var (x := 3) (by omega)) (tbV8 4) (by simp [Term.vars]) (tbV8 5)
    (impE h2 (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead

theorem closeT_eval_bound {Γ : List Form} {env t s n p : Term}
    (henv : TermBelow 800 env) (ht : TermBelow 800 t) (hs : TermBelow 800 s) (hn : TermBelow 800 n) (hp : TermBelow 800 p)
    (hc : Prov Γ (CloseT env t (constF n))) (heb : Prov Γ (EnvBound env s))
    (hpw : Prov Γ (Pow2O (.mul (.succ (.succ s)) t) p)) : Prov Γ (.le (.succ (.succ n)) p) := by
  have hi := inst012345 (Γ := Γ) closeT_eval_bound_closed
    (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))
    henv ht (termBelow_constF hn) hs hn hp
  simp only [Form.le, Form.subst, tagT_subst,
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)), closeT_subst (z := 5) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)), closeT_subst (z := 911) (Or.inr (by omega)),
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)), envBound_subst (z := 3) (Or.inl (by omega)), envBound_subst (z := 4) (Or.inl (by omega)), envBound_subst (z := 5) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)), envBound_subst (z := 909) (Or.inr (by omega)), envBound_subst (z := 910) (Or.inr (by omega)), envBound_subst (z := 911) (Or.inr (by omega)),
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)), pow2O_subst (x := 2) (Or.inl (by omega)), pow2O_subst (x := 3) (Or.inl (by omega)), pow2O_subst (x := 4) (Or.inl (by omega)), pow2O_subst (x := 5) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)), pow2O_subst (x := 908) (Or.inr (by omega)), pow2O_subst (x := 909) (Or.inr (by omega)), pow2O_subst (x := 910) (Or.inr (by omega)), pow2O_subst (x := 911) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free env 907 t (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 (constF n) (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 s (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 910 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 911 p (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free t 908 (constF n) (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 909 s (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 910 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 911 p (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free n 909 s (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 910 n (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 p (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free s 910 n (termBelow_not_mem hs (by omega)), term_subst_of_not_free s 911 p (termBelow_not_mem hs (by omega))] at hi
  exact impE (impE (impE (impE hi hc) heb) (eqRefl _)) hpw

end PAKit.Buchholz

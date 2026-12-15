import PAKit.CNF

/-!
# Ordinal Arithmetic Extras, Norm-Dominance (`mc_dominance`), `Shift3O`, and `ω³`-Peeling

Builds the Hardy-machine descent & peeling engine inside `BeeperPA.Spec.PA` on top of `PAKit.CNF`:
1. Ordinal arithmetic lemmas for Buchholz cut-elimination (`MaxO`, `predSuccO_lt_imp_le`,
   `omegaPowO` addition/inequality lemmas, `AddO threeO` characterization & strict monotonicity).
2. Stratified Horn norm bounds (`RunLeO`, `NormLeO`) and the norm-dominance theorem `mc_dominance`.
3. `Shift3O` (`ω³ · α`), order/norm/tau bounds (`Shift3O a + ω³ ≤ Shift3O b` for `a < b`).
4. `Pow2O`, `IterPow2O`, `haltsIn_mono`, and `peel_omega3`.
-/
namespace PAKit.CNFPeel

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF

set_option autoImplicit false

/-! ## 1. Ordinal Arithmetic Extras (`MaxO`, `PredSuccO`, `ω^μ + β`, `3 + e`) -/

/-- `MaxO a b m`: `m = max(a, b)` under the CNF ordinal order `LtO`. -/
def MaxO (a b m : Term) : Form :=
  .or (.and (LeO a b) (.eq m b)) (.and (LtO b a) (.eq m a))

theorem maxO_boundIn (a b m : Term) : AllBoundIn 800 906 (MaxO a b m) :=
  allBoundIn_or
    (allBoundIn_and (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (allBoundIn_eq _ _ _ _))
    (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))

theorem maxO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b m s : Term) :
    (MaxO a b m).subst x s = MaxO (a.subst x s) (b.subst x s) (m.subst x s) := by
  simp only [MaxO, form_subst_or, form_subst_and, Form.subst, cmpO_subst hx, Term.subst]

theorem maxO_not_free {z : Nat} {a b m : Term} (ha : z ∉ a.vars) (hb : z ∉ b.vars) (hm : z ∉ m.vars) :
    z ∉ (MaxO a b m).freeVars :=
  not_mem_freeVars_or
    (not_mem_freeVars_and
      (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars, ha, hb]))
        (by simp [Form.freeVars, ha, hb]))
      (by simp [Form.freeVars, hm, hb]))
    (not_mem_freeVars_and (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars, ha, hb]))
      (by simp [Form.freeVars, hm, ha]))

theorem maxO_total {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hrb : Prov Γ (IsRawE0 b)) :
    Prov Γ (.ex hv0 (MaxO a b (.var hv0))) :=
  orE3 (ltO_trichotomy ha hb hra hrb)
    (exI hv0 b _ (safe_of_boundIn_below (maxO_boundIn _ _ _) hb) (by
      simp only [maxO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
      exact orIL (andI (orIL assumeHead) (eqRefl _))))
    (exI hv0 b _ (safe_of_boundIn_below (maxO_boundIn _ _ _) hb) (by
      simp only [maxO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
      exact orIL (andI (orIR assumeHead) (eqRefl _))))
    (exI hv0 a _ (safe_of_boundIn_below (maxO_boundIn _ _ _) ha) (by
      simp only [maxO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        term_subst_of_not_free a hv0 _ (termBelow_not_mem ha (by omega)),
        term_subst_of_not_free b hv0 _ (termBelow_not_mem hb (by omega))]
      exact orIR (andI assumeHead (eqRefl _))))

theorem maxO_le_left {Γ : List Form} {a b m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hmB : TermBelow 800 m)
    (hm : Prov Γ (MaxO a b m)) : Prov Γ (LeO a m) :=
  orE hm
    (orE (andEL assumeHead)
      (orIL (cmpO_congr ha hb (termBelow_zero 800) ha hmB (termBelow_zero 800)
        (eqRefl _) (eqSymm (andER (weakHead assumeHead))) (eqRefl _) assumeHead))
      (orIR (eqTrans assumeHead (eqSymm (andER (weakHead assumeHead))))))
    (orIR (eqSymm (andER assumeHead)))

theorem maxO_le_right {Γ : List Form} {a b m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hmB : TermBelow 800 m)
    (hm : Prov Γ (MaxO a b m)) : Prov Γ (LeO b m) :=
  orE hm
    (orIR (eqSymm (andER assumeHead)))
    (orIL (cmpO_congr hb ha (termBelow_zero 800) hb hmB (termBelow_zero 800)
      (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (andEL assumeHead)))

theorem maxO_lt {Γ : List Form} {a b m d : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hmB : TermBelow 800 m) (hd : TermBelow 800 d)
    (hm : Prov Γ (MaxO a b m)) (h1 : Prov Γ (LtO a d)) (h2 : Prov Γ (LtO b d)) :
    Prov Γ (LtO m d) :=
  orE hm
    (cmpO_congr hb hd (termBelow_zero 800) hmB hd (termBelow_zero 800)
      (eqSymm (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead h2))
    (cmpO_congr ha hd (termBelow_zero 800) hmB hd (termBelow_zero 800)
      (eqSymm (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead h1))

theorem maxO_isCNF {Γ : List Form} {a b m : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hmB : TermBelow 800 m)
    (hm : Prov Γ (MaxO a b m)) (h1 : Prov Γ (IsCNF a)) (h2 : Prov Γ (IsCNF b)) :
    Prov Γ (IsCNF m) :=
  orE hm
    (isCNF_congr hb hmB (eqSymm (andER assumeHead)) (weakHead h2))
    (isCNF_congr ha hmB (eqSymm (andER assumeHead)) (weakHead h1))

theorem omegaPowO_lt_omegaPowO {Γ : List Form} {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (LtO a b)) : Prov Γ (LtO (omegaPowO a) (omegaPowO b)) :=
  ltO_cons_intro_head ha (termBelow_zeroO 800) hb (termBelow_zeroO 800) h

theorem omegaPowO_le_omegaPowO {Γ : List Form} {a b : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h : Prov Γ (LeO a b)) : Prov Γ (LeO (omegaPowO a) (omegaPowO b)) :=
  orE h (orIL (omegaPowO_lt_omegaPowO ha hb assumeHead)) (orIR (consO_congr assumeHead (eqRefl zeroO)))

theorem ltO_of_ltO_of_leO {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hab : Prov Γ (LtO a b)) (hbc : Prov Γ (LeO b c)) : Prov Γ (LtO a c) :=
  orE hbc
    (ltO_trans ha hb hc (weakHead hab) assumeHead)
    (cmpO_congr ha hb (termBelow_zero 800) ha hc (termBelow_zero 800) (eqRefl _) assumeHead (eqRefl _) (weakHead hab))

theorem ltO_of_leO_of_ltO {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hab : Prov Γ (LeO a b)) (hbc : Prov Γ (LtO b c)) : Prov Γ (LtO a c) :=
  orE hab
    (ltO_trans ha hb hc assumeHead (weakHead hbc))
    (cmpO_congr hb hc (termBelow_zero 800) ha hc (termBelow_zero 800) (eqSymm assumeHead) (eqRefl _) (eqRefl _) (weakHead hbc))

/-- If `IsCNF a`, `IsCNF b`, `PredSuccO a a'`, and `b < a`, then `b ≤ a'`. -/
theorem predSuccO_lt_imp_le_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 1))
      (.imp (PredSuccO (.var 0) (.var 2)) (.imp (LtO (.var 1) (.var 0)) (LeO (.var 1) (.var 2))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 700))
    (.imp (PredSuccO (.var 0) (.var 701)) (.imp (LtO (.var 700) (.var 0)) (LeO (.var 700) (.var 701)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _)
        (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Form.or, Term.vars, List.mem_singleton] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | (h4 | (h5 | h6)))), hne1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars predSuccBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h4)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h5)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
    · omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [LtO (.var 700) (.var 0), PredSuccO (.var 0) (.var 701), IsCNF (.var 700), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
            · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (LeO (.var 700) (.var 701)) :=
      allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)))
        (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LeO (.var 700) (.var 701)).freeVars := fun v hv =>
      not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (by simp [Form.freeVars, Term.vars]; omega)
    refine predSuccO_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_
    · -- a = oneO, a' = zeroO: split b = zeroO vs b = consO 14 15
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) oneO) (.eq (.var 701) zeroO),
          LtO (.var 700) (.var 0), PredSuccO (.var 0) (.var 701), IsCNF (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · simp [Form.and, Form.freeVars, consO_vars, Term.vars]; omega
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · exact orIR (eqTrans assumeHead (eqSymm (andER (weakHead assumeHead))))
      · haveP hLt1 := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_oneO 800) (termBelow_zero 800)
          (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl .zero) (weakHead (weakHead assumeHead))
        exact orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zeroO 800) hLt1)
          (botE (negE (ltO_zero_neg (termBelow_var (by omega))) assumeHead))
          (botE (negE (ltO_zero_neg (termBelow_var (by omega))) (andER assumeHead)))
    · -- a = consO 10 (consO 11 12), a' = consO 10 13, PredSuccO (consO 11 12) 13
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
            (.and (.eq (.var 701) (consO (.var 10) (.var 13))) (PredSuccO (consO (.var 11) (.var 12)) (.var 13))),
          LtO (.var 700) (.var 0), PredSuccO (.var 0) (.var 701), IsCNF (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
      · exact orIL (cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm assumeHead) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega))))
      · haveP hLtCC := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (termBelow_zero 800) (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl .zero) (weakHead (weakHead assumeHead))
        refine orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLtCC) ?_ ?_
        · exact orIL (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead))
        · haveP hCNFa := isCNF_congr (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
            (andEL (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          haveP hInvA := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hCNFa
          haveP hCNFb := isCNF_congr (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          haveP hInvB := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFb
          haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead (weakHead assumeHead))))
            (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
          haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
          simp only [F, Form.subst, form_subst_or, isCNF_subst (x := 0) (Or.inl (by omega)),
            predSuccO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
          haveP hI1 := allE 700 (.var 15) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
              (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))
            (termBelow_var (by omega))) hIH
          simp only [Form.subst, form_subst_or, consO_subst, isCNF_subst (x := 700) (Or.inl (by omega)),
            predSuccO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (11 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hI1
          haveP hI2 := allE 701 (.var 13) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
            (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))
            (termBelow_var (by omega))) hI1
          simp only [Form.subst, form_subst_or, consO_subst, isCNF_subst (x := 701) (Or.inl (by omega)),
            predSuccO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (11 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega, show (15 : Nat) ≠ 701 by omega] at hI2
          haveP hLe15 := impE (impE (impE (impE hI2 (andER hInvA)) (andER hInvB))
            (andER (andER (weakHead (weakHead assumeHead))))) (andER assumeHead)
          exact orE hLe15
            (orIL (cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
              (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
              (eqTrans (consO_congr (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead assumeHead)))))
              (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl .zero)
              (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
                (isCNF_to_raw (termBelow_var (by omega)) (andEL (weakHead hInvA))) assumeHead)))
            (orIR (eqTrans (andEL (weakHead (weakHead assumeHead)))
              (eqTrans (consO_congr (andEL (weakHead assumeHead)) assumeHead) (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_or, isCNF_subst (x := 700) (Or.inl (by omega)),
    predSuccO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
    (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_or, isCNF_subst (x := 701) (Or.inl (by omega)),
    predSuccO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem predSuccO_lt_imp_le {Γ : List Form} {a b a' : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a')
    (hca : Prov Γ (IsCNF a)) (hcb : Prov Γ (IsCNF b)) (hp : Prov Γ (PredSuccO a a')) (hlt : Prov Γ (LtO b a)) :
    Prov Γ (LeO b a') := by
  have hi := inst012 (Γ := Γ) predSuccO_lt_imp_le_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (predSuccO_boundIn _ _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) ha hb ha'
  simp only [Form.subst, form_subst_or,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    predSuccO_subst (x := 0) (Or.inl (by omega)), predSuccO_subst (x := 1) (Or.inl (by omega)), predSuccO_subst (x := 2) (Or.inl (by omega)),
    predSuccO_subst (x := 906) (Or.inr (by omega)), predSuccO_subst (x := 907) (Or.inr (by omega)), predSuccO_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE (impE hi hca) hcb) hp) hlt

/-- `AddO (omegaPowO μ) b (consO μ b)` whenever `b ≤ omegaPowO μ` (closed proof). -/
theorem addO_omegaPow_of_le_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.imp (LeO (.var 1) (omegaPowO (.var 0))) (AddO (omegaPowO (.var 0)) (.var 1) (consO (.var 0) (.var 1)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI (impI ?_))))
  have hCtx : ∀ f ∈ [LeO (.var 1) (omegaPowO (.var 0)), IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 2 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 2)))
        (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
      · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 2 (AddO (omegaPowO (.var 0)) (.var 1) (consO (.var 0) (.var 1))) :=
    allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 2) hCtx (by omega)) (freshInCtx_of_below (N := 2) hCtx (by omega))
    (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
  · exact addO_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zeroO 800) (termBelow_omegaPowO (termBelow_var (by omega)))
      (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (eqRefl _) (eqSymm assumeHead) (consO_congr (eqRefl _) (eqSymm assumeHead))
      (addO_zero_right (termBelow_var (by omega)) (termBelow_zeroO 800))
  · haveP hGe : .or (.eq (.var 0) (.var 10)) (LtO (.var 10) (.var 0)) := by
      refine orE (weakHead assumeHead) ?_ ?_
      · haveP hLtCC := cmpO_congr (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
          (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl .zero) assumeHead
        exact orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800) hLtCC)
          (orIR assumeHead)
          (botE (negE (ltO_zero_neg (termBelow_var (by omega))) (andER assumeHead)))
      · exact orIL (eqSymm (andEL (consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))))
    exact addO_congr (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
      (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
      (eqRefl _) (eqSymm (andEL assumeHead)) (consO_congr (eqRefl _) (eqSymm (andEL assumeHead)))
      (addO_cons_ge (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hGe
        (addO_zero_left (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))))

theorem addO_omegaPow_of_le {Γ : List Form} {μ b : Term} (hμ : TermBelow 800 μ) (hb : TermBelow 800 b)
    (hrμ : Prov Γ (IsRawE0 μ)) (hrb : Prov Γ (IsRawE0 b)) (hle : Prov Γ (LeO b (omegaPowO μ))) :
    Prov Γ (AddO (omegaPowO μ) b (consO μ b)) := by
  have hi := inst01 (Γ := Γ) addO_omegaPow_of_le_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (addO_boundIn _ _ _)))) hμ hb
  simp only [Form.subst, form_subst_or, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free μ 907 _ (termBelow_not_mem hμ (by omega))] at hi
  exact impE (impE (impE hi hrμ) hrb) hle

theorem omegaPowO_add_lt_right {Γ : List Form} {μ b1 b2 s1 s2 : Term}
    (hμ : TermBelow 800 μ) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hrμ : Prov Γ (IsRawE0 μ)) (hr1 : Prov Γ (IsRawE0 b1)) (hr2 : Prov Γ (IsRawE0 b2))
    (hle1 : Prov Γ (LeO b1 (omegaPowO μ))) (hle2 : Prov Γ (LeO b2 (omegaPowO μ)))
    (hlt : Prov Γ (LtO b1 b2))
    (ha1 : Prov Γ (AddO (omegaPowO μ) b1 s1)) (ha2 : Prov Γ (AddO (omegaPowO μ) b2 s2)) :
    Prov Γ (LtO s1 s2) := by
  have he1 := addO_unique (termBelow_omegaPowO hμ) hb1 hs1 (termBelow_consO hμ hb1) ha1 (addO_omegaPow_of_le hμ hb1 hrμ hr1 hle1)
  have he2 := addO_unique (termBelow_omegaPowO hμ) hb2 hs2 (termBelow_consO hμ hb2) ha2 (addO_omegaPow_of_le hμ hb2 hrμ hr2 hle2)
  exact cmpO_congr (termBelow_consO hμ hb1) (termBelow_consO hμ hb2) (termBelow_zero 800) hs1 hs2 (termBelow_zero 800)
    (eqSymm he1) (eqSymm he2) (eqRefl .zero) (ltO_cons_intro_tail hμ hb1 hb2 hrμ hlt)

theorem omegaPowO_lt_add_pos {Γ : List Form} {μ b s : Term}
    (hμ : TermBelow 800 μ) (hb : TermBelow 800 b) (hs : TermBelow 800 s)
    (hrμ : Prov Γ (IsRawE0 μ)) (hrb : Prov Γ (IsRawE0 b))
    (hnz : Prov Γ (.neg (.eq b zeroO))) (hle : Prov Γ (LeO b (omegaPowO μ)))
    (ha : Prov Γ (AddO (omegaPowO μ) b s)) : Prov Γ (LtO (omegaPowO μ) s) := by
  have hlt0 : Prov Γ (LtO zeroO b) :=
    orE3 (ltO_trichotomy (termBelow_zeroO 800) hb isRawE0_zero hrb)
      assumeHead
      (botE (negE (weakHead hnz) (eqSymm assumeHead)))
      (botE (negE (ltO_zero_neg hb) assumeHead))
  have he := addO_unique (termBelow_omegaPowO hμ) hb hs (termBelow_consO hμ hb) ha (addO_omegaPow_of_le hμ hb hrμ hrb hle)
  exact cmpO_congr (termBelow_omegaPowO hμ) (termBelow_consO hμ hb) (termBelow_zero 800) (termBelow_omegaPowO hμ) hs (termBelow_zero 800)
    (eqRefl _) (eqSymm he) (eqRefl .zero) (ltO_cons_intro_tail hμ (termBelow_zeroO 800) hb hrμ hlt0)

theorem omegaPowO_double_lt {Γ : List Form} {μ d s : Term}
    (hμ : TermBelow 800 μ) (hd : TermBelow 800 d) (hs : TermBelow 800 s)
    (hrμ : Prov Γ (IsRawE0 μ)) (hlt : Prov Γ (LtO μ d))
    (ha : Prov Γ (AddO (omegaPowO μ) (omegaPowO μ) s)) : Prov Γ (LtO s (omegaPowO d)) := by
  have he := addO_unique (termBelow_omegaPowO hμ) (termBelow_omegaPowO hμ) hs (termBelow_consO hμ (termBelow_omegaPowO hμ)) ha
    (addO_omegaPow_of_le hμ (termBelow_omegaPowO hμ) hrμ (isRawE0_omegaPow hμ hrμ) (orIR (eqRefl _)))
  exact cmpO_congr (termBelow_consO hμ (termBelow_omegaPowO hμ)) (termBelow_omegaPowO hd) (termBelow_zero 800) hs (termBelow_omegaPowO hd) (termBelow_zero 800)
    (eqSymm he) (eqRefl _) (eqRefl .zero) (ltO_cons_intro_head hμ (termBelow_omegaPowO hμ) hd (termBelow_zeroO 800) hlt)

theorem isRawE0_cons_inv_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (consO (.var 0) (.var 1))) (.and (IsRawE0 (.var 0)) (IsRawE0 (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
  have hCtx : ∀ f ∈ [IsRawE0 (consO (.var 0) (.var 1))], AllFreeBelow 2 f := by
    intro f hf; have he := List.mem_singleton.mp hf; subst he
    exact allFreeBelow_horn rawE0Body_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
  have hQ : AllFreeBelow 2 (.and (IsRawE0 (.var 0)) (IsRawE0 (.var 1))) :=
    allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
      (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
  refine isRawE0_cases 10 11 (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
    (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 2) hCtx (by omega)) (freshInCtx_of_below (N := 2) hCtx (by omega))
    (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
    (by simp [consO_vars, Term.vars]) (by simp [consO_vars, Term.vars]) assumeHead
    (botE (negE (consO_ne_zero (.var 0) (.var 1)) assumeHead)) ?_
  haveP hp := consO_inj (andEL assumeHead)
  exact andI
    (isRawE0_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andEL hp)) (andEL (andER assumeHead)))
    (isRawE0_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andER hp)) (andER (andER assumeHead)))

theorem isRawE0_cons_inv {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r)
    (h : Prov Γ (IsRawE0 (consO e r))) : Prov Γ (.and (IsRawE0 e) (IsRawE0 r)) := by
  have hi := inst01 (Γ := Γ) isRawE0_cons_inv_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_and (isRawE0_boundIn _) (isRawE0_boundIn _))) he hr
  simp only [Form.subst, form_subst_and, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact impE hi h

theorem addO_one_lt_right_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (AddO (.var 0) oneO (.var 1)) (LtO (.var 0) (.var 1)))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (.imp (AddO (.var 0) oneO (.var 700)) (LtO (.var 0) (.var 700))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | (h2 | h3)
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h2)
      simp [oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))
    have hCtx : ∀ f ∈ [AddO (.var 0) oneO (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (LtO (.var 0) (.var 700)) :=
      allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 0) (.var 700)).freeVars := fun v hv =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine addO_cases 10 11 12 13 14 (termBelow_var (by omega)) (termBelow_oneO 800) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega)),
       fun f hf => hCtx f hf 14 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)),
       hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars],
       by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_ ?_ ?_
    · exact cmpO_congr (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (andEL assumeHead)) (eqSymm (andER assumeHead)) (eqRefl .zero)
        (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800))
    · exact botE (negE (consO_ne_zero zeroO zeroO) (andEL (andER assumeHead)))
    · haveP hE2 := andEL (consO_inj (andEL (andER assumeHead)))
      exact botE (negE (ltO_zero_neg (termBelow_var (x := 10) (by omega)))
        (cmpO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_zero 800)
          (termBelow_var (x := 10) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
          (eqRefl _) (eqSymm hE2) (eqRefl .zero) (andEL (andER (andER assumeHead)))))
    · haveP hRaw0 := isRawE0_congr (termBelow_var (by omega))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (andEL assumeHead) (weakHead (weakHead assumeHead))
      haveP hInv := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) hRaw0
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead assumeHead))) (termBelow_var (by omega)) hLt
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 700 (.var 14) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))) (termBelow_var (by omega))) hIH
      simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
        cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 700 by omega] at hI1
      haveP hLt11 := impE (impE hI1 (andER hInv)) (andER (andER (andER (andER assumeHead))))
      exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqSymm (andEL assumeHead)) (eqSymm (andEL (andER (andER (andER assumeHead))))) (eqRefl .zero)
        (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL hInv) hLt11)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem ltO_addOneO {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hadd : Prov Γ (AddO a oneO b)) : Prov Γ (LtO a b) := by
  have hi := inst01 (Γ := Γ) addO_one_lt_right_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))) ha hb
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hra) hadd

theorem omegaPowO_add_one_lt {Γ : List Form} {μ d s : Term}
    (hμ : TermBelow 800 μ) (hd : TermBelow 800 d) (hs : TermBelow 800 s)
    (hrμ : Prov Γ (IsRawE0 μ)) (hlt : Prov Γ (LtO μ d))
    (ha : Prov Γ (AddO (omegaPowO μ) oneO s)) : Prov Γ (LtO s (omegaPowO d)) := by
  have hle1 : Prov Γ (LeO oneO (omegaPowO μ)) :=
    orE3 (ltO_trichotomy (termBelow_zeroO 800) hμ isRawE0_zero hrμ)
      (orIL (omegaPowO_lt_omegaPowO (termBelow_zeroO 800) hμ assumeHead))
      (orIR (consO_congr assumeHead (eqRefl zeroO)))
      (botE (negE (ltO_zero_neg hμ) assumeHead))
  have he := addO_unique (termBelow_omegaPowO hμ) (termBelow_oneO 800) hs (termBelow_consO hμ (termBelow_oneO 800)) ha
    (addO_omegaPow_of_le hμ (termBelow_oneO 800) hrμ isRawE0_one hle1)
  exact cmpO_congr (termBelow_consO hμ (termBelow_oneO 800)) (termBelow_omegaPowO hd) (termBelow_zero 800) hs (termBelow_omegaPowO hd) (termBelow_zero 800)
    (eqSymm he) (eqRefl _) (eqRefl .zero) (ltO_cons_intro_head hμ (termBelow_oneO 800) hd (termBelow_zeroO 800) hlt)

/-- Exact characterization of `AddO threeO e`:
    - `e = 0` → `threeO`
    - `e = consO 0 r` → `consO 0 (consO 0 (consO 0 e))`
    - `e = consO (consO e1 e2) r` → `e`. -/
theorem addO_three_zero {Γ : List Form} : Prov Γ (AddO threeO zeroO threeO) :=
  addO_zero_right (termBelow_zeroO 800) (termBelow_twoO 800)

theorem addO_three_finite {Γ : List Form} {r : Term} (hr : TermBelow 800 r) :
    Prov Γ (AddO threeO (consO zeroO r) (consO zeroO (consO zeroO (consO zeroO (consO zeroO r))))) :=
  addO_cons_ge (termBelow_zeroO 800) (termBelow_twoO 800) (termBelow_zeroO 800) hr
    (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) hr)))
    (orIL (eqRefl zeroO))
    (addO_cons_ge (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zeroO 800) hr
      (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) hr))
      (orIL (eqRefl zeroO))
      (addO_cons_ge (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) hr
        (termBelow_consO (termBelow_zeroO 800) hr) (orIL (eqRefl zeroO))
        (addO_zero_left (termBelow_consO (termBelow_zeroO 800) hr))))

theorem addO_three_inf {Γ : List Form} {e1 e2 r : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r) :
    Prov Γ (AddO threeO (consO (consO e1 e2) r) (consO (consO e1 e2) r)) :=
  addO_cons_lt (termBelow_zeroO 800) (termBelow_twoO 800) (termBelow_consO he1 he2) hr
    (cmpO_zero_cons he1 he2)

theorem addO_three_ge_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (AddO threeO (.var 0) (.var 1)) (LeO threeO (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
  have hCtx : ∀ f ∈ [AddO threeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 2 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 2) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 2 (LeO threeO (.var 1)) :=
    allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_threeO 2) (termBelow_var (by omega)) (termBelow_zero 2)))
      (allFreeBelow_eq (termBelow_threeO 2) (termBelow_var (by omega)))
  refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 2) hCtx (by omega)) (freshInCtx_of_below (N := 2) hCtx (by omega))
    (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
  · haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (by omega))
      addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (by omega)) (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead))
    exact orIR hEq
  · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
        (termBelow_var (by omega)) (addO_three_finite (termBelow_var (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact orIL (cmpO_congr (termBelow_threeO 800)
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
        (termBelow_zero 800) (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqRefl _) hEq (eqRefl .zero)
        (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_twoO 800)
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))) isRawE0_zero
          (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_oneO 800)
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))) isRawE0_zero
            (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_zeroO 800)
              (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) isRawE0_zero
              (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_var (by omega)))))))
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega))
        (addO_three_inf (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact orIL (cmpO_congr (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_zero 800) (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_zero 800)
        (eqRefl _) hEq (eqRefl .zero)
        (ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_twoO 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega)))))

theorem addO_three_ge {Γ : List Form} {a b : Term} (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hadd : Prov Γ (AddO threeO a b)) : Prov Γ (LeO threeO b) := by
  have hi := inst01 (Γ := Γ) addO_three_ge_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _)
      (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) ha hb
  simp only [Form.subst, form_subst_or,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi hra) hadd

theorem addO_three_strictMono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.imp (LtO (.var 0) (.var 1)) (.imp (AddO threeO (.var 0) (.var 2))
      (.imp (AddO threeO (.var 1) (.var 3)) (LtO (.var 2) (.var 3))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))
  have hCtx : ∀ f ∈ [AddO threeO (.var 1) (.var 3), AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1),
      IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 4 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 4) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 4) (termBelow_var (by omega)) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 4))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
          · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 4 (LtO (.var 2) (.var 3)) :=
    allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 4))
  -- Split b = .var 1: cannot be 0 (since a < b), so b = consO 10 11
  refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 4) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 4) hCtx (by omega)) (freshInCtx_of_below (N := 4) hCtx (by omega))
    (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
  · exact botE (negE (ltO_zero_neg (termBelow_var (by omega)))
      (cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
        (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zero 800) (eqRefl _) assumeHead (eqRefl .zero) (weakHead (weakHead (weakHead assumeHead)))))
  · -- b = consO 10 11. Split 10 = 0 vs 10 = consO 12 13
    have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 1) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 1) (.var 3), AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1),
        IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · -- b = consO 0 11, so 3 + b = consO 0 (consO 0 (consO 0 (consO 0 11)))
      haveP hB := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq3 := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
        (termBelow_var (by omega)) (addO_three_finite (termBelow_var (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqRefl _) hB (eqRefl _) (weakHead (weakHead assumeHead)))
      have hCtx14 : ∀ f ∈ [Form.eq (.var 10) zeroO,
          Form.and (.eq (.var 1) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
          AddO threeO (.var 1) (.var 3), AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1),
          IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 14 f := by
        intro f hf; rcases List.mem_cons.mp hf with rfl | h1
        · exact allFreeBelow_eq (termBelow_var (by omega)) (termBelow_zeroO 14)
        · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_of_below (N := 14) hCtx14 (by omega)) (allFreeBelow_mono (by omega) hQ)
        (freshInCtx_of_below (N := 14) hCtx14 (by omega)) (freshInCtx_of_below (N := 14) hCtx14 (by omega))
        (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · -- a = 0: 3 + a = threeO < consO 0 (consO 0 (consO 0 (consO 0 11))) = 3 + b
        haveP hEq2 := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (by omega))
          addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (by omega)) (eqRefl _) assumeHead (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        exact cmpO_congr (termBelow_threeO 800)
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
          (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          hEq2 (weakHead hEq3) (eqRefl .zero)
          (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_twoO 800)
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))) isRawE0_zero
            (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_oneO 800)
              (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))) isRawE0_zero
              (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_zeroO 800)
                (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) isRawE0_zero
                (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_var (by omega))))))
      · -- a = consO 14 15 < consO 0 11 -> 14 = 0 ∧ 15 < 11
        haveP hLtAB := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
          (termBelow_zero 800) (andEL assumeHead) (weakHead hB) (eqRefl .zero) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega)) hLtAB)
          (botE (negE (ltO_zero_neg (termBelow_var (by omega))) assumeHead)) ?_
        haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
        haveP hEq2 := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
          (termBelow_var (by omega)) (addO_three_finite (termBelow_var (by omega)))
          (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) (termBelow_var (by omega))
            (eqRefl _) hA (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact cmpO_congr
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
          (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          hEq2 (weakHead (weakHead hEq3)) (eqRefl .zero)
          (ltO_cons_intro_tail (termBelow_zeroO 800)
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))))
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))) isRawE0_zero
            (ltO_cons_intro_tail (termBelow_zeroO 800)
              (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))
              (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))) isRawE0_zero
              (ltO_cons_intro_tail (termBelow_zeroO 800)
                (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
                (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) isRawE0_zero
                (ltO_cons_intro_tail (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega)) isRawE0_zero (andER assumeHead)))))
    · -- b = consO (consO 12 13) 11, so 3 + b = b! Split a = 0 vs a = consO 14 15 (and 14 = 0 vs consO 16 17)
      haveP hB := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq3 := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
        (termBelow_var (by omega))
        (addO_three_inf (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (eqRefl _) hB (eqRefl _) (weakHead (weakHead assumeHead)))
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 10) (consO (.var 12) (.var 13))) (.and (IsRawE0 (.var 12)) (IsRawE0 (.var 13))),
          Form.and (.eq (.var 1) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
          AddO threeO (.var 1) (.var 3), AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1),
          IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 14 f := by
        intro f hf; rcases List.mem_cons.mp hf with rfl | h1
        · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
            (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
        · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy => freshInCtx_of_below (N := 14) hCtx14 (by omega)) (allFreeBelow_mono (by omega) hQ)
        (freshInCtx_of_below (N := 14) hCtx14 (by omega)) (freshInCtx_of_below (N := 14) hCtx14 (by omega))
        (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · haveP hEq2 := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (by omega))
          addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (by omega)) (eqRefl _) assumeHead (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        exact cmpO_congr (termBelow_threeO 800)
          (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
          (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          hEq2 (weakHead hEq3) (eqRefl .zero)
          (ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_twoO 800)
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
            (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega))))
      · have hCtx16 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 14) (.var 15))) (.and (IsRawE0 (.var 14)) (IsRawE0 (.var 15))),
            Form.and (.eq (.var 10) (consO (.var 12) (.var 13))) (.and (IsRawE0 (.var 12)) (IsRawE0 (.var 13))),
            Form.and (.eq (.var 1) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
            AddO threeO (.var 1) (.var 3), AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1),
            IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 16 f := by
          intro f hf; rcases List.mem_cons.mp hf with rfl | h1
          · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
              (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
          · exact allFreeBelow_mono (by omega) (hCtx14 f h1)
        refine isRawE0_cases 16 17 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
          (fun y hy => freshInCtx_of_below (N := 16) hCtx16 (by omega)) (allFreeBelow_mono (by omega) hQ)
          (freshInCtx_of_below (N := 16) hCtx16 (by omega)) (freshInCtx_of_below (N := 16) hCtx16 (by omega))
          (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
          (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
        · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
          haveP hEq2 := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
            (termBelow_var (by omega)) (addO_three_finite (termBelow_var (by omega)))
            (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))) (termBelow_var (by omega))
              (eqRefl _) hA (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          exact cmpO_congr
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega))))))
            (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
            (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            hEq2 (weakHead (weakHead hEq3)) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_zeroO 800)
              (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (by omega)))))
              (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
              (termBelow_var (by omega)) (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega))))
        · -- Both a and b have exponent ≥ 1, so 3 + a = a and 3 + b = b!
          haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
          haveP hEq2 := addO_unique (termBelow_threeO 800)
            (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
            (termBelow_var (by omega))
            (addO_three_inf (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
            (addO_congr (termBelow_threeO 800) (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
              (termBelow_var (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          exact cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqTrans hA hEq2) (eqTrans (weakHead (weakHead hB)) (weakHead (weakHead hEq3))) (eqRefl .zero)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))

theorem addO_three_strictMono {Γ : List Form} {a b a' b' : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (ha' : TermBelow 800 a') (hb' : TermBelow 800 b')
    (hra : Prov Γ (IsRawE0 a)) (hrb : Prov Γ (IsRawE0 b)) (hlt : Prov Γ (LtO a b))
    (h1 : Prov Γ (AddO threeO a a')) (h2 : Prov Γ (AddO threeO b b')) : Prov Γ (LtO a' b') := by
  have hi := inst0123 (Γ := Γ) addO_three_strictMono_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))) ha hb ha' hb'
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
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
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a' 909 _ (termBelow_not_mem ha' (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hra) hrb) hlt) h1) h2

/-! ## 2. `RunLeO`, `NormLeO`, and Norm-Dominance (`mc_dominance`) -/

/-- `RunLeO e a k`: the leading run of exponent `e` in `a` has length `≤ k`. -/
def runLeBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (pair3T (.var hv0) zeroO (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
         (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (consO (.var hv1) (.var hv2)) (.var hv3))))
               (.pure (.neg (.eq (.var hv1) (.var hv0)))))))))
       (.ex hv0 (.ex hv1 (.ex hv2
         (.and (.pure (.eq (.var hornV) (pair3T (.var hv0) (consO (.var hv0) (.var hv1)) (.succ (.var hv2)))))
               (.req (pair3T (.var hv0) (.var hv1) (.var hv2))))))))

theorem runLeBody_valid : runLeBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_var (Or.inr (by simp))) valid_term_zero (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨⟨by omega, by omega, by simp, by omega, by omega, by simp,
           by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp)))),
    valid_pure_neg (valid_pure_eq (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_succ (valid_term_var (Or.inr (by simp))))),
    valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))
      (valid_term_var (Or.inr (by simp)))⟩

def RunLeO (e a k : Term) : Form := hornDerivable runLeBody (pair3T e a k)

theorem runLeO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (e a k s : Term) :
    (RunLeO e a k).subst x s = RunLeO (e.subst x s) (a.subst x s) (k.subst x s) := by
  rw [RunLeO, hornDerivable_subst runLeBody_valid _ hx s, pair3T_subst]; rfl

theorem runLeO_boundIn (e a k : Term) : AllBoundIn 800 906 (RunLeO e a k) :=
  hornDerivable_boundIn runLeBody_valid _

theorem runLe_eval_subst (t : Term) :
    (runLeBody.eval (hornDerivable runLeBody)).subst hornV t =
      .or (.ex hv0 (.ex hv1 (.eq t (pair3T (.var hv0) zeroO (.var hv1)))))
      (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
             (.and (.eq t (pair3T (.var hv0) (consO (.var hv1) (.var hv2)) (.var hv3)))
                   (.neg (.eq (.var hv1) (.var hv0))))))))
           (.ex hv0 (.ex hv1 (.ex hv2
             (.and (.eq t (pair3T (.var hv0) (consO (.var hv0) (.var hv1)) (.succ (.var hv2))))
                   (RunLeO (.var hv0) (.var hv1) (.var hv2))))))) := by
  simp only [runLeBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  rfl

theorem runLeO_congr {Γ : List Form} {e1 a1 k1 e2 a2 k2 : Term}
    (he1 : TermBelow 800 e1) (ha1 : TermBelow 800 a1) (hk1 : TermBelow 800 k1)
    (he2 : TermBelow 800 e2) (ha2 : TermBelow 800 a2) (hk2 : TermBelow 800 k2)
    (he : Prov Γ (.eq e1 e2)) (ha : Prov Γ (.eq a1 a2)) (hk : Prov Γ (.eq k1 k2))
    (h : Prov Γ (RunLeO e1 a1 k1)) : Prov Γ (RunLeO e2 a2 k2) :=
  hornDerivable_congr runLeBody_valid (termBelow_pair3T he1 ha1 hk1) (termBelow_pair3T he2 ha2 hk2)
    (pair3_congr he ha hk) h

theorem runLeO_zero {Γ : List Form} {e k : Term} (he : TermBelow 800 e) (hk : TermBelow 800 k) :
    Prov Γ (RunLeO e zeroO k) := by
  refine horn_intro runLeBody_valid (termBelow_pair3T he (termBelow_zeroO 800) hk) ?_
  rw [runLe_eval_subst]
  refine orIL (exI hv0 e _ (Or.inr ⟨termBelow_not_mem he (by omega), trivial⟩) ?_)
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    show hv1 ≠ hv0 by omega, term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega))]
  refine exI hv1 k _ trivial ?_
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega))]
  exact eqRefl _

theorem runLeO_cons_ne {Γ : List Form} {e e2 r k : Term}
    (he : TermBelow 800 e) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r) (hk : TermBelow 800 k)
    (hne : Prov Γ (.neg (.eq e2 e))) : Prov Γ (RunLeO e (consO e2 r) k) := by
  refine horn_intro runLeBody_valid (termBelow_pair3T he (termBelow_consO he2 hr) hk) ?_
  rw [runLe_eval_subst]
  refine orIR (orIL ?_)
  refine exI hv0 e _ (Or.inr ⟨termBelow_not_mem he (by omega), Or.inr ⟨termBelow_not_mem he (by omega),
    Or.inr ⟨termBelow_not_mem he (by omega), ⟨trivial, trivial⟩⟩⟩⟩) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e2 hv0 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r hv0 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega))]
  refine exI hv1 e2 _ (Or.inr ⟨termBelow_not_mem he2 (by omega), Or.inr ⟨termBelow_not_mem he2 (by omega), ⟨trivial, trivial⟩⟩⟩) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e2 hv1 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r hv1 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega))]
  refine exI hv2 r _ (Or.inr ⟨termBelow_not_mem hr (by omega), ⟨trivial, trivial⟩⟩) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free e hv2 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e2 hv2 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r hv2 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv2 _ (termBelow_not_mem hk (by omega))]
  refine exI hv3 k _ ⟨trivial, trivial⟩ ?_
  simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv3 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e2 hv3 _ (termBelow_not_mem he2 (by omega)),
    term_subst_of_not_free r hv3 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv3 _ (termBelow_not_mem hk (by omega))]
  exact andI (eqRefl _) hne

theorem runLeO_cons_eq {Γ : List Form} {e r k : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hk : TermBelow 800 k)
    (h : Prov Γ (RunLeO e r k)) : Prov Γ (RunLeO e (consO e r) (.succ k)) := by
  refine horn_intro runLeBody_valid (termBelow_pair3T he (termBelow_consO he hr) (termBelow_succ hk)) ?_
  rw [runLe_eval_subst]
  refine orIR (orIR ?_)
  have hB : ∀ a b c, AllBoundIn 800 906 (.and (.eq (pair3T e (consO e r) (.succ k)) (pair3T a (consO a b) (.succ c))) (RunLeO a b c)) :=
    fun _ _ _ => allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)
  refine exI hv0 e _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _))) he) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, pair3T_subst, consO_subst, runLeO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv0 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega))]
  refine exI hv1 r _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB _ _ _)) hr) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, pair3T_subst, consO_subst,
    runLeO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv1 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega))]
  refine exI hv2 k _ (safe_of_boundIn_below (hB _ _ _) hk) ?_
  simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst, runLeO_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv2 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv2 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free k hv2 _ (termBelow_not_mem hk (by omega))]
  exact andI (eqRefl _) h

/-- Inversion on `RunLeO e (consO e r) k`: forces `∃ k', k = S k' ∧ RunLeO e r k'`. -/
theorem runLeO_cons_eq_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2))
      (.ex hv0 (.and (.eq (.var 2) (.succ (.var hv0))) (RunLeO (.var 0) (.var 1) (.var hv0)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  haveP h1 := horn_elim runLeBody_valid
    (termBelow_pair3T (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega)))
    assumeHead
  rw [runLe_eval_subst] at h1
  have hQnf : ∀ y, 800 ≤ y ∧ y < 808 → y ∉ (Form.ex hv0 (.and (.eq (.var 2) (.succ (.var hv0))) (RunLeO (.var 0) (.var 1) (.var hv0)))).freeVars := by
    intro y hy
    by_cases hy0 : y = hv0
    · subst hy0; exact not_mem_freeVars_ex_self _ _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
  have hCnf : ∀ y, 800 ≤ y → FreshInCtx y [RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2)] := fun y hy =>
    freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)) (freshInCtx_nil _)
  refine orE3 h1 ?_ ?_ ?_
  · refine exE2 hv0 hv1 (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hCnf hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hCnf hv1 (by omega)))
      (hQnf hv0 (by omega)) (hQnf hv1 (by omega)) assumeHead ?_
    exact botE (negE (consO_ne_zero (.var 0) (.var 1)) (andER (andEL (pair3_inj assumeHead))))
  · refine exE4 hv0 hv1 hv2 hv3
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hCnf hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hCnf hv1 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hCnf hv2 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (hCnf hv3 (by omega)))
      (hQnf hv0 (by omega)) (hQnf hv1 (by omega)) (hQnf hv2 (by omega)) (hQnf hv3 (by omega)) assumeHead ?_
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hEqE := eqTrans (eqSymm (andEL (consO_inj (andER (andEL hp))))) (andEL (andEL hp))
    exact botE (negE (andER assumeHead) hEqE)
  · refine exE3_as hv0 hv1 hv2 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) ⟨by omega, by omega, by omega⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hCnf hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hCnf hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hCnf hv2 (by omega))⟩
      ⟨hQnf hv0 (by omega), hQnf hv1 (by omega), hQnf hv2 (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars])
          (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))))))))) (freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) (freshInCtx_nil _)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars])
          (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))))))))) (freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) (freshInCtx_nil _)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars])
          (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))))))))) (freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) (freshInCtx_nil _))⟩
      ⟨not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars])))),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars])))),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))))⟩
      ⟨not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars])),
       not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars])),
       not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, consO_vars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))⟩ ?_
    simp only [form_subst_and, Form.subst, pair3T_subst, consO_subst,
      runLeO_subst (x := hv0) (Or.inl (by omega)), runLeO_subst (x := hv1) (Or.inl (by omega)), runLeO_subst (x := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega,
      show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hc := consO_inj (andER (andEL hp))
    haveP hR := runLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm (andEL (andEL hp))) (eqSymm (andER hc)) (eqRefl _) (andER assumeHead)
    refine exI hv0 (.var 12) _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (termBelow_var (by omega))) ?_
    simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega]
    exact andI (andER hp) hR

theorem runLeO_cons_eq_inv {Γ : List Form} {e r k : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hk : TermBelow 800 k)
    (h : Prov Γ (RunLeO e (consO e r) k)) :
    Prov Γ (.ex hv0 (.and (.eq k (.succ (.var hv0))) (RunLeO e r (.var hv0)))) := by
  have hi := inst012 (Γ := Γ) runLeO_cons_eq_inv_closed
    (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _))))
    he hr hk
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    consO_subst,
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)), runLeO_subst (x := 2) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)), runLeO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 908 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi h

theorem runLeO_cons_eq_succ_inv {Γ : List Form} {e r k : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hk : TermBelow 800 k)
    (h : Prov Γ (RunLeO e (consO e r) (.succ k))) : Prov Γ (RunLeO e r k) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (RunLeO (.var 0) (consO (.var 0) (.var 1)) (.succ (.var 2)))
      (RunLeO (.var 0) (.var 1) (.var 2)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    haveP hEx := runLeO_cons_eq_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) assumeHead
    refine exE_as hv0 10 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (by omega)
      (freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) (freshInCtx_nil _))
      (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))
      (freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) (freshInCtx_nil _))
      (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))
      (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
    simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega]
    exact runLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqRefl _) (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (andER assumeHead)
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)) he hr hk
  simp only [Form.subst, consO_subst,
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)), runLeO_subst (x := 2) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)), runLeO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 908 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi h

theorem runLeO_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 0)) (.imp (.le (.var 2) (.var 3))
      (.imp (RunLeO (.var 1) (.var 0) (.var 2)) (RunLeO (.var 1) (.var 0) (.var 3))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (IsRawE0 (.var 0)) (.imp (.le (.var 701) (.var 702))
    (.imp (RunLeO (.var 700) (.var 0) (.var 701)) (RunLeO (.var 700) (.var 0) (.var 702)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with ⟨⟨h1 | ((h2 | h3) | (h4 | h5)), hne2⟩, hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · omega
    · omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h4); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h5); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [RunLeO (.var 700) (.var 0) (.var 701), .le (.var 701) (.var 702), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp [Form.le, Form.freeVars, Term.vars]; omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (RunLeO (.var 700) (.var 0) (.var 702)) :=
      allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (RunLeO (.var 700) (.var 0) (.var 702)).freeVars := fun v hv =>
      hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead)) ?_ ?_
    · exact runLeO_congr (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqRefl _) (eqSymm assumeHead) (eqRefl _) (runLeO_zero (termBelow_var (by omega)) (termBelow_var (by omega)))
    · refine orE (em (.eq (.var 10) (.var 700))) ?_ ?_
      · haveP hR1 := runLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
          (weakHead (weakHead assumeHead))
        haveP hEx := runLeO_cons_eq_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hR1
        have hCtx12 : ∀ f ∈ [Form.eq (.var 10) (.var 700),
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
            RunLeO (.var 700) (.var 0) (.var 701), .le (.var 701) (.var 702), IsRawE0 (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                  (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)))
            · exact hCtx f h2 v (by omega)
        refine exE_as hv0 12 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (by omega)
          (fun f hf => hCtx12 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
          (fun f hf => hCtx12 f hf 12 (Or.inl (by omega))) (hQnf 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
        simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
        -- 701 = S 12 ≤ 702 -> 702 = S 13 with 12 ≤ 13
        haveP hPos : .lt .zero (.var 702) := ltLeTransCtx (zeroLtSucc (.var 12))
          (leRwL (.var 702) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        refine casesNat 13 (.var 702) (by simp [Term.vars])
          (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars])))
            (fun f hf => hCtx12 f hf 13 (Or.inl (by omega))))
          (hQnf 13 (Or.inl (by omega)))
          (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (weakHead hPos)))) ?_
        haveP hLe12_13 : .le (.var 12) (.var 13) :=
          succLtCancel (leRwR (.succ (.var 12)) assumeHead (leRwL (.var 702) (andEL (weakHead assumeHead))
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (termBelow_var (by omega)) hLt
        simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
            (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (by omega))) (allE_self 700 _ hIH)
        simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
        haveP hI2 := allE 702 (.var 13) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
          (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))) (termBelow_var (by omega))) hI1
        simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega] at hI2
        haveP hR13 := impE (impE (impE hI2 (andER (andER (weakHead (weakHead (weakHead assumeHead)))))) hLe12_13) (andER (weakHead assumeHead))
        exact runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqRefl _) (eqTrans (consO_congr (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))))
          (eqSymm assumeHead) (runLeO_cons_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hR13)
      · exact runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
    (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))) (termBelow_var (by omega))) h2
  simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem runLeO_mono {Γ : List Form} {a e k1 k2 : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hk1 : TermBelow 800 k1) (hk2 : TermBelow 800 k2)
    (hra : Prov Γ (IsRawE0 a)) (hle : Prov Γ (.le k1 k2)) (hr : Prov Γ (RunLeO e a k1)) :
    Prov Γ (RunLeO e a k2) := by
  have hi := inst0123 (Γ := Γ) runLeO_mono_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (runLeO_boundIn _ _ _)))) ha he hk1 hk2
  simp only [Form.subst, subst_le,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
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
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k1 909 _ (termBelow_not_mem hk1 (by omega))] at hi
  exact impE (impE (impE hi hra) hle) hr

/-- `NormLeO a m`: the Cantor-normal-form coefficient norm of `a` is `≤ m`. -/
def normLeBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pairT zeroO (.var hv0)))))
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (.pure (.eq (.var hornV) (pairT (consO (.var hv0) (.var hv1)) (.var hv2))))
        (.and (.pure (RunLeO (.var hv0) (consO (.var hv0) (.var hv1)) (.var hv2)))
        (.and (.req (pairT (.var hv0) (.var hv2)))
              (.req (pairT (.var hv1) (.var hv2)))))))))

theorem normLeBody_valid : normLeBody.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair valid_term_zero (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp)))),
    valid_pure_horn runLeBody_valid
      (valid_term_pair3 (valid_term_var (Or.inr (by simp)))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp)))),
    valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))),
    valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def NormLeO (a m : Term) : Form := hornDerivable normLeBody (pairT a m)

theorem normLeO_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a m s : Term) :
    (NormLeO a m).subst x s = NormLeO (a.subst x s) (m.subst x s) := by
  rw [NormLeO, hornDerivable_subst normLeBody_valid _ hx s, Code.pairT_subst]; rfl

theorem normLeO_boundIn (a m : Term) : AllBoundIn 800 906 (NormLeO a m) :=
  hornDerivable_boundIn normLeBody_valid _

theorem normLe_eval_subst (t : Term) :
    (normLeBody.eval (hornDerivable normLeBody)).subst hornV t =
      .or (.ex hv0 (.eq t (pairT zeroO (.var hv0))))
          (.ex hv0 (.ex hv1 (.ex hv2
            (.and (.eq t (pairT (consO (.var hv0) (.var hv1)) (.var hv2)))
            (.and (RunLeO (.var hv0) (consO (.var hv0) (.var hv1)) (.var hv2))
            (.and (NormLeO (.var hv0) (.var hv2))
                  (NormLeO (.var hv1) (.var hv2)))))))) := by
  simp only [normLeBody, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), Form.subst, Code.pairT_subst, consO_subst,
    runLeO_subst (x := hornV) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
  rfl

theorem normLeO_congr {Γ : List Form} {a1 m1 a2 m2 : Term}
    (ha1 : TermBelow 800 a1) (hm1 : TermBelow 800 m1) (ha2 : TermBelow 800 a2) (hm2 : TermBelow 800 m2)
    (ha : Prov Γ (.eq a1 a2)) (hm : Prov Γ (.eq m1 m2))
    (h : Prov Γ (NormLeO a1 m1)) : Prov Γ (NormLeO a2 m2) :=
  hornDerivable_congr normLeBody_valid (termBelow_pairT ha1 hm1) (termBelow_pairT ha2 hm2) (pair_congr ha hm) h

theorem normLeO_zero {Γ : List Form} {m : Term} (hm : TermBelow 800 m) : Prov Γ (NormLeO zeroO m) := by
  refine horn_intro normLeBody_valid (termBelow_pairT (termBelow_zeroO 800) hm) ?_
  rw [normLe_eval_subst]
  refine orIL (exI hv0 m _ trivial ?_)
  simp only [Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free m hv0 _ (termBelow_not_mem hm (by omega))]
  exact eqRefl _

theorem normLeO_cons {Γ : List Form} {e r m : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hm : TermBelow 800 m)
    (hrun : Prov Γ (RunLeO e (consO e r) m)) (hne : Prov Γ (NormLeO e m)) (hnr : Prov Γ (NormLeO r m)) :
    Prov Γ (NormLeO (consO e r) m) := by
  refine horn_intro normLeBody_valid (termBelow_pairT (termBelow_consO he hr) hm) ?_
  rw [normLe_eval_subst]
  refine orIR ?_
  have hB : ∀ a b c, AllBoundIn 800 906 (.and (.eq (pairT (consO e r) m) (pairT (consO a b) c))
      (.and (RunLeO a (consO a b) c) (.and (NormLeO a c) (NormLeO b c)))) := fun _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (allBoundIn_and (normLeO_boundIn _ _) (normLeO_boundIn _ _)))
  refine exI hv0 e _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _))) he) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    runLeO_subst (x := hv0) (Or.inl (by omega)), normLeO_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega,
    term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv0 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free m hv0 _ (termBelow_not_mem hm (by omega))]
  refine exI hv1 r _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB _ _ _)) hr) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    runLeO_subst (x := hv1) (Or.inl (by omega)), normLeO_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega,
    term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv1 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free m hv1 _ (termBelow_not_mem hm (by omega))]
  refine exI hv2 m _ (safe_of_boundIn_below (hB _ _ _) hm) ?_
  simp only [form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    runLeO_subst (x := hv2) (Or.inl (by omega)), normLeO_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv2 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv2 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free m hv2 _ (termBelow_not_mem hm (by omega))]
  exact andI (eqRefl _) (andI hrun (andI hne hnr))

theorem normLeO_cons_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (NormLeO (consO (.var 0) (.var 1)) (.var 2))
      (.and (RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2))
      (.and (NormLeO (.var 0) (.var 2)) (NormLeO (.var 1) (.var 2)))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
  haveP h1 := horn_elim normLeBody_valid (termBelow_pairT (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))) assumeHead
  rw [normLe_eval_subst] at h1
  have hQnf : ∀ y, (3 ≤ y ∧ y < 800) ∨ 800 ≤ y → y ∉ (Form.and (RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2))
      (.and (NormLeO (.var 0) (.var 2)) (NormLeO (.var 1) (.var 2)))).freeVars := fun y hy =>
    not_mem_freeVars_and (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
      (not_mem_freeVars_and (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega))
        (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)))
  have hCnf : ∀ y, (3 ≤ y ∧ y < 800) ∨ 800 ≤ y → FreshInCtx y [NormLeO (consO (.var 0) (.var 1)) (.var 2)] := fun y hy =>
    freshInCtx_cons (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega)) (freshInCtx_nil _)
  refine orE h1 ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hCnf hv0 (Or.inr (by omega))))
      (hQnf hv0 (Or.inr (by omega))) assumeHead ?_
    exact botE (negE (consO_ne_zero (.var 0) (.var 1)) (andEL (pair_inj assumeHead)))
  · have hPnf : ∀ v, 3 ≤ v ∧ v < 800 →
        v ∉ (Form.and (.eq (pairT (consO (.var 0) (.var 1)) (.var 2)) (pairT (consO (.var hv0) (.var hv1)) (.var hv2)))
          (.and (RunLeO (.var hv0) (consO (.var hv0) (.var hv1)) (.var hv2))
          (.and (NormLeO (.var hv0) (.var hv2)) (NormLeO (.var hv1) (.var hv2))))).freeVars := fun v hv =>
      not_mem_freeVars_and (by simp [Form.freeVars, pairT_vars, consO_vars, Term.vars]; omega)
        (not_mem_freeVars_and (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
          (not_mem_freeVars_and (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega))))
    refine exE3_as hv0 hv1 hv2 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (allBoundIn_and (normLeO_boundIn _ _) (normLeO_boundIn _ _))))
      ⟨by omega, by omega, by omega⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hCnf hv0 (Or.inr (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hCnf hv1 (Or.inr (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hCnf hv2 (Or.inr (by omega)))⟩
      ⟨hQnf hv0 (Or.inr (by omega)), hQnf hv1 (Or.inr (by omega)), hQnf hv2 (Or.inr (by omega))⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf 10 (by omega)))))))) (hCnf 10 (Or.inl (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf 11 (by omega)))))))) (hCnf 11 (Or.inl (by omega))),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf 12 (by omega)))))))) (hCnf 12 (Or.inl (by omega)))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨hPnf 10 (by omega), hPnf 11 (by omega), hPnf 12 (by omega)⟩ ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
      runLeO_subst (x := hv0) (Or.inl (by omega)), runLeO_subst (x := hv1) (Or.inl (by omega)), runLeO_subst (x := hv2) (Or.inl (by omega)),
      normLeO_subst (x := hv0) (Or.inl (by omega)), normLeO_subst (x := hv1) (Or.inl (by omega)), normLeO_subst (x := hv2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
      show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega,
      show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega,
      show (0 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
    haveP hp := pair_inj (andEL assumeHead)
    haveP hc := consO_inj (andEL hp)
    exact andI
      (runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (eqSymm (andEL hc)) (eqSymm (andEL hp)) (eqSymm (andER hp)) (andEL (andER assumeHead)))
      (andI
        (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqSymm (andEL hc)) (eqSymm (andER hp)) (andEL (andER (andER assumeHead))))
        (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqSymm (andER hc)) (eqSymm (andER hp)) (andER (andER (andER assumeHead)))))

theorem normLeO_cons_inv {Γ : List Form} {e r m : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (hm : TermBelow 800 m)
    (h : Prov Γ (NormLeO (consO e r) m)) :
    Prov Γ (.and (RunLeO e (consO e r) m) (.and (NormLeO e m) (NormLeO r m))) := by
  have hi := inst012 (Γ := Γ) normLeO_cons_inv_closed
    (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (allBoundIn_and (normLeO_boundIn _ _) (normLeO_boundIn _ _))))
    he hr hm
  simp only [Form.subst, form_subst_and, consO_subst,
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)), runLeO_subst (x := 2) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)), runLeO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 908 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi h

theorem normLeO_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (.le (.var 1) (.var 2))
      (.imp (NormLeO (.var 0) (.var 1)) (NormLeO (.var 0) (.var 2)))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsRawE0 (.var 0)) (.imp (.le (.var 700) (.var 701))
    (.imp (NormLeO (.var 0) (.var 700)) (NormLeO (.var 0) (.var 701))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (normLeO_boundIn _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with ⟨h1 | ((h2 | h3) | (h4 | h5)), hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · omega
    · omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h4); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h5); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [NormLeO (.var 0) (.var 700), .le (.var 700) (.var 701), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp [Form.le, Form.freeVars, Term.vars]; omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (NormLeO (.var 0) (.var 701)) :=
      allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (NormLeO (.var 0) (.var 701)).freeVars := fun v hv =>
      hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead)) ?_ ?_
    · exact normLeO_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqSymm assumeHead) (eqRefl _) (normLeO_zero (termBelow_var (by omega)))
    · haveP hN := normLeO_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (andEL assumeHead) (eqRefl _) (weakHead assumeHead))
      haveP hRun := runLeO_mono (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (isRawE0_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (andEL (andER assumeHead)) (andER (andER assumeHead)))
        (weakHead (weakHead assumeHead)) (andEL hN)
      haveP hLt10 := ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (.var 11))
      haveP hIH10 := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (by omega)) hLt10
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH10
      haveP hN10 := impE (impE (impE (allE_self 701 _ (allE_self 700 _ hIH10)) (andEL (andER assumeHead)))
        (weakHead (weakHead assumeHead))) (andEL (andER hN))
      haveP hLt11 := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH11 := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (by omega)) hLt11
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH11
      haveP hN11 := impE (impE (impE (allE_self 701 _ (allE_self 700 _ hIH11)) (andER (andER assumeHead)))
        (weakHead (weakHead assumeHead))) (andER (andER hN))
      exact normLeO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andEL assumeHead)) (eqRefl _)
        (normLeO_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hRun hN10 hN11)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (normLeO_boundIn _ _)))))) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
    (allBoundIn_imp (normLeO_boundIn _ _) (normLeO_boundIn _ _)))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem normLeO_mono {Γ : List Form} {a m1 m2 : Term}
    (ha : TermBelow 800 a) (hm1 : TermBelow 800 m1) (hm2 : TermBelow 800 m2)
    (hra : Prov Γ (IsRawE0 a)) (hle : Prov Γ (.le m1 m2)) (hn : Prov Γ (NormLeO a m1)) :
    Prov Γ (NormLeO a m2) := by
  have hi := inst012 (Γ := Γ) normLeO_mono_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (normLeO_boundIn _ _)))) ha hm1 hm2
  simp only [Form.subst, subst_le,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free m1 908 _ (termBelow_not_mem hm1 (by omega))] at hi
  exact impE (impE (impE hi hra) hle) hn

/-- Every `IsRawE0 a` satisfies `RunLeO e a a` and `NormLeO a a`. -/
theorem runLeO_self_closed : Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (RunLeO (.var 1) (.var 0) (.var 0))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (RunLeO (.var 700) (.var 0) (.var 0)))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (runLeO_boundIn _ _ _)))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h2); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)
    have hCtx : ∀ f ∈ [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
      · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (RunLeO (.var 700) (.var 0) (.var 0)) :=
      allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (RunLeO (.var 700) (.var 0) (.var 0)).freeVars := fun v hv =>
      hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
      (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
    · exact runLeO_congr (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (eqRefl _) (eqSymm assumeHead) (eqRefl _) (runLeO_zero (termBelow_var (by omega)) (termBelow_var (by omega)))
    · refine orE (em (.eq (.var 10) (.var 700))) ?_ ?_
      · haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead assumeHead))) (termBelow_var (by omega)) hLt
        simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega] at hIH
        haveP hR11 := impE (allE_self 700 _ hIH) (andER (andER (weakHead assumeHead)))
        haveP hR1 := runLeO_cons_eq (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hR11
        haveP hR2 := runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
          (eqRefl _) (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead)))) (eqRefl _) hR1
        exact runLeO_mono (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
          (weakHead (weakHead assumeHead)) (succLeOfLt hLt) hR2
      · exact runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _) (runLeO_boundIn _ _ _)) (termBelow_var (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem runLeO_self {Γ : List Form} {a e : Term} (ha : TermBelow 800 a) (he : TermBelow 800 e)
    (hra : Prov Γ (IsRawE0 a)) : Prov Γ (RunLeO e a a) := by
  have hi := inst01 (Γ := Γ) runLeO_self_closed (allBoundIn_imp (isRawE0_boundIn _) (runLeO_boundIn _ _ _)) ha he
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega))] at hi
  exact impE hi hra

theorem normLeO_self_closed : Derives (.all 0 (.imp (IsRawE0 (.var 0)) (NormLeO (.var 0) (.var 0)))) := by
  let F := Form.imp (IsRawE0 (.var 0)) (NormLeO (.var 0) (.var 0))
  have hBF : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (normLeO_boundIn _ _))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
    (allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  have hCtx : ∀ f ∈ [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 1 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
    · have he := List.mem_singleton.mp h1; subst he; exact hIHLow
  have hQ1 : AllFreeBelow 1 (NormLeO (.var 0) (.var 0)) :=
    allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
  refine isRawE0_cases 10 11 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 1) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ1)
    (freshInCtx_of_below (N := 1) hCtx (by omega)) (freshInCtx_of_below (N := 1) hCtx (by omega))
    (allFreeBelow_not_mem (N := 1) hQ1 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
  · exact normLeO_congr (termBelow_zeroO 800) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (eqSymm assumeHead) (eqRefl _) (normLeO_zero (termBelow_var (by omega)))
  · haveP hLt10 := ltRwR (.var 10) (eqSymm (andEL assumeHead)) (consO_head_lt (.var 10) (.var 11))
    haveP hLt11 := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
    haveP hIH10 := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt10
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hIH10
    haveP hN10 := normLeO_mono (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (andEL (andER assumeHead)) (leOfLt hLt10) (impE hIH10 (andEL (andER assumeHead)))
    haveP hIH11 := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead)) (termBelow_var (by omega)) hLt11
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hIH11
    haveP hN11 := normLeO_mono (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      (andER (andER assumeHead)) (leOfLt hLt11) (impE hIH11 (andER (andER assumeHead)))
    haveP hRun := runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 0) (by omega))
      (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 0) (by omega))
      (eqRefl _) (andEL assumeHead) (eqRefl _) (runLeO_self (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (weakHead assumeHead))
    exact normLeO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (eqSymm (andEL assumeHead)) (eqRefl _)
      (normLeO_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hRun hN10 hN11)

theorem normLeO_self {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (hra : Prov Γ (IsRawE0 a)) :
    Prov Γ (NormLeO a a) := by
  have hi := inst0 (Γ := Γ) normLeO_self_closed (allBoundIn_imp (isRawE0_boundIn _) (normLeO_boundIn _ _)) ha
  simp only [Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact impE hi hra

theorem normLeO_omegaPow {Γ : List Form} {e m : Term} (he : TermBelow 800 e) (hm : TermBelow 800 m)
    (h1m : Prov Γ (.le (.succ .zero) m)) (hne : Prov Γ (NormLeO e m)) : Prov Γ (NormLeO (omegaPowO e) m) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (.le (.succ .zero) (.var 1)) (.imp (NormLeO (.var 0) (.var 1))
      (NormLeO (omegaPowO (.var 0)) (.var 1)))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
    refine casesNat 10 (.var 1) (by simp [Term.vars])
      (freshInCtx_cons (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]))
        (freshInCtx_cons (by simp [Form.le, Form.freeVars, Term.vars]) (freshInCtx_nil _)))
      (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, consO_vars, Term.vars]))
      (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (ltOfSuccLe (weakHead (weakHead assumeHead)))))) ?_
    haveP hRun := runLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_succ (termBelow_var (x := 10) (by omega)))
      (termBelow_var (x := 0) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 1) (by omega))
      (eqRefl _) (eqRefl _) (eqSymm assumeHead)
      (runLeO_cons_eq (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 10) (by omega))
        (runLeO_zero (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega))))
    exact normLeO_cons (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega))
      hRun (weakHead assumeHead) (normLeO_zero (termBelow_var (by omega)))
  have hi := inst01 (Γ := Γ) hClosed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (normLeO_boundIn _ _))) he hm
  simp only [Form.subst, subst_le, consO_subst,
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact impE (impE hi h1m) hne

/-- Head-bound predicate: `w = 0` or its leading exponent is `≤ γ`. -/
def HeadLeO (w γ : Term) : Form :=
  .or (.eq w zeroO) (.ex hv0 (.ex hv1 (.and (.eq w (consO (.var hv0) (.var hv1))) (LeO (.var hv0) γ))))

theorem headLeO_boundIn (w γ : Term) : AllBoundIn 800 906 (HeadLeO w γ) :=
  allBoundIn_or (allBoundIn_eq _ _ _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))

theorem headLeO_subst {x : Nat} (hx : x < 800 ∨ 906 ≤ x) (w γ s : Term) :
    (HeadLeO w γ).subst x s = HeadLeO (w.subst x s) (γ.subst x s) := by
  simp only [HeadLeO, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ x by omega), form_subst_ex_ne (show hv1 ≠ x by omega),
    Form.subst, consO_subst, cmpO_subst (x := x) (by omega), Term.subst,
    show hv0 ≠ x by omega, show hv1 ≠ x by omega, ↓reduceIte]

theorem headLeO_not_free {z : Nat} {w γ : Term} (hw : z ∉ w.vars) (hγ : z ∉ γ.vars) :
    z ∉ (HeadLeO w γ).freeVars := by
  refine not_mem_freeVars_or (by simp [Form.freeVars, Term.vars, hw]) ?_
  by_cases h0 : z = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
  by_cases h1 : z = hv1; · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
  exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
    (by simp [Form.freeVars, consO_vars, Term.vars, hw, h0, h1])
    (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars, h0, hγ]))
      (by simp [Form.freeVars, Term.vars, h0, hγ]))))))

/-- Mirror of `OrdinalProps.lt_repeatOmega_of_head_bound`:
    if `IsCNF w`, `HeadLeO w γ`, `RunLeO γ w m`, and `RepeatOmegaO γ (S m) g`, then `w < g`. -/
theorem lt_repeatOmegaO_of_head_bound_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsCNF (.var 1)) (.imp (HeadLeO (.var 1) (.var 2))
      (.imp (RunLeO (.var 2) (.var 1) (.var 0)) (.imp (RepeatOmegaO (.var 2) (.succ (.var 0)) (.var 3))
        (LtO (.var 1) (.var 3)))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.imp (IsCNF (.var 700)) (.imp (HeadLeO (.var 700) (.var 701))
    (.imp (RunLeO (.var 701) (.var 700) (.var 0)) (.imp (RepeatOmegaO (.var 701) (.succ (.var 0)) (.var 702))
      (LtO (.var 700) (.var 702))))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · -- m = 0
      simp only [P, Form.subst, headLeO_subst (x := 0) (Or.inl (by omega)),
        isCNF_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
        repeatOmegaO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 701) (.succ .zero) (.var 702), RunLeO (.var 701) (.var 700) .zero,
          HeadLeO (.var 700) (.var 701), IsCNF (.var 700)], ∀ v, v < 700 ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact headLeO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            · have he := List.mem_singleton.mp h3; subst he; exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
      have hQlow : AllFreeBelow 800 (LtO (.var 700) (.var 702)) :=
        allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800))
      have hQnf : ∀ v, v < 700 ∨ 800 ≤ v → v ∉ (LtO (.var 700) (.var 702)).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      -- RepeatOmegaO 701 (S 0) 702 -> 702 = consO 701 12
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_succ (termBelow_zero 800)) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (succNeZero .zero) (andEL assumeHead))) ?_
      -- Split HeadLeO 700 701
      refine orE (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
      · exact cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm assumeHead) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega)))
      · have hCtx13 : ∀ f ∈ [Form.ex hv0 (.ex hv1 (.and (.eq (.var 700) (consO (.var hv0) (.var hv1))) (LeO (.var hv0) (.var 701)))),
            Form.and (.eq (.succ .zero) (.succ (.var 11))) (.and (.eq (.var 702) (consO (.var 701) (.var 12))) (RepeatOmegaO (.var 701) (.var 11) (.var 12))),
            RepeatOmegaO (.var 701) (.succ .zero) (.var 702), RunLeO (.var 701) (.var 700) .zero,
            HeadLeO (.var 700) (.var 701), IsCNF (.var 700)], ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
            by_cases h1' : v = hv1; · subst h1'; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
            exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (by simp [Form.freeVars, consO_vars, Term.vars, h0, h1']; omega)
              (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars, h0]; omega))
                (by simp [Form.freeVars, Term.vars, h0]; omega))))))
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
                (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                  (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            · exact hCtx f h2 v (by omega)
        refine exE2_as hv0 hv1 13 14 assumeHead ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
          (by omega) (by omega) (by omega)
          (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx13 f hf hv1 (Or.inr (by omega)))
          (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
          (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (fun f hf => hCtx13 f hf 14 (Or.inl (by omega)))
          (hQnf 13 (Or.inl (by omega))) (hQnf 14 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars])))
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars]))) ?_
        simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
          cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show hv1 ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega,
          show (700 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
        refine orE (andER assumeHead) ?_ ?_
        · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
        · haveP hRun0 := runLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          haveP hEx := runLeO_cons_eq_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800) hRun0
          refine exE hv0 (freshInCtx_cons (by simp [Form.freeVars, Term.vars])
            (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
              (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars])))
              (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega)))))
            (hQnf hv0 (Or.inr (by omega))) hEx ?_
          exact botE (negE (succNeZero (.var hv0)) (eqSymm (andEL assumeHead)))
    · -- m -> S m
      simp only [P, Form.subst, headLeO_subst (x := 0) (Or.inl (by omega)),
        isCNF_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
        repeatOmegaO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      have hPnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv =>
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (headLeO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (not_mem_freeVars_imp (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))))))))))
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_nil _))
        (impI (impI (impI (impI ?_))))))
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 701) (.succ (.succ (.var 0))) (.var 702),
          RunLeO (.var 701) (.var 700) (.succ (.var 0)), HeadLeO (.var 700) (.var 701), IsCNF (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact headLeO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
              · have he := List.mem_singleton.mp h4; subst he; exact hPnf v hv
      have hQlow : AllFreeBelow 800 (LtO (.var 700) (.var 702)) :=
        allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 700) (.var 702)).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_var (by omega)))) (termBelow_var (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (succNeZero _) (andEL assumeHead))) ?_
      refine orE (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
      · exact cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm assumeHead) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega)))
      · have hCtx13 : ∀ f ∈ [Form.ex hv0 (.ex hv1 (.and (.eq (.var 700) (consO (.var hv0) (.var hv1))) (LeO (.var hv0) (.var 701)))),
            Form.and (.eq (.succ (.succ (.var 0))) (.succ (.var 11))) (.and (.eq (.var 702) (consO (.var 701) (.var 12))) (RepeatOmegaO (.var 701) (.var 11) (.var 12))),
            RepeatOmegaO (.var 701) (.succ (.succ (.var 0))) (.var 702), RunLeO (.var 701) (.var 700) (.succ (.var 0)),
            HeadLeO (.var 700) (.var 701), IsCNF (.var 700), P], ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
            by_cases h1' : v = hv1; · subst h1'; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
            exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (by simp [Form.freeVars, consO_vars, Term.vars, h0, h1']; omega)
              (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars, h0]; omega))
                (by simp [Form.freeVars, Term.vars, h0]; omega))))))
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
                (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                  (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
            · exact hCtx f h2 v (by omega)
        refine exE2_as hv0 hv1 13 14 assumeHead ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
          (by omega) (by omega) (by omega)
          (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx13 f hf hv1 (Or.inr (by omega)))
          (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
          (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (fun f hf => hCtx13 f hf 14 (Or.inl (by omega)))
          (hQnf 13 (Or.inl (by omega))) (hQnf 14 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars])))
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars])
            (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars]))) ?_
        simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
          cmpO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show hv1 ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega,
          show (700 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
        refine orE (andER assumeHead) ?_ ?_
        · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
        · -- ew = γ: peel RunLeO, build HeadLeO rw γ, apply IH!
          haveP hRun14 := runLeO_cons_eq_succ_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (runLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
              (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_succ (termBelow_var (by omega)))
              (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          haveP hCNFw := isCNF_congr (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _)))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          haveP hInv := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFw
          haveP hHead14 : HeadLeO (.var 14) (.var 701) := by
            have hCtx15 : ∀ f ∈ [Form.eq (.var 13) (.var 701),
                Form.and (.eq (.var 700) (consO (.var 13) (.var 14))) (LeO (.var 13) (.var 701)),
                Form.ex hv0 (.ex hv1 (.and (.eq (.var 700) (consO (.var hv0) (.var hv1))) (LeO (.var hv0) (.var 701)))),
                Form.and (.eq (.succ (.succ (.var 0))) (.succ (.var 11))) (.and (.eq (.var 702) (consO (.var 701) (.var 12))) (RepeatOmegaO (.var 701) (.var 11) (.var 12))),
                RepeatOmegaO (.var 701) (.succ (.succ (.var 0))) (.var 702), RunLeO (.var 701) (.var 700) (.succ (.var 0)),
                HeadLeO (.var 700) (.var 701), IsCNF (.var 700), P],
                ∀ v, (15 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
              intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
              · simp [Form.freeVars, Term.vars]; omega
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                    (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
                      (by simp [Form.freeVars, Term.vars]; omega))
                · exact hCtx13 f h2 v (by omega)
            refine isRawE0_cases 15 16 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
              (fun y hy f hf => hCtx15 f hf y (Or.inr hy))
              (fun z hz => by
                by_cases h14 : z = 14; · omega
                by_cases h701 : z = 701; · omega
                exact absurd hz (headLeO_not_free (by simp [Term.vars, h14]) (by simp [Term.vars, h701])))
              (fun f hf => hCtx15 f hf 15 (Or.inl (by omega))) (fun f hf => hCtx15 f hf 16 (Or.inl (by omega)))
              (headLeO_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (headLeO_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (by simp [Term.vars]) (by simp [Term.vars]) (isCNF_to_raw (termBelow_var (by omega)) (andER hInv))
              (orIL assumeHead) ?_
            haveP hCC := isCNF_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
              (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
              (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead hCNFw)
            haveP hLe15 : LeO (.var 15) (.var 701) :=
              orE (isCNF_cons_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCC)
                (orIR (eqSymm assumeHead)) (orIL assumeHead)
            refine orIR (exI hv0 (.var 15) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) (termBelow_var (by omega))) ?_)
            simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, form_subst_or, Form.subst, consO_subst,
              cmpO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
              show hv1 ≠ hv0 by omega, show (14 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
            refine exI hv1 (.var 16) _ (safe_of_boundIn_below
              (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) ?_
            simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
              cmpO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
              show (14 : Nat) ≠ hv1 by omega, show (15 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega]
            exact andI (andEL assumeHead) hLe15
          haveP hRep12 := repeatOmegaO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
            (eqRefl _) (eqSymm (succInj (andEL (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _)
            (andER (andER (weakHead (weakHead (weakHead assumeHead)))))
          haveP hI0 := allE 700 (.var 14) _ (safe_of_boundIn_below (lo := 700) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
              (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
                (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))
            (termBelow_var (by omega))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          simp only [Form.subst, isCNF_subst (x := 700) (Or.inl (by omega)), headLeO_subst (x := 700) (Or.inl (by omega)),
            runLeO_subst (x := 700) (Or.inl (by omega)), repeatOmegaO_subst (x := 700) (Or.inl (by omega)),
            cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hI0
          haveP hI1 := allE 702 (.var 12) _ (safe_of_boundIn_below
            (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
              (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))
            (termBelow_var (by omega))) (allE_self 701 _ hI0)
          simp only [Form.subst, isCNF_subst (x := 702) (Or.inl (by omega)), headLeO_subst (x := 702) (Or.inl (by omega)),
            runLeO_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)),
            cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (14 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega, show (0 : Nat) ≠ 702 by omega] at hI1
          haveP hLt14 := impE (impE (impE (impE hI1 (andER hInv)) hHead14) hRun14) hRep12
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
            (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl .zero)
            (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (isCNF_to_raw (termBelow_var (by omega)) (andEL hInv)) hLt14)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
        (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isCNF_subst (x := 700) (Or.inl (by omega)), headLeO_subst (x := 700) (Or.inl (by omega)),
    runLeO_subst (x := 700) (Or.inl (by omega)), repeatOmegaO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, isCNF_subst (x := 701) (Or.inl (by omega)), headLeO_subst (x := 701) (Or.inl (by omega)),
    runLeO_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)),
    cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, isCNF_subst (x := 702) (Or.inl (by omega)), headLeO_subst (x := 702) (Or.inl (by omega)),
    runLeO_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)),
    cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem lt_repeatOmegaO_of_head_bound {Γ : List Form} {m w γ g : Term}
    (hm : TermBelow 800 m) (hw : TermBelow 800 w) (hγ : TermBelow 800 γ) (hg : TermBelow 800 g)
    (hcw : Prov Γ (IsCNF w)) (hhd : Prov Γ (HeadLeO w γ))
    (hrun : Prov Γ (RunLeO γ w m)) (hrep : Prov Γ (RepeatOmegaO γ (.succ m) g)) :
    Prov Γ (LtO w g) := by
  have hi := inst0123 (Γ := Γ) lt_repeatOmegaO_of_head_bound_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (headLeO_boundIn _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))
    hm hw hγ hg
  simp only [Form.subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 3) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    isCNF_subst (x := 908) (Or.inr (by omega)), isCNF_subst (x := 909) (Or.inr (by omega)),
    headLeO_subst (x := 0) (Or.inl (by omega)), headLeO_subst (x := 1) (Or.inl (by omega)),
    headLeO_subst (x := 2) (Or.inl (by omega)), headLeO_subst (x := 3) (Or.inl (by omega)),
    headLeO_subst (x := 906) (Or.inr (by omega)), headLeO_subst (x := 907) (Or.inr (by omega)),
    headLeO_subst (x := 908) (Or.inr (by omega)), headLeO_subst (x := 909) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free m 907 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 908 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 909 _ (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free w 908 _ (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free w 909 _ (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free γ 909 _ (termBelow_not_mem hγ (by omega))] at hi
  exact impE (impE (impE (impE hi hcw) hhd) hrun) hrep

/-- **Norm-Dominance Theorem (`mc_dominance`)**:
    If `a, b` are in CNF, `a` is a limit ordinal, `b < a`, `norm(b) ≤ x`, and `FundO a x c`,
    then `b < c`. -/
theorem mc_dominance_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 1)) (.imp (IsLimitO (.var 0))
      (.imp (LtO (.var 1) (.var 0)) (.imp (NormLeO (.var 1) (.var 2))
      (.imp (FundO (.var 0) (.var 2) (.var 3)) (LtO (.var 1) (.var 3)))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702
    (.imp (IsCNF (.var 0)) (.imp (IsCNF (.var 700)) (.imp (IsLimitO (.var 0))
    (.imp (LtO (.var 700) (.var 0)) (.imp (NormLeO (.var 700) (.var 701))
    (.imp (FundO (.var 0) (.var 701) (.var 702)) (LtO (.var 700) (.var 702))))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨h1 | (h2 | (h3 | (h5 | (h6 | (h7 | h8))))), hne2⟩, hne1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h2; simp [Term.vars] at this; omega
    · by_cases hz0 : z = 0
      · omega
      · exact absurd h3 (not_mem_freeVars_and (not_mem_freeVars_neg (by simp [Form.freeVars, Term.vars, hz0]))
          (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars, hz0]))))
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h5)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h6); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h7); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h8)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI (impI ?_))))))))
    have hCtx : ∀ f ∈ [FundO (.var 0) (.var 701) (.var 702), NormLeO (.var 700) (.var 701), LtO (.var 700) (.var 0),
        IsLimitO (.var 0), IsCNF (.var 700), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
                (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega)))
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
              · rcases List.mem_cons.mp h5 with rfl | h6
                · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
                · have he := List.mem_singleton.mp h6; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (LtO (.var 700) (.var 702)) :=
      allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 700) (.var 702)).freeVars := fun v hv =>
      hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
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
    · -- C1: a = zeroO contradicts IsLimitO a
      exact botE (negE (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
    · -- C2: a = oneO contradicts ¬IsSuccO a
      exact botE (negE (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (isSuccO_congr (termBelow_oneO 800) (termBelow_var (by omega)) (eqSymm (andEL assumeHead)) isSuccO_one))
    · -- C3: a = omegaPowO (consO 10 11), PredSuccO (consO 10 11) 12, RepeatOmegaO 12 (S 701) 702
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) (omegaPowO (consO (.var 10) (.var 11))))
            (.and (PredSuccO (consO (.var 10) (.var 11)) (.var 12)) (RepeatOmegaO (.var 12) (.succ (.var 701)) (.var 702))),
          FundO (.var 0) (.var 701) (.var 702), NormLeO (.var 700) (.var 701), LtO (.var 700) (.var 0),
          IsLimitO (.var 0), IsCNF (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega))
              (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · exact lt_repeatOmegaO_of_head_bound (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (orIL assumeHead)
          (runLeO_congr (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (eqRefl _) (eqSymm assumeHead) (eqRefl _) (runLeO_zero (termBelow_var (by omega)) (termBelow_var (by omega))))
          (andER (andER (weakHead assumeHead)))
      · haveP hCNFa := isCNF_congr (termBelow_var (by omega))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hCNFe := andEL (isCNF_cons_inv (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800) hCNFa)
        haveP hCNFb := isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hCNF14 := andEL (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFb)
        haveP hLtB := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl .zero) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hLt14 : LtO (.var 14) (consO (.var 10) (.var 11)) :=
          orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800) hLtB)
            assumeHead (botE (negE (ltO_zero_neg (termBelow_var (by omega))) (andER assumeHead)))
        haveP hLe14 := predSuccO_lt_imp_le (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFe hCNF14 (andEL (andER (weakHead assumeHead))) hLt14
        haveP hHead : HeadLeO (.var 700) (.var 12) := by
          refine orIR (exI hv0 (.var 14) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) (termBelow_var (by omega))) ?_)
          simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, form_subst_or, Form.subst, consO_subst,
            cmpO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show hv1 ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega]
          refine exI hv1 (.var 15) _ (safe_of_boundIn_below
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (termBelow_var (by omega))) ?_
          simp only [form_subst_and, form_subst_or, Form.subst, consO_subst,
            cmpO_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (700 : Nat) ≠ hv1 by omega, show (14 : Nat) ≠ hv1 by omega, show (12 : Nat) ≠ hv1 by omega]
          exact andI (andEL assumeHead) hLe14
        haveP hRun : RunLeO (.var 12) (.var 700) (.var 701) :=
          orE (em (.eq (.var 14) (.var 12)))
            (runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              assumeHead (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
              (andEL (normLeO_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
                (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega))
                  (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
                  (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
              (runLeO_cons_ne (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead))
        exact lt_repeatOmegaO_of_head_bound (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hHead hRun (andER (andER (weakHead assumeHead)))
    · -- C4: a = omegaPowO (consO 10 11), ¬IsSuccO (consO 10 11), c = omegaPowO 12, FundO (consO 10 11) 701 12
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) (omegaPowO (consO (.var 10) (.var 11))))
            (.and (.neg (IsSuccO (consO (.var 10) (.var 11))))
            (.and (.eq (.var 702) (omegaPowO (.var 12))) (FundO (consO (.var 10) (.var 11)) (.var 701) (.var 12)))),
          FundO (.var 0) (.var 701) (.var 702), NormLeO (.var 700) (.var 701), LtO (.var 700) (.var 0),
          IsLimitO (.var 0), IsCNF (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega)))
              (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · exact cmpO_congr (termBelow_zeroO 800) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm assumeHead) (eqSymm (andEL (andER (andER (weakHead assumeHead))))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_zeroO 800))
      · haveP hCNFa := isCNF_congr (termBelow_var (by omega))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hCNFe := andEL (isCNF_cons_inv (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800) hCNFa)
        haveP hCNFb := isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hCNF14 := andEL (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFb)
        haveP hLtB := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_zero 800)
          (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl .zero) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hLt14 : LtO (.var 14) (consO (.var 10) (.var 11)) :=
          orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zeroO 800) hLtB)
            assumeHead (botE (negE (ltO_zero_neg (termBelow_var (by omega))) (andER assumeHead)))
        haveP hNorm14 := andEL (andER (normLeO_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
            (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))))
        haveP hLt := ltRwR (consO (.var 10) (.var 11)) (eqSymm (andEL (weakHead assumeHead))) (consO_head_lt (consO (.var 10) (.var 11)) zeroO)
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
        simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isLimitO_subst (x := 0) (Or.inl (by omega)),
          cmpO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hI0 := allE 700 (.var 14) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
            (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
              (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))))
          (termBelow_var (by omega))) hIH
        simp only [Form.subst, consO_subst, isCNF_subst (x := 700) (Or.inl (by omega)), isLimitO_subst (x := 700) (Or.inl (by omega)),
          cmpO_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
          show (10 : Nat) ≠ 700 by omega, show (11 : Nat) ≠ 700 by omega] at hI0
        haveP hI2 := allE 702 (.var 12) _ (safe_of_boundIn_below
          (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
            (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))
          (termBelow_var (by omega))) (allE_self 701 _ hI0)
        simp only [Form.subst, consO_subst, isCNF_subst (x := 702) (Or.inl (by omega)), isLimitO_subst (x := 702) (Or.inl (by omega)),
          cmpO_subst (x := 702) (Or.inl (by omega)), normLeO_subst (x := 702) (Or.inl (by omega)), fundO_subst (x := 702) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (10 : Nat) ≠ 702 by omega, show (11 : Nat) ≠ 702 by omega,
          show (14 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hI2
        haveP hLt14_12 := impE (impE (impE (impE (impE (impE hI2 hCNFe) hCNF14)
          (andI (consO_ne_zero (.var 10) (.var 11)) (andEL (andER (weakHead assumeHead))))) hLt14) hNorm14)
          (andER (andER (andER (weakHead assumeHead))))
        exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm (andEL assumeHead)) (eqSymm (andEL (andER (andER (weakHead assumeHead))))) (eqRefl .zero)
          (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zeroO 800) hLt14_12)
    · -- C5: a = consO 10 (consO 11 12), c = consO 10 13, FundO (consO 11 12) 701 13
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
            (.and (.eq (.var 702) (consO (.var 10) (.var 13))) (FundO (consO (.var 11) (.var 12)) (.var 701) (.var 13))),
          FundO (.var 0) (.var 701) (.var 702), NormLeO (.var 700) (.var 701), LtO (.var 700) (.var 0),
          IsLimitO (.var 0), IsCNF (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine isRawE0_cases 14 15 (termBelow_var (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars])
        (isCNF_to_raw (termBelow_var (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
      · exact cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (eqSymm assumeHead) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl .zero)
          (cmpO_zero_cons (termBelow_var (by omega)) (termBelow_var (by omega)))
      · haveP hLtB := cmpO_congr (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (termBelow_zero 800) (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl .zero)
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
        refine orE (ltO_cons_elim (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLtB) ?_ ?_
        · exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqSymm (andEL (weakHead assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
        · haveP hCNFa := isCNF_congr (termBelow_var (by omega))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
            (andEL (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          haveP hInvA := isCNF_cons_inv (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hCNFa
          haveP hCNFb := isCNF_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          haveP hCNF15 := andER (isCNF_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) hCNFb)
          haveP hNotSuccT : .neg (IsSuccO (consO (.var 11) (.var 12))) :=
            negI (negE (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (isSuccO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))))
                (termBelow_var (x := 0) (by omega)) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead)))))
                (isSuccO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)) assumeHead)))
          haveP hNorm15 := andER (andER (normLeO_cons_inv (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (normLeO_congr (termBelow_var (by omega)) (termBelow_var (by omega))
              (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
              (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          haveP hLt := ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead (weakHead assumeHead))))
            (consO_tail_lt (.var 10) (consO (.var 11) (.var 12)))
          haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) hLt
          simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), isLimitO_subst (x := 0) (Or.inl (by omega)),
            cmpO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
          haveP hI0 := allE 700 (.var 15) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
              (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
                (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))))
            (termBelow_var (by omega))) hIH
          simp only [Form.subst, consO_subst, isCNF_subst (x := 700) (Or.inl (by omega)), isLimitO_subst (x := 700) (Or.inl (by omega)),
            cmpO_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
            show (11 : Nat) ≠ 700 by omega, show (12 : Nat) ≠ 700 by omega] at hI0
          haveP hI2 := allE 702 (.var 13) _ (safe_of_boundIn_below
            (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
              (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))
            (termBelow_var (by omega))) (allE_self 701 _ hI0)
          simp only [Form.subst, consO_subst, isCNF_subst (x := 702) (Or.inl (by omega)), isLimitO_subst (x := 702) (Or.inl (by omega)),
            cmpO_subst (x := 702) (Or.inl (by omega)), normLeO_subst (x := 702) (Or.inl (by omega)), fundO_subst (x := 702) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (11 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega,
            show (15 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hI2
          haveP hLt15_13 := impE (impE (impE (impE (impE (impE hI2 (andER hInvA)) hCNF15)
            (andI (consO_ne_zero (.var 11) (.var 12)) hNotSuccT)) (andER assumeHead)) hNorm15)
            (andER (andER (weakHead (weakHead assumeHead))))
          exact cmpO_congr (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
            (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_zero 800)
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)
            (eqTrans (consO_congr (eqSymm (andEL assumeHead)) (eqRefl _)) (eqSymm (andEL (weakHead assumeHead))))
            (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_tail (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
              (isCNF_to_raw (termBelow_var (by omega)) (andEL hInvA)) hLt15_13)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
        (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isCNF_subst (x := 700) (Or.inl (by omega)), isLimitO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (isLimitO_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
        (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, isCNF_subst (x := 701) (Or.inl (by omega)), isLimitO_subst (x := 701) (Or.inl (by omega)),
    cmpO_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, isCNF_subst (x := 702) (Or.inl (by omega)), isLimitO_subst (x := 702) (Or.inl (by omega)),
    cmpO_subst (x := 702) (Or.inl (by omega)), normLeO_subst (x := 702) (Or.inl (by omega)), fundO_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem mc_dominance {Γ : List Form} {a b x c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hx : TermBelow 800 x) (hc : TermBelow 800 c)
    (hca : Prov Γ (IsCNF a)) (hcb : Prov Γ (IsCNF b)) (hlim : Prov Γ (IsLimitO a))
    (hlt : Prov Γ (LtO b a)) (hnorm : Prov Γ (NormLeO b x)) (hfund : Prov Γ (FundO a x c)) :
    Prov Γ (LtO b c) := by
  have hi := inst0123 (Γ := Γ) mc_dominance_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isLimitO_boundIn _)
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
        (allBoundIn_imp (fundO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))) ha hb hx hc
  simp only [Form.subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 3) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    isCNF_subst (x := 908) (Or.inr (by omega)), isCNF_subst (x := 909) (Or.inr (by omega)),
    isLimitO_subst (x := 0) (Or.inl (by omega)), isLimitO_subst (x := 1) (Or.inl (by omega)),
    isLimitO_subst (x := 2) (Or.inl (by omega)), isLimitO_subst (x := 3) (Or.inl (by omega)),
    isLimitO_subst (x := 906) (Or.inr (by omega)), isLimitO_subst (x := 907) (Or.inr (by omega)),
    isLimitO_subst (x := 908) (Or.inr (by omega)), isLimitO_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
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
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE (impE (impE (impE (impE hi hca) hcb) hlim) hlt) hnorm) hfund

/-! ## 3. Norm Arithmetic Extras & `Shift3O` (`ω³ · α`) -/

theorem runLeO_addOne_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 0)) (.imp (RunLeO (.var 1) (.var 0) (.var 2))
      (.imp (AddO (.var 0) oneO (.var 3)) (RunLeO (.var 1) (.var 3) (.succ (.var 2)))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (IsRawE0 (.var 0)) (.imp (RunLeO (.var 700) (.var 0) (.var 701))
    (.imp (AddO (.var 0) oneO (.var 702)) (RunLeO (.var 700) (.var 702) (.succ (.var 701))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨h1 | (h2 | (h3 | h4)), hne2⟩, hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h3)
      simp [oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [AddO (.var 0) oneO (.var 702), RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (RunLeO (.var 700) (.var 702) (.succ (.var 701))) :=
      allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (RunLeO (.var 700) (.var 702) (.succ (.var 701))).freeVars := fun v hv =>
      hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine addO_cases 10 11 12 13 14 (termBelow_var (by omega)) (termBelow_oneO 800) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega)),
       fun f hf => hCtx f hf 14 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)),
       hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [oneO, consO_vars, zeroO, Term.vars], by simp [oneO, consO_vars, zeroO, Term.vars],
       by simp [oneO, consO_vars, zeroO, Term.vars], by simp [oneO, consO_vars, zeroO, Term.vars],
       by simp [oneO, consO_vars, zeroO, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_ ?_ ?_
    · -- a = 0, b = oneO
      refine orE (em (.eq zeroO (.var 700))) ?_ ?_
      · exact runLeO_congr (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_zeroO 800)) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
          (eqRefl _) (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl zeroO)) (eqSymm (andER (weakHead assumeHead)))) (eqRefl _)
          (runLeO_cons_eq (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_var (by omega))
            (runLeO_zero (termBelow_var (by omega)) (termBelow_var (by omega))))
      · exact runLeO_congr (termBelow_var (by omega)) (termBelow_oneO 800) (termBelow_succ (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
          (eqRefl _) (eqSymm (andER (weakHead assumeHead))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (by omega)) (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_var (by omega))) assumeHead)
    · exact botE (negE (consO_ne_zero zeroO zeroO) (andEL (andER assumeHead)))
    · haveP hE2 := andEL (consO_inj (andEL (andER assumeHead)))
      exact botE (negE (ltO_zero_neg (termBelow_var (x := 10) (by omega)))
        (cmpO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_zero 800)
          (termBelow_var (x := 10) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
          (eqRefl _) (eqSymm hE2) (eqRefl .zero) (andEL (andER (andER assumeHead)))))
    · -- a = consO 10 11, b = consO 10 14, AddO 11 oneO 14
      refine orE (em (.eq (.var 10) (.var 700))) ?_ ?_
      · haveP hRaw0 := isRawE0_congr (termBelow_var (x := 0) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hInv := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) hRaw0
        haveP hR1 := runLeO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 701) (by omega))
          (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
          (weakHead (weakHead (weakHead assumeHead)))
        haveP hEx := runLeO_cons_eq_inv (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 701) (by omega)) hR1
        have hCtx15 : ∀ f ∈ [Form.eq (.var 10) (.var 700),
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
              (.and (.eq oneO (consO (.var 12) (.var 13)))
              (.and (.or (.eq (.var 10) (.var 12)) (LtO (.var 12) (.var 10)))
              (.and (.eq (.var 702) (consO (.var 10) (.var 14))) (AddO (.var 11) oneO (.var 14))))),
            AddO (.var 0) oneO (.var 702), RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (15 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (by simp [Form.freeVars, oneO, consO_vars, zeroO, Term.vars]; omega)
                  (not_mem_freeVars_and (not_mem_freeVars_or (by simp [Form.freeVars, Term.vars]; omega)
                    (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
                    (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                      (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, oneO, consO_vars, zeroO, Term.vars]; omega)))))
            · exact hCtx f h2 v (by omega)
        refine exE_as hv0 15 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (by omega)
          (fun f hf => hCtx15 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
          (fun f hf => hCtx15 f hf 15 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
        simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
        haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (termBelow_var (x := 11) (by omega)) hLt
        simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
          addO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hI1 := allE 701 (.var 15) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
            (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (x := 15) (by omega))) (allE_self 700 _ hIH)
        simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
          addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
        haveP hI2 := allE 702 (.var 14) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
          (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
          (termBelow_var (x := 14) (by omega))) hI1
        simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
          addO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (15 : Nat) ≠ 702 by omega] at hI2
        haveP hR14 := impE (impE (impE hI2 (andER (weakHead hInv))) (andER assumeHead))
          (andER (andER (andER (andER (weakHead (weakHead assumeHead))))))
        exact runLeO_congr (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 14) (by omega)))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 15) (by omega))))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqTrans (consO_congr (eqSymm (weakHead assumeHead)) (eqRefl _))
            (eqSymm (andEL (andER (andER (andER (weakHead (weakHead assumeHead))))))))
          (congrSucc (eqSymm (andEL assumeHead)))
          (runLeO_cons_eq (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 14) (by omega)) (termBelow_succ (termBelow_var (x := 15) (by omega))) hR14)
      · exact runLeO_congr (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 14) (by omega)))
          (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqSymm (andEL (andER (andER (andER (weakHead assumeHead)))))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 10) (by omega))
            (termBelow_var (x := 14) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega))) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    addO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
    addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
    addO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem runLeO_addOne {Γ : List Form} {a e k b : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hk : TermBelow 800 k) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hr : Prov Γ (RunLeO e a k)) (hadd : Prov Γ (AddO a oneO b)) :
    Prov Γ (RunLeO e b (.succ k)) := by
  have hi := inst0123 (Γ := Γ) runLeO_addOne_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
    ha he hk hb
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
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
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE (impE (impE hi hra) hr) hadd

theorem normLeO_addOne_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (NormLeO (.var 0) (.var 1))
      (.imp (AddO (.var 0) oneO (.var 2)) (NormLeO (.var 2) (.succ (.var 1))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsRawE0 (.var 0)) (.imp (NormLeO (.var 0) (.var 700))
    (.imp (AddO (.var 0) oneO (.var 701)) (NormLeO (.var 701) (.succ (.var 700)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h3)
      simp [oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AddO (.var 0) oneO (.var 701), NormLeO (.var 0) (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (NormLeO (.var 701) (.succ (.var 700))) :=
      allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (NormLeO (.var 701) (.succ (.var 700))).freeVars := fun v hv =>
      hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
    refine addO_cases 10 11 12 13 14 (termBelow_var (by omega)) (termBelow_oneO 800) (termBelow_var (by omega))
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega)),
       fun f hf => hCtx f hf 14 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)),
       hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [oneO, consO_vars, zeroO, Term.vars], by simp [oneO, consO_vars, zeroO, Term.vars],
       by simp [oneO, consO_vars, zeroO, Term.vars], by simp [oneO, consO_vars, zeroO, Term.vars],
       by simp [oneO, consO_vars, zeroO, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_ ?_ ?_
    · exact normLeO_congr (termBelow_oneO 800) (termBelow_succ (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (eqSymm (andER assumeHead)) (eqRefl _)
        (normLeO_omegaPow (termBelow_zeroO 800) (termBelow_succ (termBelow_var (by omega)))
          (succLtSucc (zeroLe (.var 700))) (normLeO_zero (termBelow_succ (termBelow_var (by omega)))))
    · exact botE (negE (consO_ne_zero zeroO zeroO) (andEL (andER assumeHead)))
    · haveP hE2 := andEL (consO_inj (andEL (andER assumeHead)))
      exact botE (negE (ltO_zero_neg (termBelow_var (x := 10) (by omega)))
        (cmpO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_zero 800)
          (termBelow_var (x := 10) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
          (eqRefl _) (eqSymm hE2) (eqRefl .zero) (andEL (andER (andER assumeHead)))))
    · haveP hRaw0 := isRawE0_congr (termBelow_var (x := 0) (by omega))
        (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
        (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))
      haveP hInv := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) hRaw0
      haveP hN0 := normLeO_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 700) (by omega))
        (normLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hRun := runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 14) (by omega))) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (eqRefl _) (andEL (andER (andER (andER assumeHead)))) (eqRefl _)
        (runLeO_addOne (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
          (weakHead (weakHead (weakHead assumeHead)))
          (runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
            (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
            (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (andEL hN0))
          (weakHead assumeHead))
      haveP hN10 := normLeO_mono (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (andEL hInv) (leOfLt (ltSuccSelf (.var 700))) (andEL (andER hN0))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)),
        addO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 14) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _))))
        (termBelow_var (x := 14) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
        addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hN14 := impE (impE (impE hI1 (andER hInv)) (andER (andER hN0))) (andER (andER (andER (andER assumeHead))))
      exact normLeO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 14) (by omega))) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (eqSymm (andEL (andER (andER (andER assumeHead))))) (eqRefl _)
        (normLeO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 14) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
          hRun hN10 hN14)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
    addO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _)))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
    addO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem normLeO_addOne {Γ : List Form} {a m b : Term}
    (ha : TermBelow 800 a) (hm : TermBelow 800 m) (hb : TermBelow 800 b)
    (hra : Prov Γ (IsRawE0 a)) (hn : Prov Γ (NormLeO a m)) (hadd : Prov Γ (AddO a oneO b)) :
    Prov Γ (NormLeO b (.succ m)) := by
  have hi := inst012 (Γ := Γ) normLeO_addOne_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _))))
    ha hm hb
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)), addO_subst (x := 2) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), addO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free m 908 _ (termBelow_not_mem hm (by omega))] at hi
  exact impE (impE (impE hi hra) hn) hadd

/-- For `2 ≤ m`, `b ≤ ω^μ`, `NormLeO μ m`, `NormLeO b m`, we have `NormLeO (ω^μ + b) m`!
    Covers `ω^μ + β`, `ω^μ + 1`, and `ω^μ + ω^μ` uniformly. -/
theorem normLeO_omegaPow_add_of_le_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.imp (LeO (.var 1) (omegaPowO (.var 0))) (.imp (.le (.succ (.succ .zero)) (.var 2))
      (.imp (NormLeO (.var 0) (.var 2)) (.imp (NormLeO (.var 1) (.var 2))
      (.imp (AddO (omegaPowO (.var 0)) (.var 1) (.var 3)) (NormLeO (.var 3) (.var 2))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
    (impI (impI (impI (impI (impI (impI (impI ?_))))))))))
  haveP hEqS := addO_unique (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 1) (by omega))
    (termBelow_var (x := 3) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
    assumeHead
    (addO_omegaPow_of_le (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have hCtx : ∀ f ∈ [AddO (omegaPowO (.var 0)) (.var 1) (.var 3), NormLeO (.var 1) (.var 2), NormLeO (.var 0) (.var 2),
      .le (.succ (.succ .zero)) (.var 2), LeO (.var 1) (omegaPowO (.var 0)), IsRawE0 (.var 1), IsRawE0 (.var 0)],
      AllFreeBelow 4 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_lt (termBelow_succ (termBelow_succ (termBelow_zero 4))) (termBelow_succ (termBelow_var (by omega)))
          · rcases List.mem_cons.mp h4 with rfl | h5
            · exact allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_zero 4)))
                (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))))
            · rcases List.mem_cons.mp h5 with rfl | h6
              · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
              · have he := List.mem_singleton.mp h6; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 4 (RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2)) :=
    allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
  haveP hRun : RunLeO (.var 0) (consO (.var 0) (.var 1)) (.var 2) := by
    -- Unpack m = S (S 10) from 2 ≤ m
    refine casesNat 10 (.var 2) (by simp [Term.vars])
      (freshInCtx_of_below (N := 4) hCtx (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
      (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (ltTransCtx (zeroLtSucc .zero) (ltOfSuccLe (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) ?_
    have hCtx11 : ∀ f ∈ [Form.eq (.var 2) (.succ (.var 10)),
        AddO (omegaPowO (.var 0)) (.var 1) (.var 3), NormLeO (.var 1) (.var 2), NormLeO (.var 0) (.var 2),
        .le (.succ (.succ .zero)) (.var 2), LeO (.var 1) (omegaPowO (.var 0)), IsRawE0 (.var 1), IsRawE0 (.var 0)],
        AllFreeBelow 11 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    haveP hPos10 : .lt .zero (.var 10) := ltOfSuccLe (succLtCancel (leRwR (.succ (.succ .zero)) assumeHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    refine casesNat 11 (.var 10) (by simp [Term.vars])
      (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
      (botE (negE (ltZeroCtx .zero) (ltRwR .zero assumeHead (weakHead hPos10)))) ?_
    have hCtx12 : ∀ f ∈ [Form.eq (.var 10) (.succ (.var 11)), Form.eq (.var 2) (.succ (.var 10)),
        AddO (omegaPowO (.var 0)) (.var 1) (.var 3), NormLeO (.var 1) (.var 2), NormLeO (.var 0) (.var 2),
        .le (.succ (.succ .zero)) (.var 2), LeO (.var 1) (omegaPowO (.var 0)), IsRawE0 (.var 1), IsRawE0 (.var 0)],
        AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      · exact allFreeBelow_mono (by omega) (hCtx11 f h1)
    haveP hM2 : .eq (.var 2) (.succ (.succ (.var 11))) := eqTrans (weakHead assumeHead) (congrSucc assumeHead)
    refine isRawE0_cases 12 13 (termBelow_var (x := 1) (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 4) hQ (by omega)) (allFreeBelow_not_mem (N := 4) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_ ?_
    · exact runLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800))
        (termBelow_succ (termBelow_succ (termBelow_var (x := 11) (by omega))))
        (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
        (termBelow_var (x := 2) (by omega))
        (eqRefl _) (consO_congr (eqRefl _) (eqSymm assumeHead)) (eqSymm (weakHead hM2))
        (runLeO_cons_eq (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_succ (termBelow_var (x := 11) (by omega)))
          (runLeO_zero (termBelow_var (x := 0) (by omega)) (termBelow_succ (termBelow_var (x := 11) (by omega)))))
    · refine orE (em (.eq (.var 12) (.var 0))) ?_ ?_
      · -- 12 = 0; since b = consO 12 13 ≤ omegaPowO 0 = consO 0 0, force 13 = 0!
        haveP h13 : .eq (.var 13) zeroO := by
          refine orE (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) ?_ ?_
          · haveP hLtCC := cmpO_congr (termBelow_var (x := 1) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_zero 800)
              (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 13) (by omega)))
              (termBelow_omegaPowO (termBelow_var (x := 0) (by omega))) (termBelow_zero 800)
              (eqTrans (andEL (weakHead (weakHead assumeHead))) (consO_congr (weakHead assumeHead) (eqRefl _))) (eqRefl _) (eqRefl .zero) assumeHead
            exact orE (ltO_cons_elim (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 13) (by omega))
                (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) hLtCC)
              (botE (negE (ltO_irrefl (termBelow_var (x := 0) (by omega))) assumeHead))
              (botE (negE (ltO_zero_neg (termBelow_var (x := 13) (by omega))) (andER assumeHead)))
          · exact andER (consO_inj (eqTrans (eqSymm (andEL (weakHead (weakHead assumeHead)))) assumeHead))
        exact runLeO_congr (termBelow_var (x := 0) (by omega))
          (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800)))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 11) (by omega))))
          (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
          (termBelow_var (x := 2) (by omega))
          (eqRefl _) (consO_congr (eqRefl _) (eqTrans (consO_congr (eqSymm assumeHead) (eqSymm h13)) (eqSymm (andEL (weakHead assumeHead)))))
          (eqSymm (weakHead (weakHead hM2)))
          (runLeO_cons_eq (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800))
            (termBelow_succ (termBelow_var (x := 11) (by omega)))
            (runLeO_cons_eq (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))
              (runLeO_zero (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega)))))
      · exact runLeO_congr (termBelow_var (x := 0) (by omega))
          (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 11) (by omega))))
          (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))
          (termBelow_var (x := 2) (by omega))
          (eqRefl _) (consO_congr (eqRefl _) (eqSymm (andEL (weakHead assumeHead)))) (eqSymm (weakHead (weakHead hM2)))
          (runLeO_cons_eq (termBelow_var (x := 0) (by omega))
            (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
            (termBelow_succ (termBelow_var (x := 11) (by omega)))
            (runLeO_cons_ne (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 12) (by omega))
              (termBelow_var (x := 13) (by omega)) (termBelow_succ (termBelow_var (x := 11) (by omega))) assumeHead))
  exact normLeO_congr (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 2) (by omega)) (eqSymm hEqS) (eqRefl _)
    (normLeO_cons (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))
      hRun (weakHead (weakHead assumeHead)) (weakHead assumeHead))

theorem normLeO_omegaPow_add_of_le {Γ : List Form} {μ b m s : Term}
    (hμ : TermBelow 800 μ) (hb : TermBelow 800 b) (hm : TermBelow 800 m) (hs : TermBelow 800 s)
    (hrμ : Prov Γ (IsRawE0 μ)) (hrb : Prov Γ (IsRawE0 b)) (hle : Prov Γ (LeO b (omegaPowO μ)))
    (h2m : Prov Γ (.le (.succ (.succ .zero)) m))
    (hnμ : Prov Γ (NormLeO μ m)) (hnb : Prov Γ (NormLeO b m))
    (hadd : Prov Γ (AddO (omegaPowO μ) b s)) : Prov Γ (NormLeO s m) := by
  have hi := inst0123 (Γ := Γ) normLeO_omegaPow_add_of_le_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _))))))))
    hμ hb hm hs
  simp only [Form.subst, form_subst_or, subst_le, consO_subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free μ 907 _ (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free μ 908 _ (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free μ 909 _ (termBelow_not_mem hμ (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m 909 _ (termBelow_not_mem hm (by omega))] at hi
  exact impE (impE (impE (impE (impE (impE (impE hi hrμ) hrb) hle) h2m) hnμ) hnb) hadd

theorem normLeO_one {Γ : List Form} {m : Term} (hm : TermBelow 800 m) (h1m : Prov Γ (.le (.succ .zero) m)) :
    Prov Γ (NormLeO oneO m) :=
  normLeO_omegaPow (termBelow_zeroO 800) hm h1m (normLeO_zero hm)

theorem normLeO_three {Γ : List Form} {m : Term} (hm : TermBelow 800 m)
    (h3m : Prov Γ (.le (.succ (.succ (.succ .zero))) m)) : Prov Γ (NormLeO threeO m) := by
  have h1 : Prov Γ (NormLeO oneO (.succ .zero)) := normLeO_one (termBelow_succ (termBelow_zero 800)) (leRefl _)
  have h2 : Prov Γ (NormLeO twoO (.succ (.succ .zero))) :=
    normLeO_addOne (termBelow_oneO 800) (termBelow_succ (termBelow_zero 800)) (termBelow_twoO 800) isRawE0_one h1
      (addO_cons_ge (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
        (termBelow_oneO 800) (orIL (eqRefl zeroO)) (addO_zero_left (termBelow_oneO 800)))
  have h3 : Prov Γ (NormLeO threeO (.succ (.succ (.succ .zero)))) :=
    normLeO_addOne (termBelow_twoO 800) (termBelow_succ (termBelow_succ (termBelow_zero 800))) (termBelow_threeO 800) isRawE0_two h2
      (addO_cons_ge (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
        (termBelow_twoO 800) (orIL (eqRefl zeroO))
        (addO_cons_ge (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
          (termBelow_oneO 800) (orIL (eqRefl zeroO)) (addO_zero_left (termBelow_oneO 800))))
  exact normLeO_mono (termBelow_threeO 800) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 800)))) hm
    isRawE0_three h3m h3

theorem normLeO_omega3 {Γ : List Form} {m : Term} (hm : TermBelow 800 m)
    (h3m : Prov Γ (.le (.succ (.succ (.succ .zero))) m)) : Prov Γ (NormLeO omega3O m) :=
  normLeO_omegaPow (termBelow_threeO 800) hm
    (leTransCtx (leOfLt (ltTransCtx (ltSuccSelf (.succ .zero)) (ltSuccSelf (.succ (.succ .zero))))) h3m)
    (normLeO_three hm h3m)

theorem addO_three_isCNF_closed :
    Derives (.all 0 (.all 1 (.imp (IsCNF (.var 0)) (.imp (AddO threeO (.var 0) (.var 1)) (IsCNF (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
  have hCtx : ∀ f ∈ [AddO threeO (.var 0) (.var 1), IsCNF (.var 0)], AllFreeBelow 2 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 2) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 2 (IsCNF (.var 1)) := allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 2) hCtx (by omega)) (freshInCtx_of_below (N := 2) hCtx (by omega))
    (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (isCNF_to_raw (termBelow_var (x := 0) (by omega)) (weakHead assumeHead)) ?_ ?_
  · haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (x := 1) (by omega))
      addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
        (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead))
    exact isCNF_congr (termBelow_threeO 800) (termBelow_var (x := 1) (by omega)) hEq isCNF_three
  · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 0) (.var 1), IsCNF (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (x := 10) (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 1) (by omega)) (addO_three_finite (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega))
          (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hCNF0 := isCNF_congr (termBelow_var (x := 0) (by omega))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) hA (weakHead (weakHead (weakHead assumeHead)))
      exact isCNF_congr
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 1) (by omega)) hEq
        (isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800)
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
          (orIL (eqRefl zeroO)) isCNF_zero
          (isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800)
            (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
            (orIL (eqRefl zeroO)) isCNF_zero
            (isCNF_cons_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))
              (orIL (eqRefl zeroO)) isCNF_zero hCNF0)))
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 1) (by omega))
        (addO_three_inf (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
          (termBelow_var (x := 1) (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact isCNF_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (eqTrans hA hEq)
        (weakHead (weakHead (weakHead assumeHead)))

theorem addO_three_isCNF {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hc : Prov Γ (IsCNF e)) (hadd : Prov Γ (AddO threeO e e')) : Prov Γ (IsCNF e') := by
  have hi := inst01 (Γ := Γ) addO_three_isCNF_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (isCNF_boundIn _))) he he'
  simp only [Form.subst,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact impE (impE hi hc) hadd

theorem addO_three_lt_of_ge_omega_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1))
      (.imp (LeO omegaO (.var 1)) (.imp (LtO (.var 0) (.var 1)) (.imp (AddO threeO (.var 0) (.var 2))
        (LtO (.var 2) (.var 1)))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_)))))))
  have hCtx : ∀ f ∈ [AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1), LeO omegaO (.var 1),
      IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 3 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 3) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 3))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_omegaO 3) (termBelow_var (by omega)) (termBelow_zero 3)))
            (allFreeBelow_eq (termBelow_omegaO 3) (termBelow_var (by omega)))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
          · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 3 (LtO (.var 2) (.var 1)) :=
    allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 3))
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 3) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 3) hCtx (by omega)) (freshInCtx_of_below (N := 3) hCtx (by omega))
    (allFreeBelow_not_mem (N := 3) hQ (by omega)) (allFreeBelow_not_mem (N := 3) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
  · haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (x := 2) (by omega))
      addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
        (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 2) (by omega))
        (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead))
    exact cmpO_congr (termBelow_threeO 800) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
      (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
      hEq (eqRefl _) (eqRefl .zero)
      (ltO_of_ltO_of_leO (termBelow_threeO 800) (termBelow_omegaO 800) (termBelow_var (x := 1) (by omega))
        (ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_twoO 800) (termBelow_oneO 800) (termBelow_zeroO 800)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
        (weakHead (weakHead (weakHead assumeHead))))
  · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 0) (.var 2), LtO (.var 0) (.var 1), LeO omegaO (.var 1),
        IsRawE0 (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (x := 10) (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 3) hQ (by omega)) (allFreeBelow_not_mem (N := 3) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 2) (by omega)) (addO_three_finite (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 2) (by omega))
          (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact cmpO_congr
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
        (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
        hEq (eqRefl _) (eqRefl .zero)
        (ltO_of_ltO_of_leO
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
          (termBelow_omegaO 800) (termBelow_var (x := 1) (by omega))
          (ltO_cons_intro_head (termBelow_zeroO 800)
            (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))))
            (termBelow_oneO 800) (termBelow_zeroO 800) (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 2) (by omega))
        (addO_three_inf (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
          (termBelow_var (x := 2) (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact cmpO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
        (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
        (eqTrans hA hEq) (eqRefl _) (eqRefl .zero) (weakHead (weakHead (weakHead assumeHead)))

theorem addO_three_lt_of_ge_omega {Γ : List Form} {e u e' : Term}
    (he : TermBelow 800 e) (hu : TermBelow 800 u) (he' : TermBelow 800 e')
    (hre : Prov Γ (IsRawE0 e)) (hru : Prov Γ (IsRawE0 u))
    (hge : Prov Γ (LeO omegaO u)) (hlt : Prov Γ (LtO e u)) (hadd : Prov Γ (AddO threeO e e')) :
    Prov Γ (LtO e' u) := by
  have hi := inst012 (Γ := Γ) addO_three_lt_of_ge_omega_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))
    he hu he'
  simp only [Form.subst, form_subst_or,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)), addO_subst (x := 2) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), addO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free u 908 _ (termBelow_not_mem hu (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hre) hru) hge) hlt) hadd

theorem normLeO_addThree_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (NormLeO (.var 0) (.var 1))
      (.imp (AddO threeO (.var 0) (.var 2)) (NormLeO (.var 2) (.succ (.succ (.succ (.var 1))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI (impI ?_)))))
  have hCtx : ∀ f ∈ [AddO threeO (.var 0) (.var 2), NormLeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 3 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 3) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 3 (NormLeO (.var 2) (.succ (.succ (.succ (.var 1))))) :=
    allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega))))))
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 3) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 3) hCtx (by omega)) (freshInCtx_of_below (N := 3) hCtx (by omega))
    (allFreeBelow_not_mem (N := 3) hQ (by omega)) (allFreeBelow_not_mem (N := 3) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead)) ?_ ?_
  · haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (x := 2) (by omega))
      addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
        (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 2) (by omega))
        (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead))
    exact normLeO_congr (termBelow_threeO 800) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
      (termBelow_var (x := 2) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
      hEq (eqRefl _)
      (normLeO_three (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (succLtSucc (succLtSucc (succLtSucc (zeroLe (.var 1))))))
  · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 0) (.var 2), NormLeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (x := 10) (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 3) hQ (by omega)) (allFreeBelow_not_mem (N := 3) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 2) (by omega)) (addO_three_finite (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 2) (by omega))
          (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hN0 := normLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega))
        hA (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      haveP hR0 := andEL (normLeO_cons_inv (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 1) (by omega)) hN0)
      haveP hN1 := normLeO_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
        (termBelow_succ (termBelow_var (x := 1) (by omega)))
        (runLeO_cons_eq (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega)) hR0)
        (normLeO_zero (termBelow_succ (termBelow_var (x := 1) (by omega))))
        (normLeO_mono (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
          (termBelow_var (x := 1) (by omega)) (termBelow_succ (termBelow_var (x := 1) (by omega)))
          (isRawE0_cons (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)) isRawE0_zero (andER (andER (weakHead assumeHead))))
          (leOfLt (ltSuccSelf (.var 1))) hN0)
      haveP hN2 := normLeO_cons (termBelow_zeroO 800)
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
        (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega))))
        (runLeO_cons_eq (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
          (termBelow_succ (termBelow_var (x := 1) (by omega)))
          (runLeO_cons_eq (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega)) hR0))
        (normLeO_zero (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (normLeO_mono (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
          (termBelow_succ (termBelow_var (x := 1) (by omega))) (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega))))
          (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
            isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)) isRawE0_zero (andER (andER (weakHead assumeHead)))))
          (leOfLt (ltSuccSelf (.succ (.var 1)))) hN1)
      haveP hN3 := normLeO_cons (termBelow_zeroO 800)
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (runLeO_cons_eq (termBelow_zeroO 800)
          (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega))))
          (runLeO_cons_eq (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
            (termBelow_succ (termBelow_var (x := 1) (by omega)))
            (runLeO_cons_eq (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega)) hR0)))
        (normLeO_zero (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega))))))
        (normLeO_mono (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega))))
          (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
          (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
            isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
              isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)) isRawE0_zero (andER (andER (weakHead assumeHead))))))
          (leOfLt (ltSuccSelf (.succ (.succ (.var 1))))) hN2)
      exact normLeO_congr
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (termBelow_var (x := 2) (by omega))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        hEq (eqRefl _) hN3
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 2) (by omega))
        (addO_three_inf (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
          (termBelow_var (x := 2) (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact normLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (termBelow_var (x := 2) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
        (eqTrans hA hEq) (eqRefl _)
        (normLeO_mono (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
          (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (leOfLt (ltTransCtx (ltSuccSelf (.var 1)) (ltTransCtx (ltSuccSelf (.succ (.var 1))) (ltSuccSelf (.succ (.succ (.var 1)))))))
          (weakHead (weakHead (weakHead assumeHead))))

theorem normLeO_addThree {Γ : List Form} {e m e' : Term}
    (he : TermBelow 800 e) (hm : TermBelow 800 m) (he' : TermBelow 800 e')
    (hre : Prov Γ (IsRawE0 e)) (hn : Prov Γ (NormLeO e m)) (hadd : Prov Γ (AddO threeO e e')) :
    Prov Γ (NormLeO e' (.succ (.succ (.succ m)))) := by
  have hi := inst012 (Γ := Γ) normLeO_addThree_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (addO_boundIn _ _ _) (normLeO_boundIn _ _))))
    he hm he'
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)), addO_subst (x := 2) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)), addO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free m 908 _ (termBelow_not_mem hm (by omega))] at hi
  exact impE (impE (impE hi hre) hn) hadd

/-- `Shift3O a b`: multiplies `a` on the left by `ω³` (`consO e r ↦ consO (3 + e) (Shift3O r)`). -/
def shift3Body : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT zeroO zeroO)))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pairT (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3)))))
        (.and (.pure (AddO threeO (.var hv0) (.var hv2)))
              (.req (pairT (.var hv1) (.var hv3)))))))))

theorem shift3Body_valid : shift3Body.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair valid_term_zero valid_term_zero), ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))
        (valid_term_cons (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_pure_horn addBody_valid
      (valid_term_pair3 (valid_term_cons valid_term_zero (valid_term_cons valid_term_zero (valid_term_cons valid_term_zero valid_term_zero)))
        (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
    valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def Shift3O (a b : Term) : Form := hornDerivable shift3Body (pairT a b)

theorem shift3O_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (a b s : Term) :
    (Shift3O a b).subst x s = Shift3O (a.subst x s) (b.subst x s) := by
  rw [Shift3O, hornDerivable_subst shift3Body_valid _ hx s, Code.pairT_subst]; rfl

theorem shift3O_boundIn (a b : Term) : AllBoundIn 800 906 (Shift3O a b) :=
  hornDerivable_boundIn shift3Body_valid _

theorem shift3_eval_subst (t : Term) :
    (shift3Body.eval (hornDerivable shift3Body)).subst hornV t =
      .or (.eq t (pairT zeroO zeroO))
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.eq t (pairT (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3))))
            (.and (AddO threeO (.var hv0) (.var hv2)) (Shift3O (.var hv1) (.var hv3)))))))) := by
  simp only [shift3Body, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, Code.pairT_subst, consO_subst, addO_subst (x := hornV) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega,
    show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  rfl

theorem shift3O_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha1 : TermBelow 800 a1) (hb1 : TermBelow 800 b1) (ha2 : TermBelow 800 a2) (hb2 : TermBelow 800 b2)
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) (h : Prov Γ (Shift3O a1 b1)) :
    Prov Γ (Shift3O a2 b2) :=
  hornDerivable_congr shift3Body_valid (termBelow_pairT ha1 hb1) (termBelow_pairT ha2 hb2) (pair_congr ha hb) h

theorem shift3O_zero {Γ : List Form} : Prov Γ (Shift3O zeroO zeroO) := by
  refine horn_intro shift3Body_valid (termBelow_pairT (termBelow_zeroO 800) (termBelow_zeroO 800)) ?_
  rw [shift3_eval_subst]; exact orIL (eqRefl _)

theorem shift3O_cons {Γ : List Form} {e r e' r' : Term}
    (he : TermBelow 800 e) (hr : TermBelow 800 r) (he' : TermBelow 800 e') (hr' : TermBelow 800 r')
    (hadd : Prov Γ (AddO threeO e e')) (hsh : Prov Γ (Shift3O r r')) :
    Prov Γ (Shift3O (consO e r) (consO e' r')) := by
  refine horn_intro shift3Body_valid (termBelow_pairT (termBelow_consO he hr) (termBelow_consO he' hr')) ?_
  rw [shift3_eval_subst]; refine orIR ?_
  have hB : ∀ a b c d, AllBoundIn 800 906 (.and (.eq (pairT (consO e r) (consO e' r')) (pairT (consO a b) (consO c d)))
      (.and (AddO threeO a c) (Shift3O b d))) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (addO_boundIn _ _ _) (shift3O_boundIn _ _))
  refine exI hv0 e _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)))) he) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    addO_subst (x := hv0) (Or.inl (by omega)), shift3O_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free e hv0 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv0 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free e' hv0 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free r' hv0 _ (termBelow_not_mem hr' (by omega))]
  refine exI hv1 r _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _))) hr) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    addO_subst (x := hv1) (Or.inl (by omega)), shift3O_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free e hv1 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv1 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free e' hv1 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free r' hv1 _ (termBelow_not_mem hr' (by omega))]
  refine exI hv2 e' _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)) he') ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    addO_subst (x := hv2) (Or.inl (by omega)), shift3O_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free e hv2 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv2 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free e' hv2 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free r' hv2 _ (termBelow_not_mem hr' (by omega))]
  refine exI hv3 r' _ (safe_of_boundIn_below (hB _ _ _ _) hr') ?_
  simp only [form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
    addO_subst (x := hv3) (Or.inl (by omega)), shift3O_subst (x := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free e hv3 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r hv3 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free e' hv3 _ (termBelow_not_mem he' (by omega)),
    term_subst_of_not_free r' hv3 _ (termBelow_not_mem hr' (by omega))]
  exact andI (eqRefl _) (andI hadd hsh)

theorem shift3O_cases {Γ : List Form} {a b : Term} {q : Form} (v1 v2 v3 v4 : Nat)
    (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hv : v1 < v2 ∧ v2 < v3 ∧ v3 < v4 ∧ v4 < 800)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hvΓ : FreshInCtx v1 Γ ∧ FreshInCtx v2 Γ ∧ FreshInCtx v3 Γ ∧ FreshInCtx v4 Γ)
    (hvq : v1 ∉ q.freeVars ∧ v2 ∉ q.freeVars ∧ v3 ∉ q.freeVars ∧ v4 ∉ q.freeVars)
    (hva : v1 ∉ a.vars ∧ v2 ∉ a.vars ∧ v3 ∉ a.vars ∧ v4 ∉ a.vars)
    (hvb : v1 ∉ b.vars ∧ v2 ∉ b.vars ∧ v3 ∉ b.vars ∧ v4 ∉ b.vars)
    (h : Prov Γ (Shift3O a b))
    (hZero : Prov (.and (.eq a zeroO) (.eq b zeroO) :: Γ) q)
    (hCons : Prov (.and (.eq a (consO (.var v1) (.var v2)))
                   (.and (.eq b (consO (.var v3) (.var v4)))
                   (.and (AddO threeO (.var v1) (.var v3)) (Shift3O (.var v2) (.var v4)))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim shift3Body_valid (termBelow_pairT ha hb) h
  rw [shift3_eval_subst] at he
  refine orE he ?_ ?_
  · exact cut (pair_inj assumeHead) (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hZero)
  · have hPnf : ∀ v, v < 800 → v ∉ a.vars → v ∉ b.vars →
        v ∉ (Form.and (.eq (pairT a b) (pairT (consO (.var hv0) (.var hv1)) (consO (.var hv2) (.var hv3))))
          (.and (AddO threeO (.var hv0) (.var hv2)) (Shift3O (.var hv1) (.var hv3)))).freeVars := fun v hv ha' hb' =>
      not_mem_freeVars_and (by simp [Form.freeVars, pairT_vars, consO_vars, Term.vars]; exact ⟨⟨ha', hb'⟩, ⟨by omega, by omega⟩, by omega, by omega⟩)
        (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
          (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)))
    refine exE4_as hv0 hv1 hv2 hv3 v1 v2 v3 v4 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (addO_boundIn _ _ _) (shift3O_boundIn _ _)))
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hΓLow hv0 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hΓLow hv1 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hΓLow hv2 (by omega)),
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (hΓLow hv3 (by omega))⟩
      ⟨allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega),
       allFreeBelow_not_mem hqLow (by omega), allFreeBelow_not_mem hqLow (by omega)⟩
      ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 (by omega) hva.1 hvb.1))))))))) hvΓ.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 (by omega) hva.2.1 hvb.2.1))))))))) hvΓ.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1))))))))) hvΓ.2.2.1,
       freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2))))))))) hvΓ.2.2.2⟩
      hvq ⟨hPnf v1 (by omega) hva.1 hvb.1, hPnf v2 (by omega) hva.2.1 hvb.2.1,
           hPnf v3 (by omega) hva.2.2.1 hvb.2.2.1, hPnf v4 (by omega) hva.2.2.2 hvb.2.2.2⟩ ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst, consO_subst,
      addO_subst (x := hv0) (Or.inl (by omega)), addO_subst (x := hv1) (Or.inl (by omega)),
      addO_subst (x := hv2) (Or.inl (by omega)), addO_subst (x := hv3) (Or.inl (by omega)),
      shift3O_subst (x := hv0) (Or.inl (by omega)), shift3O_subst (x := hv1) (Or.inl (by omega)),
      shift3O_subst (x := hv2) (Or.inl (by omega)), shift3O_subst (x := hv3) (Or.inl (by omega)),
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

theorem shift3O_total_closed : Derives (.all 0 (.imp (IsRawE0 (.var 0)) (.ex hv0 (Shift3O (.var 0) (.var hv0))))) := by
  let F := Form.imp (IsRawE0 (.var 0)) (.ex hv0 (Shift3O (.var 0) (.var hv0)))
  have hBF : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _)
    (allBoundIn_ex (by omega) (by omega) (shift3O_boundIn _ _)))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
    (allFreeBelow_ex fun z hz => by
      have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z hz)
      simp [Term.vars] at this; omega)
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  have hCtx : ∀ f ∈ [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 1 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
    · have he := List.mem_singleton.mp h1; subst he; exact hIHLow
  have hQ1 : AllFreeBelow 1 (.ex hv0 (Shift3O (.var 0) (.var hv0))) := allFreeBelow_ex fun z hz => by
    have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z hz)
    simp [Term.vars] at this; omega
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 1) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ1)
    (freshInCtx_of_below (N := 1) hCtx (by omega)) (freshInCtx_of_below (N := 1) hCtx (by omega))
    (allFreeBelow_not_mem (N := 1) hQ1 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
  · refine exI hv0 zeroO _ (safe_of_boundIn_below (shift3O_boundIn _ _) (termBelow_zeroO 800)) ?_
    simp only [shift3O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact shift3O_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800)
      (eqSymm assumeHead) (eqRefl _) shift3O_zero
  · haveP hAddEx := addO_total (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) isRawE0_three (andEL (andER assumeHead))
    have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine exE_as hv0 12 hAddEx (addO_boundIn _ _ _) (by omega)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
      (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars])) ?_
    simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ hv0 by omega]
    haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
    haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead assumeHead))) (termBelow_var (x := 11) (by omega)) hLt
    simp only [F, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
      isRawE0_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hIH
    haveP hShEx := impE hIH (andER (andER (weakHead assumeHead)))
    have hCtx13 : ∀ f ∈ [AddO threeO (.var 10) (.var 12),
        Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 13 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 13) (termBelow_var (by omega)) (termBelow_var (by omega)))
      · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
    refine exE_as hv0 13 hShEx (shift3O_boundIn _ _) (by omega)
      (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
      (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
      (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars])) ?_
    simp only [shift3O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ hv0 by omega]
    refine exI hv0 (consO (.var 12) (.var 13)) _
      (safe_of_boundIn_below (shift3O_boundIn _ _) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) ?_
    simp only [shift3O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact shift3O_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
      (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
      (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
      (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
      (shift3O_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (weakHead assumeHead) assumeHead)

theorem shift3O_total {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (hra : Prov Γ (IsRawE0 a)) :
    Prov Γ (.ex hv0 (Shift3O a (.var hv0))) := by
  have hi := inst0 (Γ := Γ) shift3O_total_closed (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_ex (by omega) (by omega) (shift3O_boundIn _ _))) ha
  simp only [Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hi
  exact impE hi hra

theorem shift3O_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (Shift3O (.var 0) (.var 1)) (.imp (Shift3O (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let F := Form.all 700 (.all 701 (.imp (Shift3O (.var 0) (.var 700)) (.imp (Shift3O (.var 0) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h1); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h2); simp [Term.vars] at this; omega
    · omega
    · omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_)))
    have hCtx : ∀ f ∈ [Shift3O (.var 0) (.var 701), Shift3O (.var 0) (.var 700),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by
      simp [Form.freeVars, Term.vars]; omega
    refine shift3O_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_
    · have hCtx2 : ∀ f ∈ [Form.and (.eq (.var 0) zeroO) (.eq (.var 700) zeroO),
          Shift3O (.var 0) (.var 701), Shift3O (.var 0) (.var 700),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega) (by simp [Form.freeVars, Term.vars]; omega)
        · exact hCtx f h1 v hv
      refine shift3O_cases 14 15 16 17 (termBelow_var (by omega)) (termBelow_var (by omega)) ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx2 f hf 14 (Or.inl (by omega)), fun f hf => hCtx2 f hf 15 (Or.inl (by omega)),
         fun f hf => hCtx2 f hf 16 (Or.inl (by omega)), fun f hf => hCtx2 f hf 17 (Or.inl (by omega))⟩
        ⟨hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega)), hQnf 16 (Or.inl (by omega)), hQnf 17 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (consO_ne_zero (.var 14) (.var 15)) (eqTrans (eqSymm (andEL assumeHead)) (andEL (weakHead assumeHead)))))
    · have hCtx2 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
          Shift3O (.var 0) (.var 701), Shift3O (.var 0) (.var 700),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      refine shift3O_cases 14 15 16 17 (termBelow_var (by omega)) (termBelow_var (by omega)) ⟨by omega, by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx2 f hf 14 (Or.inl (by omega)), fun f hf => hCtx2 f hf 15 (Or.inl (by omega)),
         fun f hf => hCtx2 f hf 16 (Or.inl (by omega)), fun f hf => hCtx2 f hf 17 (Or.inl (by omega))⟩
        ⟨hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega)), hQnf 16 (Or.inl (by omega)), hQnf 17 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE (consO_ne_zero (.var 10) (.var 11)) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead)))) ?_
      haveP hc := consO_inj (eqTrans (eqSymm (andEL (weakHead assumeHead))) (andEL assumeHead))
      haveP hEqE := addO_unique (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 16) (by omega))
        (andEL (andER (andER (weakHead assumeHead))))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 16) (by omega))
          (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 16) (by omega))
          (eqRefl _) (eqSymm (andEL hc)) (eqRefl _) (andEL (andER (andER assumeHead))))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, shift3O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 700 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
        (termBelow_var (x := 13) (by omega))) hIH
      simp only [Form.subst, shift3O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (11 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 17) _ (safe_of_boundIn_below
        (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _)))
        (termBelow_var (x := 17) (by omega))) hI1
      simp only [Form.subst, shift3O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (13 : Nat) ≠ 701 by omega] at hI2
      haveP hEqR := impE (impE hI2 (andER (andER (andER (weakHead assumeHead)))))
        (shift3O_congr (termBelow_var (x := 15) (by omega)) (termBelow_var (x := 17) (by omega))
          (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 17) (by omega))
          (eqSymm (andER hc)) (eqRefl _) (andER (andER (andER assumeHead))))
      exact eqTrans (andEL (andER (weakHead assumeHead))) (eqTrans (consO_congr hEqE hEqR) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, shift3O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, shift3O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem shift3O_unique {Γ : List Form} {a b1 b2 : Term}
    (ha : TermBelow 800 a) (hb1 : TermBelow 800 b1) (hb2 : TermBelow 800 b2)
    (h1 : Prov Γ (Shift3O a b1)) (h2 : Prov Γ (Shift3O a b2)) : Prov Γ (.eq b1 b2) := by
  have hi := inst012 (Γ := Γ) shift3O_unique_closed
    (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_eq _ _ _ _))) ha hb1 hb2
  simp only [Form.subst,
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)), shift3O_subst (x := 2) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)), shift3O_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b1 908 _ (termBelow_not_mem hb1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem shift3O_append_omega3_isCNF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsCNF (.var 0)) (.imp (Shift3O (.var 0) (.var 1))
      (.imp (AppendO (.var 1) omega3O (.var 2)) (.and (IsCNF (.var 1)) (IsCNF (.var 2))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsCNF (.var 0)) (.imp (Shift3O (.var 0) (.var 700))
    (.imp (AppendO (.var 700) omega3O (.var 701)) (.and (IsCNF (.var 700)) (IsCNF (.var 701)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3)
      simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars] at this; omega
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z < 1
      · omega
      · exact absurd h4 (not_mem_freeVars_and
          (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
          (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)))
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AppendO (.var 700) omega3O (.var 701), Shift3O (.var 0) (.var 700), IsCNF (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (.and (IsCNF (.var 700)) (IsCNF (.var 701))) :=
      allFreeBelow_and (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))) (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.and (IsCNF (.var 700)) (IsCNF (.var 701))).freeVars := fun v hv =>
      not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
    refine shift3O_cases 10 11 12 13 (termBelow_var (by omega)) (termBelow_var (by omega)) ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_
    · haveP hEqT := appendO_unique (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
        (appendO_zero (termBelow_omega3O 800))
        (appendO_congr (termBelow_var (x := 700) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
          (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
          (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact andI (isCNF_congr (termBelow_zeroO 800) (termBelow_var (x := 700) (by omega)) (eqSymm (andER assumeHead)) isCNF_zero)
        (isCNF_congr (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega)) hEqT (isCNF_omegaPow (termBelow_threeO 800) isCNF_three))
    · haveP hApp1 := appendO_congr (termBelow_var (x := 700) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
        (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
        (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
          AppendO (.var 700) omega3O (.var 701), Shift3O (.var 0) (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      refine appendO_cases 14 15 16 (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
        (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega)) ⟨by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx14 f hf 14 (Or.inl (by omega)), fun f hf => hCtx14 f hf 15 (Or.inl (by omega)),
         fun f hf => hCtx14 f hf 16 (Or.inl (by omega))⟩
        ⟨hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega)), hQnf 16 (Or.inl (by omega))⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
         by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
         by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        hApp1 (botE (negE (consO_ne_zero (.var 12) (.var 13)) (andEL assumeHead))) ?_
      haveP hcA := consO_inj (andEL assumeHead)
      haveP hAppR := appendO_congr (termBelow_var (x := 15) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
        (termBelow_var (x := 13) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
        (eqSymm (andER hcA)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hEq701 : .eq (.var 701) (consO (.var 12) (.var 16)) :=
        eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL hcA)) (eqRefl _))
      haveP hCNFa := isCNF_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
        (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      haveP hInvA := isCNF_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) hCNFa
      haveP hCNF12 := addO_three_isCNF (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))
        (andEL hInvA) (andEL (andER (andER (weakHead assumeHead))))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, isCNF_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 700 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _)))))))
        (termBelow_var (x := 13) (by omega))) hIH
      simp only [Form.subst, isCNF_subst (x := 700) (Or.inl (by omega)), shift3O_subst (x := 700) (Or.inl (by omega)),
        appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (11 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 16) _ (safe_of_boundIn_below
        (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _))))) (termBelow_var (x := 16) (by omega))) hI1
      simp only [Form.subst, isCNF_subst (x := 701) (Or.inl (by omega)), shift3O_subst (x := 701) (Or.inl (by omega)),
        appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (13 : Nat) ≠ 701 by omega] at hI2
      haveP hSub := impE (impE (impE hI2 (andER hInvA)) (andER (andER (andER (weakHead assumeHead))))) hAppR
      -- Split Shift3O 11 13 into 0 vs consO to prove IsCNF (consO 12 13) ∧ IsCNF (consO 12 16)
      have hCtx17 : ∀ f ∈ [Form.and (.eq (consO (.var 12) (.var 13)) (consO (.var 14) (.var 15)))
            (.and (.eq (.var 701) (consO (.var 14) (.var 16))) (AppendO (.var 15) omega3O (.var 16))),
          Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
          AppendO (.var 700) omega3O (.var 701), Shift3O (.var 0) (.var 700), IsCNF (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (17 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)))
        · exact hCtx14 f h1 v (by omega)
      refine shift3O_cases 17 18 19 20 (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 13) (by omega))
        ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx17 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx17 f hf 17 (Or.inl (by omega)), fun f hf => hCtx17 f hf 18 (Or.inl (by omega)),
         fun f hf => hCtx17 f hf 19 (Or.inl (by omega)), fun f hf => hCtx17 f hf 20 (Or.inl (by omega))⟩
        ⟨hQnf 17 (Or.inl (by omega)), hQnf 18 (Or.inl (by omega)), hQnf 19 (Or.inl (by omega)), hQnf 20 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andER (andER (andER (weakHead assumeHead)))) ?_ ?_
      · haveP hEq16 := appendO_unique (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
          (appendO_zero (termBelow_omega3O 800))
          (appendO_congr (termBelow_var (x := 13) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
            (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega)) (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead hAppR))
        haveP hGe3 := addO_three_ge (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))
          (isCNF_to_raw (termBelow_var (x := 10) (by omega)) (andEL (weakHead hInvA)))
          (andEL (andER (andER (weakHead (weakHead assumeHead)))))
        exact andI
          (isCNF_congr (termBelow_omegaPowO (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 700) (by omega))
            (eqTrans (consO_congr (eqRefl _) (eqSymm (andER assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
            (isCNF_omegaPow (termBelow_var (x := 12) (by omega)) (weakHead hCNF12)))
          (isCNF_congr (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_omega3O 800)) (termBelow_var (x := 701) (by omega))
            (eqTrans (consO_congr (eqRefl _) hEq16) (eqSymm (weakHead hEq701)))
            (isCNF_cons_cons (termBelow_var (x := 12) (by omega)) (termBelow_threeO 800) (termBelow_zeroO 800)
              (orE hGe3 (orIR assumeHead) (orIL (eqSymm assumeHead)))
              (weakHead hCNF12) (isCNF_omegaPow (termBelow_threeO 800) isCNF_three)))
      · -- 11 = consO 17 18, 13 = consO 19 20, AddO threeO 17 19
        haveP hLe17_10 := isCNF_cons_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 18) (by omega))
          (isCNF_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
            (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 18) (by omega))))
            (consO_congr (eqRefl _) (andEL assumeHead)) (weakHead hCNFa))
        haveP hCNF17 := andEL (isCNF_cons_inv (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 18) (by omega))
          (isCNF_congr (termBelow_var (x := 11) (by omega)) (termBelow_consO (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 18) (by omega)))
            (andEL assumeHead) (andER (weakHead hInvA))))
        haveP hLe19_12 : .or (.eq (.var 12) (.var 19)) (LtO (.var 19) (.var 12)) :=
          orE hLe17_10
            (orIL (addO_unique (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 19) (by omega))
              (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
              (addO_congr (termBelow_threeO 800) (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 19) (by omega))
                (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 19) (by omega))
                (eqRefl _) (eqSymm assumeHead) (eqRefl _) (andEL (andER (andER (weakHead assumeHead)))))))
            (orIR (addO_three_strictMono (termBelow_var (x := 17) (by omega)) (termBelow_var (x := 10) (by omega))
              (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 12) (by omega))
              (isCNF_to_raw (termBelow_var (x := 17) (by omega)) (weakHead hCNF17))
              (isCNF_to_raw (termBelow_var (x := 10) (by omega)) (andEL (weakHead (weakHead hInvA))))
              assumeHead (andEL (andER (andER (weakHead assumeHead))))
              (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))))
        haveP hCNF700 : IsCNF (.var 700) :=
          isCNF_congr (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 20) (by omega))))
            (termBelow_var (x := 700) (by omega))
            (eqTrans (consO_congr (eqRefl _) (eqSymm (andEL (andER assumeHead)))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
            (isCNF_cons_cons (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 20) (by omega))
              hLe19_12 (weakHead hCNF12)
              (isCNF_congr (termBelow_var (x := 13) (by omega)) (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 20) (by omega)))
                (andEL (andER assumeHead)) (andEL (weakHead hSub))))
        -- Unpack AppendO (consO 19 20) omega3O 16 -> 16 = consO 19 23
        haveP hApp19 := appendO_congr (termBelow_var (x := 13) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
          (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 20) (by omega))) (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega))
          (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead hAppR)
        have hCtx21 : ∀ f ∈ [Form.and (.eq (.var 11) (consO (.var 17) (.var 18)))
              (.and (.eq (.var 13) (consO (.var 19) (.var 20))) (.and (AddO threeO (.var 17) (.var 19)) (Shift3O (.var 18) (.var 20)))),
            Form.and (.eq (consO (.var 12) (.var 13)) (consO (.var 14) (.var 15)))
              (.and (.eq (.var 701) (consO (.var 14) (.var 16))) (AppendO (.var 15) omega3O (.var 16))),
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
              (.and (.eq (.var 700) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
            AppendO (.var 700) omega3O (.var 701), Shift3O (.var 0) (.var 700), IsCNF (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (21 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                  (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
          · exact hCtx17 f h1 v (by omega)
        refine appendO_cases 21 22 23 (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 20) (by omega)))
          (termBelow_omega3O 800) (termBelow_var (x := 16) (by omega)) ⟨by omega, by omega, by omega⟩
          (fun y hy f hf => hCtx21 f hf y (Or.inr hy)) hQlow
          ⟨fun f hf => hCtx21 f hf 21 (Or.inl (by omega)), fun f hf => hCtx21 f hf 22 (Or.inl (by omega)),
           fun f hf => hCtx21 f hf 23 (Or.inl (by omega))⟩
          ⟨hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega)), hQnf 23 (Or.inl (by omega))⟩
          ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
          ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
           by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
           by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          hApp19 (botE (negE (consO_ne_zero (.var 19) (.var 20)) (andEL assumeHead))) ?_
        haveP hEq16 : .eq (.var 16) (consO (.var 19) (.var 23)) :=
          eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL (consO_inj (andEL assumeHead)))) (eqRefl _))
        exact andI (weakHead hCNF700)
          (isCNF_congr (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 23) (by omega))))
            (termBelow_var (x := 701) (by omega))
            (eqTrans (consO_congr (eqRefl _) (eqSymm hEq16)) (eqSymm (weakHead (weakHead hEq701))))
            (isCNF_cons_cons (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 23) (by omega))
              (weakHead hLe19_12) (weakHead (weakHead hCNF12))
              (isCNF_congr (termBelow_var (x := 16) (by omega)) (termBelow_consO (termBelow_var (x := 19) (by omega)) (termBelow_var (x := 23) (by omega)))
                hEq16 (andER (weakHead (weakHead hSub))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_and, isCNF_subst (x := 700) (Or.inl (by omega)), shift3O_subst (x := 700) (Or.inl (by omega)),
    appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_and, isCNF_subst (x := 701) (Or.inl (by omega)), shift3O_subst (x := 701) (Or.inl (by omega)),
    appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem shift3O_append_omega3_isCNF {Γ : List Form} {a sa t : Term}
    (ha : TermBelow 800 a) (hsa : TermBelow 800 sa) (ht : TermBelow 800 t)
    (hc : Prov Γ (IsCNF a)) (hsh : Prov Γ (Shift3O a sa)) (happ : Prov Γ (AppendO sa omega3O t)) :
    Prov Γ (.and (IsCNF sa) (IsCNF t)) := by
  have hi := inst012 (Γ := Γ) shift3O_append_omega3_isCNF_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_and (isCNF_boundIn _) (isCNF_boundIn _))))) ha hsa ht
  simp only [Form.subst, form_subst_and,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)), shift3O_subst (x := 2) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)), shift3O_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free sa 908 _ (termBelow_not_mem hsa (by omega))] at hi
  exact impE (impE (impE hi hc) hsh) happ

theorem addO_three_isRawE0_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (AddO threeO (.var 0) (.var 1)) (IsRawE0 (.var 1)))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI (impI ?_)))
  have hCtx : ∀ f ∈ [AddO threeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 2 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 2) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 2 (IsRawE0 (.var 1)) := allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 2) hCtx (by omega)) (freshInCtx_of_below (N := 2) hCtx (by omega))
    (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead) ?_ ?_
  · haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_threeO 800) (termBelow_var (x := 1) (by omega))
      addO_three_zero (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
        (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
        (eqRefl _) assumeHead (eqRefl _) (weakHead assumeHead))
    exact isRawE0_congr (termBelow_threeO 800) (termBelow_var (x := 1) (by omega)) hEq isRawE0_three
  · have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (IsRawE0 (.var 10)) (IsRawE0 (.var 11))),
        AddO threeO (.var 0) (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))))
      · exact allFreeBelow_mono (by omega) (hCtx f h1)
    refine isRawE0_cases 12 13 (termBelow_var (x := 10) (by omega)) (by omega) (by omega) (by omega)
      (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
      (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
      (allFreeBelow_not_mem (N := 2) hQ (by omega)) (allFreeBelow_not_mem (N := 2) hQ (by omega))
      (by simp [Term.vars]) (by simp [Term.vars]) (andEL (andER assumeHead)) ?_ ?_
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 1) (by omega)) (addO_three_finite (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 1) (by omega))
          (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact isRawE0_congr
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))))
        (termBelow_var (x := 1) (by omega)) hEq
        (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))))
          isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))))
            isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)))
              isRawE0_zero (isRawE0_cons (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega)) isRawE0_zero (andER (andER (weakHead assumeHead)))))))
    · haveP hA := eqTrans (andEL (weakHead assumeHead)) (consO_congr (andEL assumeHead) (eqRefl _))
      haveP hEq := addO_unique (termBelow_threeO 800)
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 1) (by omega))
        (addO_three_inf (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 11) (by omega)))
        (addO_congr (termBelow_threeO 800) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
          (termBelow_threeO 800) (termBelow_consO (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 11) (by omega)))
          (termBelow_var (x := 1) (by omega)) (eqRefl _) hA (eqRefl _) (weakHead (weakHead assumeHead)))
      exact isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (eqTrans hA hEq)
        (weakHead (weakHead (weakHead assumeHead)))

theorem addO_three_isRawE0 {Γ : List Form} {e e' : Term} (he : TermBelow 800 e) (he' : TermBelow 800 e')
    (hr : Prov Γ (IsRawE0 e)) (hadd : Prov Γ (AddO threeO e e')) : Prov Γ (IsRawE0 e') := by
  have hi := inst01 (Γ := Γ) addO_three_isRawE0_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (addO_boundIn _ _ _) (isRawE0_boundIn _))) he he'
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact impE (impE hi hr) hadd

/-- Core ordinal gap lemma: `a < b → (ω³ · a) + ω³ ≤ ω³ · b`! -/
theorem shift3O_lt_imp_append_omega3_le_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) (.imp (LtO (.var 0) (.var 1))
      (.imp (Shift3O (.var 0) (.var 2)) (.imp (Shift3O (.var 1) (.var 3))
      (.imp (AppendO (.var 2) omega3O (.var 4)) (LeO (.var 4) (.var 3))))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.all 703
    (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 700)) (.imp (LtO (.var 0) (.var 700))
    (.imp (Shift3O (.var 0) (.var 701)) (.imp (Shift3O (.var 700) (.var 702))
    (.imp (AppendO (.var 701) omega3O (.var 703)) (LeO (.var 703) (.var 702)))))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
        (allBoundIn_imp (cmpO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | (h6 | h7))))), hne3⟩, hne2⟩, hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars cmpBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h4); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h5); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h6)
      simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars] at this; omega
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z = 702 ∨ z = 703 ∨ z < 1
      · omega
      · exact absurd h7 (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (by simp [Form.freeVars, Term.vars]; omega))
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI (impI ?_)))))))))
    have hCtx : ∀ f ∈ [AppendO (.var 701) omega3O (.var 703), Shift3O (.var 700) (.var 702), Shift3O (.var 0) (.var 701),
        LtO (.var 0) (.var 700), IsRawE0 (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
              · rcases List.mem_cons.mp h5 with rfl | h6
                · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
                · have he := List.mem_singleton.mp h6; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (LeO (.var 703) (.var 702)) :=
      allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 800)))
        (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LeO (.var 703) (.var 702)).freeVars := fun v hv =>
      not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (by simp [Form.freeVars, Term.vars]; omega)
    -- Split Shift3O 700 702 first: b = 0 contradicts a < b!
    refine shift3O_cases 10 11 12 13 (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead assumeHead) ?_ ?_
    · exact botE (negE (ltO_zero_neg (termBelow_var (x := 0) (by omega)))
        (cmpO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
          (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
          (eqRefl _) (andEL assumeHead) (eqRefl .zero) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    · -- b = consO 10 11, sb = consO 12 13, AddO threeO 10 12, Shift3O 11 13. Split Shift3O 0 701!
      have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 700) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 702) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
          AppendO (.var 701) omega3O (.var 703), Shift3O (.var 700) (.var 702), Shift3O (.var 0) (.var 701),
          LtO (.var 0) (.var 700), IsRawE0 (.var 700), IsRawE0 (.var 0),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      haveP hInvB := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (isRawE0_congr (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      refine shift3O_cases 14 15 16 17 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega))
        ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx14 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx14 f hf 14 (Or.inl (by omega)), fun f hf => hCtx14 f hf 15 (Or.inl (by omega)),
         fun f hf => hCtx14 f hf 16 (Or.inl (by omega)), fun f hf => hCtx14 f hf 17 (Or.inl (by omega))⟩
        ⟨hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega)), hQnf 16 (Or.inl (by omega)), hQnf 17 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
      · -- a = 0, sa = 0, t = omega3O = consO threeO zeroO ≤ consO 12 13 = sb
        haveP hEqT := appendO_unique (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega))
          (appendO_zero (termBelow_omega3O 800))
          (appendO_congr (termBelow_var (x := 701) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega))
            (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega))
            (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
        haveP hGe3 := addO_three_ge (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))
          (andEL (weakHead hInvB)) (andEL (andER (andER (weakHead assumeHead))))
        refine orE hGe3 ?_ ?_
        · exact orIL (cmpO_congr (termBelow_omega3O 800) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_zero 800)
            (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
            (weakHead hEqT) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) assumeHead))
        · refine casesNat 18 (.var 13) (by simp [Term.vars])
            (freshInCtx_cons (by simp [Form.freeVars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars])
              (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]))
                (fun f hf => hCtx14 f hf 18 (Or.inl (by omega)))))
            (hQnf 18 (Or.inl (by omega))) ?_ ?_
          · exact orIR (eqTrans (eqSymm (weakHead (weakHead hEqT)))
              (eqTrans (consO_congr (weakHead assumeHead) (eqSymm assumeHead))
                (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead))))))))
          · -- 13 = S 18; split Shift3O 11 13 -> 13 = consO 19 20, so 0 < 13!
            have hCtx19 : ∀ f ∈ [Form.eq (.var 13) (.succ (.var 18)), Form.eq threeO (.var 12),
                Form.and (.eq (.var 0) zeroO) (.eq (.var 701) zeroO),
                Form.and (.eq (.var 700) (consO (.var 10) (.var 11)))
                  (.and (.eq (.var 702) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
                AppendO (.var 701) omega3O (.var 703), Shift3O (.var 700) (.var 702), Shift3O (.var 0) (.var 701),
                LtO (.var 0) (.var 700), IsRawE0 (.var 700), IsRawE0 (.var 0),
                .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
                ∀ v, (19 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
              intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
              · simp [Form.freeVars, Term.vars]; omega
              · rcases List.mem_cons.mp h1 with rfl | h2
                · simp [Form.freeVars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega) (by simp [Form.freeVars, Term.vars]; omega)
                  · exact hCtx14 f h3 v (by omega)
            refine shift3O_cases 19 20 21 22 (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 13) (by omega))
              ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx19 f hf y (Or.inr hy)) hQlow
              ⟨fun f hf => hCtx19 f hf 19 (Or.inl (by omega)), fun f hf => hCtx19 f hf 20 (Or.inl (by omega)),
               fun f hf => hCtx19 f hf 21 (Or.inl (by omega)), fun f hf => hCtx19 f hf 22 (Or.inl (by omega))⟩
              ⟨hQnf 19 (Or.inl (by omega)), hQnf 20 (Or.inl (by omega)), hQnf 21 (Or.inl (by omega)), hQnf 22 (Or.inl (by omega))⟩
              ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
              ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
              (andER (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
              (botE (negE (succNeZero (.var 18)) (eqTrans (eqSymm (weakHead assumeHead)) (andER assumeHead)))) ?_
            exact orIL (cmpO_congr (termBelow_omega3O 800) (termBelow_consO (termBelow_threeO 800) (termBelow_var (x := 13) (by omega))) (termBelow_zero 800)
              (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
              (weakHead (weakHead (weakHead hEqT)))
              (eqTrans (consO_congr (weakHead (weakHead assumeHead)) (eqRefl _)) (eqSymm (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (eqRefl .zero)
              (ltO_cons_intro_tail (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 13) (by omega)) isRawE0_three
                (cmpO_congr (termBelow_zeroO 800) (termBelow_consO (termBelow_var (x := 21) (by omega)) (termBelow_var (x := 22) (by omega))) (termBelow_zero 800)
                  (termBelow_zeroO 800) (termBelow_var (x := 13) (by omega)) (termBelow_zero 800)
                  (eqRefl _) (eqSymm (andEL (andER assumeHead))) (eqRefl .zero)
                  (cmpO_zero_cons (termBelow_var (x := 21) (by omega)) (termBelow_var (x := 22) (by omega))))))
      · -- a = consO 14 15, sa = consO 16 17, AddO threeO 14 16, Shift3O 15 17
        haveP hApp16 := appendO_congr (termBelow_var (x := 701) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega))
          (termBelow_consO (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 17) (by omega))) (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega))
          (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
        have hCtx18 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 14) (.var 15)))
              (.and (.eq (.var 701) (consO (.var 16) (.var 17))) (.and (AddO threeO (.var 14) (.var 16)) (Shift3O (.var 15) (.var 17)))),
            Form.and (.eq (.var 700) (consO (.var 10) (.var 11)))
              (.and (.eq (.var 702) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
            AppendO (.var 701) omega3O (.var 703), Shift3O (.var 700) (.var 702), Shift3O (.var 0) (.var 701),
            LtO (.var 0) (.var 700), IsRawE0 (.var 700), IsRawE0 (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (18 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                  (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
          · exact hCtx14 f h1 v (by omega)
        refine appendO_cases 18 19 20 (termBelow_consO (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 17) (by omega)))
          (termBelow_omega3O 800) (termBelow_var (x := 703) (by omega)) ⟨by omega, by omega, by omega⟩
          (fun y hy f hf => hCtx18 f hf y (Or.inr hy)) hQlow
          ⟨fun f hf => hCtx18 f hf 18 (Or.inl (by omega)), fun f hf => hCtx18 f hf 19 (Or.inl (by omega)),
           fun f hf => hCtx18 f hf 20 (Or.inl (by omega))⟩
          ⟨hQnf 18 (Or.inl (by omega)), hQnf 19 (Or.inl (by omega)), hQnf 20 (Or.inl (by omega))⟩
          ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
          ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
           by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
           by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          hApp16 (botE (negE (consO_ne_zero (.var 16) (.var 17)) (andEL assumeHead))) ?_
        haveP hcA := consO_inj (andEL assumeHead)
        haveP hEq703 : .eq (.var 703) (consO (.var 16) (.var 20)) :=
          eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL hcA)) (eqRefl _))
        haveP hApp17 := appendO_congr (termBelow_var (x := 19) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 20) (by omega))
          (termBelow_var (x := 17) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 20) (by omega))
          (eqSymm (andER hcA)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
        haveP hInvA := isRawE0_cons_inv (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega))
          (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))
            (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        haveP hLtAB := cmpO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
          (termBelow_consO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_zero 800)
          (andEL (weakHead assumeHead)) (andEL (weakHead (weakHead assumeHead))) (eqRefl .zero)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        refine orE (ltO_cons_elim (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega))
            (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) hLtAB) ?_ ?_
        · -- 14 < 10 -> 16 < 12 -> consO 16 20 < consO 12 13
          haveP hLt16 := addO_three_strictMono (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 10) (by omega))
            (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 12) (by omega))
            (andEL (weakHead hInvA)) (andEL (weakHead (weakHead (weakHead hInvB)))) assumeHead
            (andEL (andER (andER (weakHead (weakHead assumeHead)))))
            (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          exact orIL (cmpO_congr (termBelow_consO (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 20) (by omega)))
            (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_zero 800)
            (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
            (eqSymm (weakHead hEq703)) (eqSymm (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl .zero)
            (ltO_cons_intro_head (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 20) (by omega))
              (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) hLt16))
        · -- 14 = 10 ∧ 15 < 11 -> 16 = 12, IH gives LeO 20 13
          haveP hEq16 := addO_unique (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 12) (by omega))
            (addO_congr (termBelow_threeO 800) (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 16) (by omega))
              (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 16) (by omega))
              (eqRefl _) (andEL assumeHead) (eqRefl _) (andEL (andER (andER (weakHead (weakHead assumeHead))))))
            (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          haveP hRaw12 := addO_three_isRawE0 (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))
            (andEL (weakHead (weakHead (weakHead hInvB))))
            (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          haveP hLt := ltRwR (.var 15) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 14) (.var 15))
          haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
            (termBelow_var (x := 15) (by omega)) hLt
          simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
            shift3O_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 0) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega,
            show (702 : Nat) ≠ 0 by omega, show (703 : Nat) ≠ 0 by omega] at hIH
          haveP hI0 := allE 700 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
              (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
                (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
                  (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))))))) (termBelow_var (x := 11) (by omega))) hIH
          simp only [Form.subst, form_subst_or, isRawE0_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
            shift3O_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
            show (703 : Nat) ≠ 700 by omega, show (15 : Nat) ≠ 700 by omega] at hI0
          haveP hI1 := allE 701 (.var 17) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
              (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
                (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
                  (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))))) (termBelow_var (x := 17) (by omega))) hI0
          simp only [Form.subst, form_subst_or, isRawE0_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
            shift3O_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
            show (15 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega] at hI1
          haveP hI2 := allE 702 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega)
              (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
                (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
                  (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))))) (termBelow_var (x := 13) (by omega))) hI1
          simp only [Form.subst, form_subst_or, isRawE0_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)),
            shift3O_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega, show (15 : Nat) ≠ 702 by omega,
            show (11 : Nat) ≠ 702 by omega, show (17 : Nat) ≠ 702 by omega] at hI2
          haveP hI3 := allE 703 (.var 20) _ (safe_of_boundIn_below
            (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
              (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
                (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))) (termBelow_var (x := 20) (by omega))) hI2
          simp only [Form.subst, form_subst_or, isRawE0_subst (x := 703) (Or.inl (by omega)), cmpO_subst (x := 703) (Or.inl (by omega)),
            shift3O_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
            Term.subst, ↓reduceIte, show (15 : Nat) ≠ 703 by omega, show (11 : Nat) ≠ 703 by omega,
            show (17 : Nat) ≠ 703 by omega, show (13 : Nat) ≠ 703 by omega] at hI3
          haveP hLe20 := impE (impE (impE (impE (impE (impE hI3 (andER (weakHead hInvA)))
            (andER (weakHead (weakHead (weakHead hInvB))))) (andER assumeHead))
            (andER (andER (andER (weakHead (weakHead assumeHead))))))
            (andER (andER (andER (weakHead (weakHead (weakHead assumeHead))))))) (weakHead hApp17)
          exact orE hLe20
            (orIL (cmpO_congr (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 20) (by omega)))
              (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_zero 800)
              (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
              (eqTrans (consO_congr (eqSymm (weakHead hEq16)) (eqRefl _)) (eqSymm (weakHead (weakHead hEq703))))
              (eqSymm (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (eqRefl .zero)
              (ltO_cons_intro_tail (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 20) (by omega)) (termBelow_var (x := 13) (by omega))
                (weakHead hRaw12) assumeHead)))
            (orIR (eqTrans (weakHead (weakHead hEq703))
              (eqTrans (consO_congr (weakHead hEq16) assumeHead)
                (eqSymm (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) ?_))))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
        (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_or, isRawE0_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    shift3O_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
    show (703 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
        (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_or, isRawE0_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
    shift3O_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
        (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))))) (termBelow_var (by omega))) h2
  simp only [Form.subst, form_subst_or, isRawE0_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)),
    shift3O_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega, show (0 : Nat) ≠ 702 by omega,
    show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))) (termBelow_var (by omega))) h3
  simp only [Form.subst, form_subst_or, isRawE0_subst (x := 703) (Or.inl (by omega)), cmpO_subst (x := 703) (Or.inl (by omega)),
    shift3O_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega,
    show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  exact h4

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

theorem shift3O_lt_imp_append_omega3_le {Γ : List Form} {a b sa sb t : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hsa : TermBelow 800 sa) (hsb : TermBelow 800 sb) (ht : TermBelow 800 t)
    (hra : Prov Γ (IsRawE0 a)) (hrb : Prov Γ (IsRawE0 b)) (hlt : Prov Γ (LtO a b))
    (hsha : Prov Γ (Shift3O a sa)) (hshb : Prov Γ (Shift3O b sb)) (happ : Prov Γ (AppendO sa omega3O t)) :
    Prov Γ (LeO t sb) := by
  have hi := inst01234 (Γ := Γ) shift3O_lt_imp_append_omega3_le_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))
    ha hb hsa hsb ht
  simp only [Form.subst, form_subst_or,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)), cmpO_subst (x := 4) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)), cmpO_subst (x := 910) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)),
    shift3O_subst (x := 2) (Or.inl (by omega)), shift3O_subst (x := 3) (Or.inl (by omega)), shift3O_subst (x := 4) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)),
    shift3O_subst (x := 908) (Or.inr (by omega)), shift3O_subst (x := 909) (Or.inr (by omega)), shift3O_subst (x := 910) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)),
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
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 910 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free sa 909 _ (termBelow_not_mem hsa (by omega)),
    term_subst_of_not_free sa 910 _ (termBelow_not_mem hsa (by omega)),
    term_subst_of_not_free sb 910 _ (termBelow_not_mem hsb (by omega))] at hi
  exact impE (impE (impE (impE (impE (impE hi hra) hrb) hlt) hsha) hshb) happ

theorem runLeO_shift3_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) (.imp (RunLeO (.var 1) (.var 0) (.var 2))
      (.imp (AddO threeO (.var 1) (.var 3)) (.imp (Shift3O (.var 0) (.var 4))
        (RunLeO (.var 3) (.var 4) (.var 2)))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.all 703
    (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 700)) (.imp (RunLeO (.var 700) (.var 0) (.var 701))
    (.imp (AddO threeO (.var 700) (.var 702)) (.imp (Shift3O (.var 0) (.var 703))
      (RunLeO (.var 702) (.var 703) (.var 701))))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
        (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _)
          (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | h6)))), hne3⟩, hne2⟩, hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z h4)
      simp [threeO, twoO, oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h5); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h6); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI ?_))))))))
    have hCtx : ∀ f ∈ [Shift3O (.var 0) (.var 703), AddO threeO (.var 700) (.var 702),
        RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
              · have he := List.mem_singleton.mp h5; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (RunLeO (.var 702) (.var 703) (.var 701)) :=
      allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (RunLeO (.var 702) (.var 703) (.var 701)).freeVars := fun v hv =>
      hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine shift3O_cases 10 11 12 13 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 703) (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · exact runLeO_congr (termBelow_var (x := 702) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 701) (by omega))
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 701) (by omega))
        (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (runLeO_zero (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 701) (by omega)))
    · haveP hInv0 := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      refine orE (em (.eq (.var 10) (.var 700))) ?_ ?_
      · haveP hEqE := addO_unique (termBelow_threeO 800) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 702) (by omega))
          (addO_congr (termBelow_threeO 800) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))
            (termBelow_threeO 800) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega))
            (eqRefl _) assumeHead (eqRefl _) (andEL (andER (andER (weakHead assumeHead)))))
          (weakHead (weakHead (weakHead assumeHead)))
        haveP hR1 := runLeO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 701) (by omega))
          (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hEx := runLeO_cons_eq_inv (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 701) (by omega)) hR1
        have hCtx14 : ∀ f ∈ [Form.eq (.var 10) (.var 700),
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
              (.and (.eq (.var 703) (consO (.var 12) (.var 13))) (.and (AddO threeO (.var 10) (.var 12)) (Shift3O (.var 11) (.var 13)))),
            Shift3O (.var 0) (.var 703), AddO threeO (.var 700) (.var 702),
            RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 700), IsRawE0 (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                  (not_mem_freeVars_and (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega))
                    (hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega))))
            · exact hCtx f h2 v (by omega)
        refine exE_as hv0 14 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (by omega)
          (fun f hf => hCtx14 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
          (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (hQnf 14 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
        simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
        haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (termBelow_var (x := 11) (by omega)) hLt
        simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
          addO_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega,
          show (702 : Nat) ≠ 0 by omega, show (703 : Nat) ≠ 0 by omega] at hIH
        haveP hI1 := allE 701 (.var 14) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
            (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
              (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _)))))))))
          (termBelow_var (x := 14) (by omega))) (allE_self 700 _ hIH)
        simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
          addO_subst (x := 701) (Or.inl (by omega)), shift3O_subst (x := 701) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
          show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
        haveP hI3 := allE 703 (.var 13) _ (safe_of_boundIn_below
          (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
            (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))
          (termBelow_var (x := 13) (by omega))) (allE_self 702 _ hI1)
        simp only [Form.subst, isRawE0_subst (x := 703) (Or.inl (by omega)), runLeO_subst (x := 703) (Or.inl (by omega)),
          addO_subst (x := 703) (Or.inl (by omega)), shift3O_subst (x := 703) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (11 : Nat) ≠ 703 by omega, show (700 : Nat) ≠ 703 by omega,
          show (14 : Nat) ≠ 703 by omega, show (702 : Nat) ≠ 703 by omega] at hI3
        haveP hR13 := impE (impE (impE (impE (impE hI3 (andER (weakHead (weakHead hInv0))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (andER assumeHead))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andER (andER (andER (weakHead (weakHead assumeHead)))))
        exact runLeO_congr (termBelow_var (x := 702) (by omega))
          (termBelow_consO (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 13) (by omega)))
          (termBelow_succ (termBelow_var (x := 14) (by omega)))
          (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 701) (by omega))
          (eqRefl _) (eqTrans (consO_congr (eqSymm (weakHead hEqE)) (eqRefl _)) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
          (eqSymm (andEL assumeHead))
          (runLeO_cons_eq (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 14) (by omega)) hR13)
      · -- 10 ≠ 700 -> 12 ≠ 702 by addO_three_strictMono + ltO_trichotomy
        haveP hNe12 : .neg (.eq (.var 12) (.var 702)) :=
          orE3 (ltO_trichotomy (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega))
              (andEL (weakHead hInv0)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (negI (negE (ltO_irrefl (termBelow_var (x := 12) (by omega)))
              (cmpO_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
                (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_zero 800)
                (eqRefl _) (eqSymm assumeHead) (eqRefl .zero)
                (addO_three_strictMono (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega))
                  (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 702) (by omega))
                  (andEL (weakHead (weakHead (weakHead hInv0))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                  (weakHead assumeHead) (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
                  (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
            (botE (negE (weakHead assumeHead) assumeHead))
            (negI (negE (ltO_irrefl (termBelow_var (x := 702) (by omega)))
              (cmpO_congr (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_zero 800)
                (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
                (eqRefl _) assumeHead (eqRefl .zero)
                (addO_three_strictMono (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 10) (by omega))
                  (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 12) (by omega))
                  (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                  (andEL (weakHead (weakHead (weakHead hInv0))))
                  (weakHead assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
                  (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead))))))))))
        exact runLeO_congr (termBelow_var (x := 702) (by omega))
          (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 701) (by omega))
          (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 701) (by omega))
          (eqRefl _) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 12) (by omega))
            (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 701) (by omega)) hNe12)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) ?_))))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    addO_subst (x := 700) (Or.inl (by omega)), shift3O_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
    show (703 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _)))))))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
    addO_subst (x := 701) (Or.inl (by omega)), shift3O_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
    addO_subst (x := 702) (Or.inl (by omega)), shift3O_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega, show (0 : Nat) ≠ 702 by omega,
    show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))
    (termBelow_var (by omega))) h3
  simp only [Form.subst, isRawE0_subst (x := 703) (Or.inl (by omega)), runLeO_subst (x := 703) (Or.inl (by omega)),
    addO_subst (x := 703) (Or.inl (by omega)), shift3O_subst (x := 703) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega,
    show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  exact h4

theorem runLeO_shift3 {Γ : List Form} {a e k e' sa : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hk : TermBelow 800 k) (he' : TermBelow 800 e') (hsa : TermBelow 800 sa)
    (hra : Prov Γ (IsRawE0 a)) (hre : Prov Γ (IsRawE0 e)) (hr : Prov Γ (RunLeO e a k))
    (hadd : Prov Γ (AddO threeO e e')) (hsh : Prov Γ (Shift3O a sa)) :
    Prov Γ (RunLeO e' sa k) := by
  have hi := inst01234 (Γ := Γ) runLeO_shift3_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (shift3O_boundIn _ _) (runLeO_boundIn _ _ _))))))
    ha he hk he' hsa
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)), runLeO_subst (x := 4) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)), runLeO_subst (x := 910) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)), addO_subst (x := 4) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)), addO_subst (x := 910) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)),
    shift3O_subst (x := 2) (Or.inl (by omega)), shift3O_subst (x := 3) (Or.inl (by omega)), shift3O_subst (x := 4) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)),
    shift3O_subst (x := 908) (Or.inr (by omega)), shift3O_subst (x := 909) (Or.inr (by omega)), shift3O_subst (x := 910) (Or.inr (by omega)),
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
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 910 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free e' 910 _ (termBelow_not_mem he' (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hra) hre) hr) hadd) hsh

theorem normLeO_shift3_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (NormLeO (.var 0) (.var 1))
      (.imp (Shift3O (.var 0) (.var 2)) (NormLeO (.var 2) (.succ (.succ (.succ (.var 1))))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsRawE0 (.var 0)) (.imp (NormLeO (.var 0) (.var 700))
    (.imp (Shift3O (.var 0) (.var 701)) (NormLeO (.var 701) (.succ (.succ (.succ (.var 700)))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (shift3O_boundIn _ _) (normLeO_boundIn _ _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars shift3Body_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [Shift3O (.var 0) (.var 701), NormLeO (.var 0) (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (NormLeO (.var 701) (.succ (.succ (.succ (.var 700))))) :=
      allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega))))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (NormLeO (.var 701) (.succ (.succ (.succ (.var 700))))).freeVars := fun v hv =>
      hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
    refine shift3O_cases 10 11 12 13 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega))
      ⟨by omega, by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · exact normLeO_congr (termBelow_zeroO 800) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (eqSymm (andER assumeHead)) (eqRefl _)
        (normLeO_zero (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega))))))
    · haveP hInv0 := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      haveP hN0 := normLeO_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 700) (by omega))
        (normLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)),
        shift3O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (normLeO_boundIn _ _))))
        (termBelow_var (x := 13) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
        shift3O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hN13 := impE (impE (impE hI1 (andER hInv0)) (andER (andER hN0))) (andER (andER (andER assumeHead)))
      haveP hN12 := normLeO_addThree (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega))
        (andEL hInv0) (andEL (andER hN0)) (andEL (andER (andER assumeHead)))
      haveP hRun3 := runLeO_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 701) (by omega))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (termBelow_var (x := 12) (by omega)) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (eqRefl _) (andEL (andER assumeHead)) (eqRefl _)
        (runLeO_shift3 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega))
          (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
          (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 701) (by omega))
          (weakHead (weakHead (weakHead assumeHead))) (andEL hInv0)
          (runLeO_mono (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega))
            (termBelow_var (x := 700) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
            (weakHead (weakHead (weakHead assumeHead)))
            (leOfLt (ltTransCtx (ltSuccSelf (.var 700)) (ltTransCtx (ltSuccSelf (.succ (.var 700))) (ltSuccSelf (.succ (.succ (.var 700)))))))
            (runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
              (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
              (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (andEL hN0)))
          (andEL (andER (andER assumeHead))) (weakHead assumeHead))
      exact normLeO_congr (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
        (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega)))))
        (eqSymm (andEL (andER assumeHead))) (eqRefl _)
        (normLeO_cons (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))
          (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 700) (by omega))))) hRun3 hN12 hN13)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (shift3O_boundIn _ _) (normLeO_boundIn _ _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
    shift3O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (normLeO_boundIn _ _))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
    shift3O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem normLeO_shift3 {Γ : List Form} {a m sa : Term}
    (ha : TermBelow 800 a) (hm : TermBelow 800 m) (hsa : TermBelow 800 sa)
    (hra : Prov Γ (IsRawE0 a)) (hn : Prov Γ (NormLeO a m)) (hsh : Prov Γ (Shift3O a sa)) :
    Prov Γ (NormLeO sa (.succ (.succ (.succ m)))) := by
  have hi := inst012 (Γ := Γ) normLeO_shift3_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (shift3O_boundIn _ _) (normLeO_boundIn _ _))))
    ha hm hsa
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)), shift3O_subst (x := 2) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)), shift3O_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free m 908 _ (termBelow_not_mem hm (by omega))] at hi
  exact impE (impE (impE hi hra) hn) hsh

theorem runLeO_append_omega3_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (IsRawE0 (.var 0)) (.imp (RunLeO (.var 1) (.var 0) (.var 2))
      (.imp (AppendO (.var 0) omega3O (.var 3)) (RunLeO (.var 1) (.var 3) (.succ (.var 2)))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (IsRawE0 (.var 0)) (.imp (RunLeO (.var 700) (.var 0) (.var 701))
    (.imp (AppendO (.var 0) omega3O (.var 702)) (RunLeO (.var 700) (.var 702) (.succ (.var 701))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨h1 | (h2 | (h3 | h4)), hne2⟩, hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3)
      simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars runLeBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [AppendO (.var 0) omega3O (.var 702), RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (RunLeO (.var 700) (.var 702) (.succ (.var 701))) :=
      allFreeBelow_horn runLeBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (RunLeO (.var 700) (.var 702) (.succ (.var 701))).freeVars := fun v hv =>
      hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 702) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · refine orE (em (.eq threeO (.var 700))) ?_ ?_
      · exact runLeO_congr (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800))
          (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqTrans (consO_congr (eqSymm assumeHead) (eqRefl zeroO)) (eqSymm (andER (weakHead assumeHead)))) (eqRefl _)
          (runLeO_cons_eq (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 701) (by omega))
            (runLeO_zero (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))))
      · exact runLeO_congr (termBelow_var (x := 700) (by omega)) (termBelow_omega3O 800) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqSymm (andER (weakHead assumeHead))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (x := 700) (by omega)) (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_succ (termBelow_var (x := 701) (by omega))) assumeHead)
    · refine orE (em (.eq (.var 10) (.var 700))) ?_ ?_
      · haveP hInv0 := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
            (andEL (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        haveP hR1 := runLeO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 701) (by omega))
          (eqRefl _) (eqTrans (andEL (weakHead assumeHead)) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
          (weakHead (weakHead (weakHead assumeHead)))
        haveP hEx := runLeO_cons_eq_inv (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 701) (by omega)) hR1
        have hCtx13 : ∀ f ∈ [Form.eq (.var 10) (.var 700),
            Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
              (.and (.eq (.var 702) (consO (.var 10) (.var 12))) (AppendO (.var 11) omega3O (.var 12))),
            AppendO (.var 0) omega3O (.var 702), RunLeO (.var 700) (.var 0) (.var 701), IsRawE0 (.var 0),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
                  (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)))
            · exact hCtx f h2 v (by omega)
        refine exE_as hv0 13 hEx (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _)) (by omega)
          (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
          (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))) ?_
        simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ hv0 by omega, show (11 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
        haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (consO_tail_lt (.var 10) (.var 11))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (termBelow_var (x := 11) (by omega)) hLt
        simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 0) (Or.inl (by omega)),
          appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
        haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
            (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (x := 13) (by omega))) (allE_self 700 _ hIH)
        simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
          appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
        haveP hI2 := allE 702 (.var 12) _ (safe_of_boundIn_below
          (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
          (termBelow_var (x := 12) (by omega))) hI1
        simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
          appendO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (13 : Nat) ≠ 702 by omega] at hI2
        haveP hR12 := impE (impE (impE hI2 (andER (weakHead hInv0))) (andER assumeHead))
          (andER (andER (weakHead (weakHead assumeHead))))
        exact runLeO_congr (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega)))
          (termBelow_succ (termBelow_succ (termBelow_var (x := 13) (by omega))))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqTrans (consO_congr (eqSymm (weakHead assumeHead)) (eqRefl _)) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
          (congrSucc (eqSymm (andEL assumeHead)))
          (runLeO_cons_eq (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_succ (termBelow_var (x := 13) (by omega))) hR12)
      · exact runLeO_congr (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)))
          (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega)))
          (eqRefl _) (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl _)
          (runLeO_cons_ne (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 10) (by omega))
            (termBelow_var (x := 12) (by omega)) (termBelow_succ (termBelow_var (x := 701) (by omega))) assumeHead)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
    appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, isRawE0_subst (x := 702) (Or.inl (by omega)), runLeO_subst (x := 702) (Or.inl (by omega)),
    appendO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem runLeO_append_omega3 {Γ : List Form} {s e k t : Term}
    (hs : TermBelow 800 s) (he : TermBelow 800 e) (hk : TermBelow 800 k) (ht : TermBelow 800 t)
    (hrs : Prov Γ (IsRawE0 s)) (hr : Prov Γ (RunLeO e s k)) (happ : Prov Γ (AppendO s omega3O t)) :
    Prov Γ (RunLeO e t (.succ k)) := by
  have hi := inst0123 (Γ := Γ) runLeO_append_omega3_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (runLeO_boundIn _ _ _))))
    hs he hk ht
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free s 907 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 908 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 909 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE (impE (impE hi hrs) hr) happ

theorem normLeO_append_omega3_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (.le (.succ (.succ (.succ .zero))) (.var 1))
      (.imp (NormLeO (.var 0) (.var 1)) (.imp (AppendO (.var 0) omega3O (.var 2))
        (NormLeO (.var 2) (.succ (.var 1)))))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsRawE0 (.var 0)) (.imp (.le (.succ (.succ (.succ .zero))) (.var 700))
    (.imp (NormLeO (.var 0) (.var 700)) (.imp (AppendO (.var 0) omega3O (.var 701)) (NormLeO (.var 701) (.succ (.var 700))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (normLeO_boundIn _ _)))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | (h4 | h5))), hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h4)
      simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h5); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI (impI ?_)))))
    have hCtx : ∀ f ∈ [AppendO (.var 0) omega3O (.var 701), NormLeO (.var 0) (.var 700), .le (.succ (.succ (.succ .zero))) (.var 700),
        IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · simp [Form.le, Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
            · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (NormLeO (.var 701) (.succ (.var 700))) :=
      allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (NormLeO (.var 701) (.succ (.var 700))).freeVars := fun v hv =>
      hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 701) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · exact normLeO_congr (termBelow_omega3O 800) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (eqSymm (andER assumeHead)) (eqRefl _)
        (normLeO_omega3 (termBelow_succ (termBelow_var (x := 700) (by omega)))
          (leTransCtx (weakHead (weakHead (weakHead assumeHead))) (leOfLt (ltSuccSelf (.var 700)))))
    · haveP hInv0 := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hN0 := normLeO_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 700) (by omega))
        (normLeO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
          (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead assumeHead)))
      haveP hRun := runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (eqRefl _) (andEL (andER assumeHead)) (eqRefl _)
        (runLeO_append_omega3 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (runLeO_congr (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 700) (by omega))
            (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
            (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (andEL hN0))
          (weakHead assumeHead))
      haveP hN10 := normLeO_mono (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (andEL hInv0) (leOfLt (ltSuccSelf (.var 700))) (andEL (andER hN0))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, subst_le, isRawE0_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (normLeO_boundIn _ _))))) (termBelow_var (x := 12) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
        appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hN12 := impE (impE (impE (impE hI1 (andER hInv0)) (weakHead (weakHead (weakHead assumeHead)))) (andER (andER hN0))) (andER (andER assumeHead))
      exact normLeO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 701) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
        (eqSymm (andEL (andER assumeHead))) (eqRefl _)
        (normLeO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_succ (termBelow_var (x := 700) (by omega)))
          hRun hN10 hN12)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (normLeO_boundIn _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
    appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (normLeO_boundIn _ _))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
    appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem normLeO_append_omega3 {Γ : List Form} {s m t : Term}
    (hs : TermBelow 800 s) (hm : TermBelow 800 m) (ht : TermBelow 800 t)
    (hrs : Prov Γ (IsRawE0 s)) (h3m : Prov Γ (.le (.succ (.succ (.succ .zero))) m))
    (hn : Prov Γ (NormLeO s m)) (happ : Prov Γ (AppendO s omega3O t)) :
    Prov Γ (NormLeO t (.succ m)) := by
  have hi := inst012 (Γ := Γ) normLeO_append_omega3_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (normLeO_boundIn _ _)))))
    hs hm ht
  simp only [Form.subst, subst_le,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 2) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)), normLeO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free s 907 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free s 908 _ (termBelow_not_mem hs (by omega)),
    term_subst_of_not_free m 908 _ (termBelow_not_mem hm (by omega))] at hi
  exact impE (impE (impE (impE hi hrs) h3m) hn) happ

theorem tauO_ge_omega_closed :
    Derives (.all 0 (.all 1 (.imp (TauO (.succ (.succ (.var 0))) (.var 1)) (LeO omegaO (.var 1))))) := by
  let P := Form.all 700 (.imp (TauO (.succ (.succ (.var 0))) (.var 700)) (LeO omegaO (.var 700)))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, form_subst_or, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      haveP hT2 : TauO (.succ (.succ .zero)) omegaO :=
        tauO_succ (termBelow_succ (termBelow_zero 800)) (termBelow_oneO 800)
          (tauO_succ (termBelow_zero 800) (termBelow_zeroO 800) tauO_zero)
      exact orIR (tauO_unique (termBelow_succ (termBelow_succ (termBelow_zero 800))) (termBelow_omegaO 800) (termBelow_var (x := 700) (by omega))
        hT2 assumeHead)
    · simp only [P, Form.subst, form_subst_or, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (by
        refine not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ f ∈ [TauO (.succ (.succ (.succ (.var 0)))) (.var 700),
          .all 700 (.imp (TauO (.succ (.succ (.var 0))) (.var 700)) (LeO omegaO (.var 700)))],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
            (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
            (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, omegaO, oneO, consO_vars, zeroO, Term.vars]; omega))
              (by simp [Form.freeVars, omegaO, oneO, consO_vars, zeroO, Term.vars]; omega))))
      have hQlow : AllFreeBelow 800 (LeO omegaO (.var 700)) :=
        allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_omegaO 800) (termBelow_var (by omega)) (termBelow_zero 800)))
          (allFreeBelow_eq (termBelow_omegaO 800) (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LeO omegaO (.var 700)).freeVars := fun v hv =>
        not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, omegaO, oneO, consO_vars, zeroO, Term.vars]; omega))
          (by simp [Form.freeVars, omegaO, oneO, consO_vars, zeroO, Term.vars]; omega)
      refine tauO_cases 10 11 (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 0) (by omega)))))
        (termBelow_var (x := 700) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
        (botE (negE (succNeZero (.succ (.succ (.var 0)))) (andEL assumeHead))) ?_
      haveP hEqK := succInj (andEL assumeHead)
      haveP hT11 := tauO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_succ (termBelow_succ (termBelow_var (x := 0) (by omega)))) (termBelow_var (x := 11) (by omega))
        (eqSymm hEqK) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := allE 700 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
        (termBelow_var (x := 11) (by omega))) (weakHead (weakHead assumeHead))
      simp only [Form.subst, form_subst_or, tauO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at hIH
      haveP hLe11 := impE hIH hT11
      haveP hLt1 := ltO_of_ltO_of_leO (termBelow_oneO 800) (termBelow_omegaO 800) (termBelow_var (x := 11) (by omega))
        (ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_zeroO 800)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800))) hLe11
      exact orIL (cmpO_congr (termBelow_omegaO 800) (termBelow_omegaPowO (termBelow_var (x := 11) (by omega))) (termBelow_zero 800)
        (termBelow_omegaO 800) (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
        (eqRefl _) (eqSymm (andEL (andER assumeHead))) (eqRefl .zero)
        (omegaPowO_lt_omegaPowO (termBelow_oneO 800) (termBelow_var (x := 11) (by omega)) hLt1))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_or, tauO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem tauO_ge_omega {Γ : List Form} {k u : Term} (hk : TermBelow 800 k) (hu : TermBelow 800 u)
    (ht : Prov Γ (TauO (.succ (.succ k)) u)) : Prov Γ (LeO omegaO u) := by
  have hi := inst01 (Γ := Γ) tauO_ge_omega_closed
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) hk hu
  simp only [Form.subst, form_subst_or,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega))] at hi
  exact impE hi ht

theorem shift3O_tau_lt_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (TauO (.succ (.succ (.succ (.var 1)))) (.var 2))
      (.imp (LtO (.var 0) (.var 2)) (.imp (Shift3O (.var 0) (.var 3))
      (.imp (AppendO (.var 3) omega3O (.var 4)) (LtO (.var 4) (.var 2)))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI (impI (impI ?_)))))))))
  have hCtx : ∀ f ∈ [AppendO (.var 3) omega3O (.var 4), Shift3O (.var 0) (.var 3), LtO (.var 0) (.var 2),
      TauO (.succ (.succ (.succ (.var 1)))) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omega3O 5) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn shift3Body_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 5))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_horn tauBody_valid (termBelow_pairT (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega))))) (termBelow_var (by omega)))
          · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ : AllFreeBelow 5 (LtO (.var 4) (.var 2)) :=
    allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 5))
  refine tauO_cases 10 11 (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))))
    (termBelow_var (x := 2) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 5) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 5) hCtx (by omega)) (freshInCtx_of_below (N := 5) hCtx (by omega))
    (allFreeBelow_not_mem (N := 5) hQ (by omega)) (allFreeBelow_not_mem (N := 5) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
    (weakHead (weakHead (weakHead assumeHead)))
    (botE (negE (succNeZero (.succ (.succ (.var 1)))) (andEL assumeHead))) ?_
  haveP hT11 := tauO_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))) (termBelow_var (x := 11) (by omega))
    (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
  haveP hGeW := tauO_ge_omega (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 11) (by omega)) hT11
  haveP hRaw11 := isCNF_to_raw (termBelow_var (x := 11) (by omega))
    (tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_var (x := 1) (by omega)))) (termBelow_var (x := 11) (by omega)) hT11)
  have hCtx12 : ∀ f ∈ [Form.and (.eq (.succ (.succ (.succ (.var 1)))) (.succ (.var 10)))
        (.and (.eq (.var 2) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11))),
      AppendO (.var 3) omega3O (.var 4), Shift3O (.var 0) (.var 3), LtO (.var 0) (.var 2),
      TauO (.succ (.succ (.succ (.var 1)))) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_and (allFreeBelow_eq (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_var (by omega))))) (termBelow_succ (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_omegaPowO (termBelow_var (by omega))))
          (allFreeBelow_horn tauBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))))
    · exact allFreeBelow_mono (by omega) (hCtx f h1)
  refine shift3O_cases 12 13 14 15 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))
    ⟨by omega, by omega, by omega, by omega⟩ (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
    ⟨freshInCtx_of_below (N := 12) hCtx12 (by omega), freshInCtx_of_below (N := 12) hCtx12 (by omega),
     freshInCtx_of_below (N := 12) hCtx12 (by omega), freshInCtx_of_below (N := 12) hCtx12 (by omega)⟩
    ⟨allFreeBelow_not_mem (N := 5) hQ (by omega), allFreeBelow_not_mem (N := 5) hQ (by omega),
     allFreeBelow_not_mem (N := 5) hQ (by omega), allFreeBelow_not_mem (N := 5) hQ (by omega)⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    (weakHead (weakHead assumeHead)) ?_ ?_
  · haveP hEq4 := appendO_unique (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega))
      (appendO_zero (termBelow_omega3O 800))
      (appendO_congr (termBelow_var (x := 3) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega))
        (termBelow_zeroO 800) (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega))
        (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
    haveP hLt3 := ltO_of_ltO_of_leO (termBelow_threeO 800) (termBelow_omegaO 800) (termBelow_var (x := 11) (by omega))
      (ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_twoO 800) (termBelow_oneO 800) (termBelow_zeroO 800)
        (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800))) (weakHead hGeW)
    exact cmpO_congr (termBelow_omega3O 800) (termBelow_omegaPowO (termBelow_var (x := 11) (by omega))) (termBelow_zero 800)
      (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_zero 800)
      hEq4 (eqSymm (andEL (andER (weakHead assumeHead)))) (eqRefl .zero)
      (omegaPowO_lt_omegaPowO (termBelow_threeO 800) (termBelow_var (x := 11) (by omega)) hLt3)
  · haveP hInv0 := isRawE0_cons_inv (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))
      (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
        (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    haveP hLtC := cmpO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_zero 800)
      (termBelow_consO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))
      (termBelow_omegaPowO (termBelow_var (x := 11) (by omega))) (termBelow_zero 800)
      (andEL assumeHead) (andEL (andER (weakHead assumeHead))) (eqRefl .zero)
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hLt12 : LtO (.var 12) (.var 11) :=
      orE (ltO_cons_elim (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))
          (termBelow_var (x := 11) (by omega)) (termBelow_zeroO 800) hLtC)
        assumeHead (botE (negE (ltO_zero_neg (termBelow_var (x := 13) (by omega))) (andER assumeHead)))
    haveP hLt14 := addO_three_lt_of_ge_omega (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 14) (by omega))
      (andEL hInv0) (weakHead hRaw11) (weakHead hGeW) hLt12 (andEL (andER (andER assumeHead)))
    haveP hApp14 := appendO_congr (termBelow_var (x := 3) (by omega)) (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega))
      (termBelow_consO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega))) (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega))
      (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
    have hCtx16 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 12) (.var 13)))
          (.and (.eq (.var 3) (consO (.var 14) (.var 15))) (.and (AddO threeO (.var 12) (.var 14)) (Shift3O (.var 13) (.var 15)))),
        Form.and (.eq (.succ (.succ (.succ (.var 1)))) (.succ (.var 10)))
          (.and (.eq (.var 2) (omegaPowO (.var 11))) (TauO (.var 10) (.var 11))),
        AppendO (.var 3) omega3O (.var 4), Shift3O (.var 0) (.var 3), LtO (.var 0) (.var 2),
        TauO (.succ (.succ (.succ (.var 1)))) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 16 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
            (allFreeBelow_and (allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_threeO 16) (termBelow_var (by omega)) (termBelow_var (by omega))))
              (allFreeBelow_horn shift3Body_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))))
      · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
    refine appendO_cases 16 17 18 (termBelow_consO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))
      (termBelow_omega3O 800) (termBelow_var (x := 4) (by omega)) ⟨by omega, by omega, by omega⟩
      (fun y hy => freshInCtx_of_below (N := 16) hCtx16 (by omega)) (allFreeBelow_mono (by omega) hQ)
      ⟨freshInCtx_of_below (N := 16) hCtx16 (by omega), freshInCtx_of_below (N := 16) hCtx16 (by omega),
       freshInCtx_of_below (N := 16) hCtx16 (by omega)⟩
      ⟨allFreeBelow_not_mem (N := 5) hQ (by omega), allFreeBelow_not_mem (N := 5) hQ (by omega),
       allFreeBelow_not_mem (N := 5) hQ (by omega)⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars],
       by simp [omega3O, threeO, twoO, oneO, consO_vars, zeroO, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      hApp14 (botE (negE (consO_ne_zero (.var 14) (.var 15)) (andEL assumeHead))) ?_
    haveP hEq4 : .eq (.var 4) (consO (.var 14) (.var 18)) :=
      eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL (consO_inj (andEL assumeHead)))) (eqRefl _))
    exact cmpO_congr (termBelow_consO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 18) (by omega)))
      (termBelow_omegaPowO (termBelow_var (x := 11) (by omega))) (termBelow_zero 800)
      (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_zero 800)
      (eqSymm hEq4) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl .zero)
      (ltO_cons_intro_head (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 18) (by omega))
        (termBelow_var (x := 11) (by omega)) (termBelow_zeroO 800) (weakHead hLt14))

theorem shift3O_tau_lt {Γ : List Form} {a k τ sa t : Term}
    (ha : TermBelow 800 a) (hk : TermBelow 800 k) (hτ : TermBelow 800 τ) (hsa : TermBelow 800 sa) (ht : TermBelow 800 t)
    (hra : Prov Γ (IsRawE0 a)) (htau : Prov Γ (TauO (.succ (.succ (.succ k))) τ))
    (hlt : Prov Γ (LtO a τ)) (hsh : Prov Γ (Shift3O a sa)) (happ : Prov Γ (AppendO sa omega3O t)) :
    Prov Γ (LtO t τ) := by
  have hi := inst01234 (Γ := Γ) shift3O_tau_lt_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_imp (shift3O_boundIn _ _) (allBoundIn_imp (appendO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))
    ha hk hτ hsa ht
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 2) (Or.inl (by omega)), tauO_subst (x := 3) (Or.inl (by omega)), tauO_subst (x := 4) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    tauO_subst (x := 908) (Or.inr (by omega)), tauO_subst (x := 909) (Or.inr (by omega)), tauO_subst (x := 910) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)), cmpO_subst (x := 4) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)), cmpO_subst (x := 910) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)),
    shift3O_subst (x := 2) (Or.inl (by omega)), shift3O_subst (x := 3) (Or.inl (by omega)), shift3O_subst (x := 4) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)),
    shift3O_subst (x := 908) (Or.inr (by omega)), shift3O_subst (x := 909) (Or.inr (by omega)), shift3O_subst (x := 910) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)),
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
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free τ 909 _ (termBelow_not_mem hτ (by omega)),
    term_subst_of_not_free τ 910 _ (termBelow_not_mem hτ (by omega)),
    term_subst_of_not_free sa 910 _ (termBelow_not_mem hsa (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hra) htau) hlt) hsh) happ

end PAKit.CNFPeel

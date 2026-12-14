import PAKit.BuchholzCloseF1

/-!
# Formula Closing (`CloseF`) — Part 2: Semantic & Rank Properties

Proves:
- `closeF_formOk`: `CloseF pol env f out → EnvOk vs env → FormOk vs out`
- `closeF_envEq`: `EnvEq e1 e2 → CloseF pol e1 f out → CloseF pol e2 f out`
- `closeF_notFreeFO`: `NotFreeFO x f → EnvAgreeExcept x e1 e2 → CloseF pol e1 f out → CloseF pol e2 f out`
- `negF_closeF`: `CloseF .zero env f a → CloseF (.succ .zero) env f b → NegF a b`
- `rankF_bin_inv`, `rankF_q_inv`, and `closeF_rankF_le`: `CloseF pol env f out → RankF out r → r ≤ f`
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

/-! ## 1. `closeF_formOk` -/

theorem closeF_formOk_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) (.imp (EnvOk (.var 4) (.var 1)) (FormOk (.var 4) (.var 3))))))))) := by
  let Q : Form := .all 705 (.imp (EnvOk (.var 705) (.var 1)) (FormOk (.var 705) (.var 3)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envOk_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (formOk_boundIn _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := envOk_boundIn (.var 705) (.var 1) 795 h; omega
    · have := formOk_boundIn (.var 705) (.var 3) 795 h; omega
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases envOk_freeVars (.var 705) (.var 1) z h1 with h | h <;> simp [Term.vars] at h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · have h := (pairT_vars (.var 705) (.var 3) z).mp (hornDerivable_freeVars formOkBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega)
  have hQ4AtEq : ∀ p e f o, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o →
      Q4At Q p e f o = .all 705 (.imp (EnvOk (.var 705) e) (FormOk (.var 705) o)) := fun p e f o hp he hf ho => by
    simp only [Q4At, Q, Form.subst,
      envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)),
      envOk_subst (z := 2) (by omega) (Or.inl (by omega)), envOk_subst (z := 3) (by omega) (Or.inl (by omega)),
      envOk_subst (z := 700) (by omega) (Or.inl (by omega)), envOk_subst (z := 701) (by omega) (Or.inl (by omega)),
      envOk_subst (z := 702) (by omega) (Or.inl (by omega)), envOk_subst (z := 703) (by omega) (Or.inl (by omega)),
      formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)),
      formOk_subst (z := 2) (Or.inl (by omega)), formOk_subst (z := 3) (Or.inl (by omega)),
      formOk_subst (z := 700) (Or.inl (by omega)), formOk_subst (z := 701) (Or.inl (by omega)),
      formOk_subst (z := 702) (Or.inl (by omega)), formOk_subst (z := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (701 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
      show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free e 702 f (termBelow_not_mem he (by omega)), term_subst_of_not_free e 703 o (termBelow_not_mem he (by omega))]
  have hUse : ∀ {Δ} {e o vs : Term}, TermBelow 700 e → TermBelow 700 o → TermBelow 800 vs →
      Prov Δ (.all 705 (.imp (EnvOk (.var 705) e) (FormOk (.var 705) o))) → Prov Δ (EnvOk vs e) → Prov Δ (FormOk vs o) := fun {Δ e o vs} he ho hvs hall hok => by
    have s := allE 705 vs _ (safe_of_boundIn_below (allBoundIn_imp (envOk_boundIn _ _) (formOk_boundIn _ _)) hvs) hall
    simp only [Form.subst, envOk_subst (z := 705) (by omega) (Or.inl (by omega)), formOk_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free e 705 vs (termBelow_not_mem he (by omega)), term_subst_of_not_free o 705 vs (termBelow_not_mem ho (by omega))] at s
    exact impE s hok
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed closeFBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeFBody.eval (fun u => .and (hornDerivable closeFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
              (.and (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF .zero (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
              (.and (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
              (.and (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
              (.and (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
        horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO k : Nat) (isLt negPol : Bool) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))] ((P4 Q).subst 0 (.var 1)) := fun tagO k isLt negPol hk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      exact foldBinR_formOk k isLt negPol hk (tbV8 705) (tbV8 13) (tbV8 14) (tbV8 15)
        (closeT_termOk (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 705) (andEL (andER (weakHead assumeHead))) assumeHead)
        (closeT_termOk (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 705) (andEL (andER (andER (weakHead assumeHead)))) assumeHead)
        (andER (andER (andER (weakHead assumeHead))))
    have hImpStep : ∀ (negPol : Bool) (outK : Nat)
        (hMk : ∀ {Δ} {vs a b}, TermBelow 800 vs → TermBelow 800 a → TermBelow 800 b → Prov Δ (FormOk vs a) → Prov Δ (FormOk vs b) → Prov Δ (FormOk vs (tagT outK (pairT a b)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hMk hEvk => by
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 13) (tbV8 14) (hUse (tbV7 10) (tbV7 13) (tbV8 705) (weakHead hIH1) assumeHead) (hUse (tbV7 10) (tbV7 14) (tbV8 705) (weakHead hIH2) assumeHead)
    have hNegStep : ∀ (negPol : Bool),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12)]
      exact hIH
    have hAllStep : ∀ (negPol : Bool) (outK : Nat)
        (hMk : ∀ {Δ} {vs x a}, TermBelow 800 vs → TermBelow 800 x → TermBelow 800 a → Prov Δ (FormOk (consL x vs) a) → Prov Δ (FormOk vs (tagT outK (pairT x a)))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hMk hEvk => by
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 13) (hUse (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 13) (termBelow_consL (tbV8 11) (tbV8 705)) (weakHead hIH) (envOk_bindVar (tbV8 705) (tbV8 11) (tbV8 10) assumeHead))
    rw [hEvEq] at hEv2 ⊢
    exact orE10_head
      (hAtomStep 0 2 false false (Or.inl rfl) (allFreeBelow_or_left hEv2))
      (hAtomStep 0 3 false true (Or.inr (Or.inl rfl)) (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      (hAtomStep 1 4 true false (Or.inr (Or.inr (Or.inl rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomStep 1 5 true true (Or.inr (Or.inr (Or.inr rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hImpStep false 7 formOk_or (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hImpStep true 6 formOk_and (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hNegStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hNegStep true (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hAllStep false 8 formOk_all (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hAllStep true 9 formOk_ex (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [EnvOk (.var 4) (.var 1), CloseF (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 1) (tbV7 3) (tbV8 4) (impE h3 (weakHead assumeHead)) assumeHead

theorem closeF_formOk {Γ : List Form} {pol env f out vs : Term}
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ho : TermBelow 800 out) (hvs : TermBelow 800 vs)
    (hc : Prov Γ (CloseF pol env f out)) (hok : Prov Γ (EnvOk vs env)) : Prov Γ (FormOk vs out) := by
  have hi := inst01234 (Γ := Γ) closeF_formOk_closed
    (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (envOk_boundIn _ _) (formOk_boundIn _ _))) hpol henv hf ho hvs
  simp only [Form.subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)),
    envOk_subst (z := 0) (by omega) (Or.inl (by omega)), envOk_subst (z := 1) (by omega) (Or.inl (by omega)), envOk_subst (z := 2) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 3) (by omega) (Or.inl (by omega)), envOk_subst (z := 4) (by omega) (Or.inl (by omega)),
    envOk_subst (z := 906) (by omega) (Or.inr (by omega)), envOk_subst (z := 907) (by omega) (Or.inr (by omega)), envOk_subst (z := 908) (by omega) (Or.inr (by omega)),
    envOk_subst (z := 909) (by omega) (Or.inr (by omega)), envOk_subst (z := 910) (by omega) (Or.inr (by omega)),
    formOk_subst (z := 0) (Or.inl (by omega)), formOk_subst (z := 1) (Or.inl (by omega)), formOk_subst (z := 2) (Or.inl (by omega)),
    formOk_subst (z := 3) (Or.inl (by omega)), formOk_subst (z := 4) (Or.inl (by omega)),
    formOk_subst (z := 906) (Or.inr (by omega)), formOk_subst (z := 907) (Or.inr (by omega)), formOk_subst (z := 908) (Or.inr (by omega)),
    formOk_subst (z := 909) (Or.inr (by omega)), formOk_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free pol 907 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 out (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 vs (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free env 908 f (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 910 vs (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 909 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 910 vs (termBelow_not_mem hf (by omega)), term_subst_of_not_free out 910 vs (termBelow_not_mem ho (by omega))] at hi
  exact impE (impE hi hc) hok

/-! ## 2. `closeF_envEq` -/

theorem closeF_envEq_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (EnvEq (.var 1) (.var 4)) (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) (CloseF (.var 0) (.var 4) (.var 2) (.var 3))))))))) := by
  let Q : Form := .all 705 (.imp (EnvEq (.var 1) (.var 705)) (CloseF (.var 0) (.var 705) (.var 2) (.var 3)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envEq_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h; omega
    · have := envEq_boundIn (.var 1) (.var 705) 795 h; omega
    · have := closeF_boundIn (.var 0) (.var 705) (.var 2) (.var 3) 795 h; omega
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2
    · rcases envEq_freeVars (.var 1) (.var 705) z h1 with h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h
    · have h := (pair4T_vars (.var 0) (.var 705) (.var 2) (.var 3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl
      exact Or.inr (by omega); exact Or.inl rfl; exact Or.inr (by omega); exact Or.inr (by omega)
  have hQ4AtEq : ∀ p e f o, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o →
      Q4At Q p e f o = .all 705 (.imp (EnvEq e (.var 705)) (CloseF p (.var 705) f o)) := fun p e f o hp he hf ho => by
    simp only [Q4At, Q, Form.subst,
      envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
      envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
      envEq_subst (z := 700) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 701) (by omega) (by omega) (Or.inl (by omega)),
      envEq_subst (z := 702) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 703) (by omega) (by omega) (Or.inl (by omega)),
      closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
      closeF_subst (z := 700) (Or.inl (by omega)), closeF_subst (z := 701) (Or.inl (by omega)), closeF_subst (z := 702) (Or.inl (by omega)), closeF_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free p 701 e (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 702 f (termBelow_not_mem hp (by omega)), term_subst_of_not_free p 703 o (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free e 702 f (termBelow_not_mem he (by omega)), term_subst_of_not_free e 703 o (termBelow_not_mem he (by omega)), term_subst_of_not_free f 703 o (termBelow_not_mem hf (by omega))]
  have hUse : ∀ {Δ} {p e1 f o e2 : Term}, TermBelow 700 p → TermBelow 700 e1 → TermBelow 700 f → TermBelow 700 o → TermBelow 800 e2 →
      Prov Δ (.all 705 (.imp (EnvEq e1 (.var 705)) (CloseF p (.var 705) f o))) → Prov Δ (EnvEq e1 e2) → Prov Δ (CloseF p e2 f o) := fun {Δ p e1 f o e2} hp he1 hf ho he2 hall heq => by
    have s := allE 705 e2 _ (safe_of_boundIn_below (allBoundIn_imp (envEq_boundIn _ _) (closeF_boundIn _ _ _ _)) he2) hall
    simp only [Form.subst, envEq_subst (z := 705) (by omega) (by omega) (Or.inl (by omega)), closeF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free p 705 e2 (termBelow_not_mem hp (by omega)), term_subst_of_not_free e1 705 e2 (termBelow_not_mem he1 (by omega)),
      term_subst_of_not_free f 705 e2 (termBelow_not_mem hf (by omega)), term_subst_of_not_free o 705 e2 (termBelow_not_mem ho (by omega))] at s
    exact impE s heq
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed closeFBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeFBody.eval (fun u => .and (hornDerivable closeFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
              (.and (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF .zero (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
              (.and (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
              (.and (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
              (.and (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
        horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO k : Nat) (isLt negPol : Bool)
        (hMk : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (CloseF (polTerm negPol) e (tagT tagO (pairT a b)) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))] ((P4 Q).subst 0 (.var 1)) := fun tagO k isLt negPol hMk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14) (tbV8 15)
        (closeT_envEq (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 705) (andEL (andER (weakHead assumeHead))) assumeHead)
        (closeT_envEq (tbV8 10) (tbV8 12) (tbV8 14) (tbV8 705) (andEL (andER (andER (weakHead assumeHead)))) assumeHead)
        (andER (andER (andER (weakHead assumeHead))))
    have hImpStep : ∀ (negPol : Bool) (outK : Nat)
        (hMk : ∀ {Δ} {e a b a' b'}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
          Prov Δ (CloseF (polTerm (!negPol)) e a a') → Prov Δ (CloseF (polTerm negPol) e b b') → Prov Δ (CloseF (polTerm negPol) e (impO a b) (tagT outK (pairT a' b')))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hMk hEvk => by
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 13) (tbV8 14)
        (hUse (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (tbV8 705) (weakHead hIH1) assumeHead)
        (hUse (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (tbV8 705) (weakHead hIH2) assumeHead)
    have hNegStep : ∀ (negPol : Bool)
        (hMk : ∀ {Δ} {e a o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 o → Prov Δ (CloseF (polTerm (!negPol)) e a o) → Prov Δ (CloseF (polTerm negPol) e (negO a) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hMk hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12)]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (hUse (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (tbV8 705) (weakHead hIH) assumeHead)
    have hAllStep : ∀ (negPol : Bool) (outK : Nat)
        (hMk : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
          Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') → Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT outK (pairT v a')))),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hMk hEvk => by
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      exact hMk (tbV8 705) (tbV8 11) (tbV8 12) (tbV8 13)
        (hUse (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (termBelow_consL (termBelow_bindVar (tbV8 11)) (tbV8 705))
          (weakHead hIH) (envEq_cons_bindVar (tbV8 11) (tbV8 10) (tbV8 705) assumeHead))
    rw [hEvEq] at hEv2 ⊢
    exact orE10_head
      (hAtomStep 0 2 false false closeF_eqn_pos (allFreeBelow_or_left hEv2))
      (hAtomStep 0 3 false true closeF_eqn_neg (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      (hAtomStep 1 4 true false closeF_ltn_pos (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomStep 1 5 true true closeF_ltn_neg (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hImpStep false 7 closeF_imp_pos (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hImpStep true 6 closeF_imp_neg (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hNegStep false closeF_neg_pos (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hNegStep true closeF_neg_neg (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hAllStep false 8 closeF_all_pos (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hAllStep true 9 closeF_all_neg (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [CloseF (.var 0) (.var 1) (.var 2) (.var 3), EnvEq (.var 1) (.var 4)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (tbV8 4) (impE h3 assumeHead) (weakHead assumeHead)

theorem closeF_envEq {Γ : List Form} {pol e1 e2 f out : Term}
    (hpol : TermBelow 800 pol) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hf : TermBelow 800 f) (ho : TermBelow 800 out)
    (heq : Prov Γ (EnvEq e1 e2)) (hc : Prov Γ (CloseF pol e1 f out)) : Prov Γ (CloseF pol e2 f out) := by
  have hi := inst01234 (Γ := Γ) closeF_envEq_closed
    (allBoundIn_imp (envEq_boundIn _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))) hpol he1 hf ho he2
  simp only [Form.subst,
    envEq_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envEq_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 4) (by omega) (by omega) (Or.inl (by omega)),
    envEq_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envEq_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    envEq_subst (z := 910) (by omega) (by omega) (Or.inr (by omega)),
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free pol 907 e1 (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 out (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 e2 (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free e1 908 f (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e1 909 out (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 910 e2 (termBelow_not_mem he1 (by omega)), term_subst_of_not_free f 909 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 910 e2 (termBelow_not_mem hf (by omega)), term_subst_of_not_free out 910 e2 (termBelow_not_mem ho (by omega))] at hi
  exact impE (impE hi heq) hc

/-! ## 3. `closeF_notFreeFO` -/

theorem closeF_notFreeFO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (NotFreeFO (.var 0) (.var 1))
        (.imp (EnvAgreeExcept (.var 0) (.var 3) (.var 4))
          (.imp (CloseF (.var 2) (.var 3) (.var 1) (.var 5)) (CloseF (.var 2) (.var 4) (.var 1) (.var 5))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.all 708
    (.imp (EnvAgreeExcept (.var 0) (.var 706) (.var 707))
      (.imp (CloseF (.var 705) (.var 706) (.var 1) (.var 708)) (CloseF (.var 705) (.var 707) (.var 1) (.var 708)))))))
  have hBQ : AllBoundIn 702 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h; omega; omega; omega; omega
    · have := envAgreeExcept_boundIn (.var 0) (.var 706) (.var 707) 795 h; omega
    · have := closeF_boundIn (.var 705) (.var 706) (.var 1) (.var 708) 795 h; omega
    · have := closeF_boundIn (.var 705) (.var 707) (.var 1) (.var 708) 795 h; omega
  have hQ2 : AllFreeBelow 2 Q := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with h1 | h2 | h3
    · rcases envAgreeExcept_freeVars (.var 0) (.var 706) (.var 707) z h1 with h | h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact absurd h hz.2
      · exact absurd h hz.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 1) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl
      exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pair4T_vars (.var 705) (.var 707) (.var 1) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl
      exact Or.inl rfl; exact absurd rfl hz.1.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
  have hQ2AtEq : ∀ x f, TermBelow 700 x → TermBelow 700 f →
      Q2At Q x f = .all 705 (.all 706 (.all 707 (.all 708
        (.imp (EnvAgreeExcept x (.var 706) (.var 707)) (.imp (CloseF (.var 705) (.var 706) f (.var 708)) (CloseF (.var 705) (.var 707) f (.var 708))))))) := fun x f hx hf => by
    simp only [Q2At, Q, Form.subst,
      envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
      envAgreeExcept_subst (z := 700) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 701) (by omega) (by omega) (Or.inl (by omega)),
      closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)),
      closeF_subst (z := 700) (Or.inl (by omega)), closeF_subst (z := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega,
      show (708 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 1 by omega, show (708 : Nat) ≠ 700 by omega, show (708 : Nat) ≠ 701 by omega,
      show (1 : Nat) ≠ 0 by omega, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 700 by omega,
      term_subst_of_not_free x 701 f (termBelow_not_mem hx (by omega))]
  have hUse : ∀ {Δ} {x f p e1 e2 o : Term}, TermBelow 700 x → TermBelow 700 f → TermBelow 706 p → TermBelow 707 e1 → TermBelow 708 e2 → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (EnvAgreeExcept x (.var 706) (.var 707))
        (.imp (CloseF (.var 705) (.var 706) f (.var 708)) (CloseF (.var 705) (.var 707) f (.var 708)))))))) →
      Prov Δ (EnvAgreeExcept x e1 e2) → Prov Δ (CloseF p e1 f o) → Prov Δ (CloseF p e2 f o) := fun {Δ x f p e1 e2 o} hx hf hp he1 he2 ho hall hag hc => by
    have s1 := allE 705 p _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))) hp) hall
    simp only [Form.subst, envAgreeExcept_subst (z := 705) (by omega) (by omega) (Or.inl (by omega)), closeF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega,
      term_subst_of_not_free x 705 p (termBelow_not_mem hx (by omega)), term_subst_of_not_free f 705 p (termBelow_not_mem hf (by omega))] at s1
    have s2 := allE 706 e1 _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))) he1) s1
    simp only [Form.subst, envAgreeExcept_subst (z := 706) (by omega) (by omega) (Or.inl (by omega)), closeF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega,
      term_subst_of_not_free x 706 e1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free f 706 e1 (termBelow_not_mem hf (by omega)),
      term_subst_of_not_free p 706 e1 (termBelow_not_mem hp (by omega))] at s2
    have s3 := allE 707 e2 _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (envAgreeExcept_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))) he2) s2
    simp only [Form.subst, envAgreeExcept_subst (z := 707) (by omega) (by omega) (Or.inl (by omega)), closeF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega,
      term_subst_of_not_free x 707 e2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free f 707 e2 (termBelow_not_mem hf (by omega)),
      term_subst_of_not_free p 707 e2 (termBelow_not_mem hp (by omega)), term_subst_of_not_free e1 707 e2 (termBelow_not_mem he1 (by omega))] at s3
    have s4 := allE 708 o _ (safe_of_boundIn_below (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))) ho) s3
    simp only [Form.subst, envAgreeExcept_subst (z := 708) (by omega) (by omega) (Or.inl (by omega)), closeF_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 708 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free f 708 o (termBelow_not_mem hf (by omega)),
      term_subst_of_not_free p 708 o (termBelow_not_mem hp (by omega)), term_subst_of_not_free e1 708 o (termBelow_not_mem he1 (by omega)),
      term_subst_of_not_free e2 708 o (termBelow_not_mem he2 (by omega))] at s4
    exact impE (impE s4 hag) hc
  have hInd : Derives (.all 0 (.all 1 (.imp (NotFreeFO (.var 0) (.var 1)) Q))) := by
    refine horn_ind2_closed notFreeFOBody_valid Q hBQ hQ795 hQ2 ?_
    have hEv2 := allFreeBelow_horn_ind_eval notFreeFOBody_valid (P2 Q) (p2_freeBelow1 hQ2) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P2 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P2 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P2 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P2 Q) 0 (.var 795) hm with ha | hb; have := p2_freeBelow1 hQ2 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((notFreeFOBody.eval (fun u => .and (hornDerivable notFreeFOBody u) (PAt 795 ((P2 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (eqnO (.var hv1) (.var hv2))))
              (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (ltnO (.var hv1) (.var hv2))))
              (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2)))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (impO (.var hv1) (.var hv2))))
              (.and (.and (NotFreeFO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1))))
                    (.and (NotFreeFO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2)))))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (negO (.var hv1))))
              (.and (NotFreeFO (.var hv0) (.var hv1)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv1)))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (pairT (.var hv0) (allO (.var hv0) (.var hv1)))) (IsFormO (.var hv1)))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (allO (.var hv1) (.var hv2))))
              (.and (.neg (.eq (.var hv1) (.var hv0))) (.and (NotFreeFO (.var hv0) (.var hv2)) (PAt 795 ((P2 Q).subst 0 (.var 795)) (pairT (.var hv0) (.var hv2))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold notFreeFOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, notFreeTO_subst (z := hornV) (Or.inl (by omega)), isFormO_subst (x := hornV) (Or.inl (by omega)),
        horn_subst notFreeFOBody_valid (x := hornV) (Or.inl (by omega)), NotFreeFO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P2 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p2_freeBelow1 hQ2 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P2 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p2_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO kPos kNeg : Nat) (isLt : Bool)
        (hkPos : (tagO = 0 ∧ kPos = 2 ∧ isLt = false ∧ false = false) ∨ (tagO = 0 ∧ kPos = 3 ∧ isLt = false ∧ false = true) ∨
                 (tagO = 1 ∧ kPos = 4 ∧ isLt = true ∧ false = false) ∨ (tagO = 1 ∧ kPos = 5 ∧ isLt = true ∧ false = true))
        (hkNeg : (tagO = 0 ∧ kNeg = 2 ∧ isLt = false ∧ true = false) ∨ (tagO = 0 ∧ kNeg = 3 ∧ isLt = false ∧ true = true) ∨
                 (tagO = 1 ∧ kNeg = 4 ∧ isLt = true ∧ true = false) ∨ (tagO = 1 ∧ kNeg = 5 ∧ isLt = true ∧ true = true))
        (hPos : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kPos isLt false a' b' o) → Prov Δ (CloseF .zero e (tagT tagO (pairT a b)) o))
        (hNeg : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kNeg isLt true a' b' o) → Prov Δ (CloseF (.succ .zero) e (tagT tagO (pairT a b)) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2)))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pairT (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2)))))
          (.and (NotFreeTO (.var hv0) (.var hv1)) (NotFreeTO (.var hv0) (.var hv2))))))] ((P2 Q).subst 0 (.var 1)) := fun tagO kPos kNeg isLt hkPos hkNeg hPos hNeg hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeTO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (notFreeTO_boundIn _ _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        notFreeTO_subst (z := hv0) (Or.inl (by omega)), notFreeTO_subst (z := hv1) (Or.inl (by omega)), notFreeTO_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega))) (ctxFreeBelow_mono (by omega) hCtx13))
      have hPolBranch : ∀ (negPol : Bool) (k : Nat)
          (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨ (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
                (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨ (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true))
          (hMk : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
            Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (CloseF (polTerm negPol) e (tagT tagO (pairT a b)) o)),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (tagT tagO (pairT (.var 11) (.var 12))) (.var 708) :: EnvAgreeExcept (.var 10) (.var 706) (.var 707) ::
            (.and (.eq (.var 1) (pairT (.var 10) (tagT tagO (pairT (.var 11) (.var 12))))) (.and (NotFreeTO (.var 10) (.var 11)) (NotFreeTO (.var 10) (.var 12)))) :: [])
            (CloseF (.var 705) (.var 707) (tagT tagO (pairT (.var 11) (.var 12))) (.var 708)) := fun negPol k hk hMk => by
        refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k isLt negPol hk (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708)
            (closeF_congr (tbV8 705) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708)
              (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
          (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))
            (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))) (termBelow_var (x := 708) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
            rcases hz.1 with h1 | h2 | h3
            · have h := (pair3T_vars (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (.var 706) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h <;> simp [Term.vars] at h
              · exact Or.inl h
              · exact absurd h hz.2
              · exact Or.inr (by omega)) ?_
        simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
          foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
          show (706 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 707) (termBelow_tagT tagO (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708)
          (tbV8 705) (tbV8 707) (termBelow_tagT tagO (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _)
          (hMk (tbV8 707) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711) (tbV8 708)
            (closeT_notFreeTO (tbV8 10) (tbV8 11) (tbV8 706) (tbV8 707) (tbV8 710) (andEL (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead (weakHead assumeHead))) (andEL assumeHead))
            (closeT_notFreeTO (tbV8 10) (tbV8 12) (tbV8 706) (tbV8 707) (tbV8 711) (andER (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER assumeHead)))
            (andER (andER assumeHead)))
      exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 11) (tbV8 12))) (tbV8 708) assumeHead)
        (hPolBranch false kPos hkPos hPos) (hPolBranch true kNeg hkNeg hNeg)
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head
      (hAtomStep 0 2 3 false (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) closeF_eqn_pos closeF_eqn_neg (allFreeBelow_or_left hEv2))
      (hAtomStep 1 4 5 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) closeF_ltn_pos closeF_ltn_neg (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      ?_ ?_ ?_ ?_
    · -- impO
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeFO_boundIn _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeFO_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        notFreeFO_subst (z := hv0) (Or.inl (by omega)), notFreeFO_subst (z := hv1) (Or.inl (by omega)), notFreeFO_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH1 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH1; rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH2
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_impO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega))) (ctxFreeBelow_mono (by omega) hCtx13))
      have hPolBranch : ∀ (negPol : Bool)
          (hMk : ∀ {Δ} {e a b a' b'}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
            Prov Δ (CloseF (polTerm (!negPol)) e a a') → Prov Δ (CloseF (polTerm negPol) e b b') →
            Prov Δ (CloseF (polTerm negPol) e (impO a b) (tagT (if negPol then 6 else 7) (pairT a' b')))),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (impO (.var 11) (.var 12)) (.var 708) :: EnvAgreeExcept (.var 10) (.var 706) (.var 707) :: _)
            (CloseF (.var 705) (.var 707) (impO (.var 11) (.var 12)) (.var 708)) := fun negPol hMk => by
        let outK : Nat := if negPol then 6 else 7
        refine exE2_low fb2 fb3 710 711 (closeF_imp_inv negPol (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708)
            (closeF_congr (tbV8 705) (tbV8 706) (termBelow_impO (tbV8 11) (tbV8 12)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_impO (tbV8 11) (tbV8 12)) (tbV8 708)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
          (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))
            (termBelow_impO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 708) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz.1 with h1 | h2 | rfl | rfl | rfl
            · have h := (pair4T_vars (polTerm (!negPol)) (.var 706) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
              simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair4T_vars (polTerm negPol) (.var 706) (.var 12) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
              simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · exact Or.inr (by omega)
            · exact Or.inl rfl
            · exact absurd rfl hz.2) ?_
        simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
          closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
          show (706 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 707) (termBelow_impO (tbV8 11) (tbV8 12)) (termBelow_tagT outK (termBelow_pairT (tbV8 710) (tbV8 711)))
          (tbV8 705) (tbV8 707) (termBelow_impO (tbV8 11) (tbV8 12)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER (andER assumeHead)))
          (hMk (tbV8 707) (tbV8 11) (tbV8 12) (tbV8 710) (tbV8 711)
            (hUse (tbV7 10) (tbV7 11) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710)
              (weakHead (weakHead (weakHead (weakHead hIH1)))) (weakHead (weakHead (weakHead assumeHead))) (andEL assumeHead))
            (hUse (tbV7 10) (tbV7 12) (termBelow_polTerm 706 negPol) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 711)
              (weakHead (weakHead (weakHead (weakHead hIH2)))) (weakHead (weakHead (weakHead assumeHead))) (andEL (andER assumeHead))))
      exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_impO (tbV8 11) (tbV8 12)) (tbV8 708) assumeHead)
        (hPolBranch false closeF_imp_pos) (hPolBranch true closeF_imp_neg)
    · -- negO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeFO_boundIn _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        notFreeFO_subst (z := hv0) (Or.inl (by omega)), notFreeFO_subst (z := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 11)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_negO (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_negO (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_)))))
      have hPolBranch : ∀ (negPol : Bool)
          (hMk : ∀ {Δ} {e a o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 o → Prov Δ (CloseF (polTerm (!negPol)) e a o) → Prov Δ (CloseF (polTerm negPol) e (negO a) o)),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (negO (.var 11)) (.var 708) :: EnvAgreeExcept (.var 10) (.var 706) (.var 707) :: _)
            (CloseF (.var 705) (.var 707) (negO (.var 11)) (.var 708)) := fun negPol hMk =>
        closeF_congr (termBelow_polTerm 800 negPol) (tbV8 707) (termBelow_negO (tbV8 11)) (tbV8 708)
          (tbV8 705) (tbV8 707) (termBelow_negO (tbV8 11)) (tbV8 708) (eqSymm assumeHead) (eqRefl _) (eqRefl _) (eqRefl _)
          (hMk (tbV8 707) (tbV8 11) (tbV8 708)
            (hUse (tbV7 10) (tbV7 11) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 708)
              (weakHead (weakHead (weakHead hIH))) (weakHead (weakHead assumeHead))
              (closeF_neg_inv negPol (tbV8 706) (tbV8 11) (tbV8 708)
                (closeF_congr (tbV8 705) (tbV8 706) (termBelow_negO (tbV8 11)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_negO (tbV8 11)) (tbV8 708)
                  assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))))
      exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_negO (tbV8 11)) (tbV8 708) assumeHead)
        (hPolBranch false closeF_neg_pos) (hPolBranch true closeF_neg_neg)
    · -- allO eq
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx12) (tbV7 10) (termBelow_allO (tbV7 10) (tbV7 11)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_allO (tbV7 10) (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_allO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega))) (ctxFreeBelow_mono (by omega) hCtx12))
      have hPolBranch : ∀ (negPol : Bool)
          (hMk : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
            Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') → Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT (if negPol then 9 else 8) (pairT v a')))),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (allO (.var 10) (.var 11)) (.var 708) :: EnvAgreeExcept (.var 10) (.var 706) (.var 707) :: _)
            (CloseF (.var 705) (.var 707) (allO (.var 10) (.var 11)) (.var 708)) := fun negPol hMk => by
        let outK : Nat := if negPol then 9 else 8
        refine exE1_low fb2 710 (closeF_all_inv negPol (tbV8 706) (tbV8 10) (tbV8 11) (tbV8 708)
            (closeF_congr (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 708)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
          (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))
            (termBelow_allO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 708) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 10)) (.var 706)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
              simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
        exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 707) (termBelow_allO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 710)))
          (tbV8 705) (tbV8 707) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
          (hMk (tbV8 707) (tbV8 10) (tbV8 11) (tbV8 710)
            (closeF_envEq (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 706)) (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 707)) (tbV8 11) (tbV8 710)
              (envAgreeExcept_cons_bindVar_eq_envEq (tbV8 10) (tbV8 706) (tbV8 707) (weakHead (weakHead (weakHead assumeHead)))) (andEL assumeHead)))
      exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 708) assumeHead)
        (hPolBranch false closeF_all_pos) (hPolBranch true closeF_all_neg)
    · -- allO ne
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (notFreeFO_boundIn _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        notFreeFO_subst (z := hv0) (Or.inl (by omega)), notFreeFO_subst (z := hv1) (Or.inl (by omega)), notFreeFO_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt2_use hBQ hQ795 hQ2 (tbV7 10) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER (andER assumeHead)))
      rw [hQ2AtEq _ _ (tbV7 10) (tbV7 12)] at hIH
      refine p2_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ2AtEq _ _ (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI ?_)))))
      have hCtx709 : CtxFreeBelow 709 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
          (termBelow_allO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 708) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_envAgreeExcept (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega))) (ctxFreeBelow_mono (by omega) hCtx13))
      have hPolBranch : ∀ (negPol : Bool)
          (hMk : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
            Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') → Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT (if negPol then 9 else 8) (pairT v a')))),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (allO (.var 11) (.var 12)) (.var 708) :: EnvAgreeExcept (.var 10) (.var 706) (.var 707) :: _)
            (CloseF (.var 705) (.var 707) (allO (.var 11) (.var 12)) (.var 708)) := fun negPol hMk => by
        let outK : Nat := if negPol then 9 else 8
        refine exE1_low fb2 710 (closeF_all_inv negPol (tbV8 706) (tbV8 11) (tbV8 12) (tbV8 708)
            (closeF_congr (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 11) (tbV8 12)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_allO (tbV8 11) (tbV8 12)) (tbV8 708)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
          (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 707) (by omega))
            (termBelow_allO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 708) (by omega))))
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 11)) (.var 706)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
              simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (11 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
        exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 707) (termBelow_allO (tbV8 11) (tbV8 12)) (termBelow_tagT outK (termBelow_pairT (tbV8 11) (tbV8 710)))
          (tbV8 705) (tbV8 707) (termBelow_allO (tbV8 11) (tbV8 12)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
          (hMk (tbV8 707) (tbV8 11) (tbV8 12) (tbV8 710)
            (hUse (tbV7 10) (tbV7 12) (termBelow_polTerm 706 negPol)
              (termBelow_consL (termBelow_bindVar (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 706) (by omega)))
              (termBelow_consL (termBelow_bindVar (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega)))
              (tbV8 710) (weakHead (weakHead (weakHead (weakHead hIH))))
              (envAgreeExcept_cons_bindVar (tbV8 10) (tbV8 11) (tbV8 706) (tbV8 707) (weakHead (weakHead (weakHead assumeHead)))) (andEL assumeHead)))
      exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 11) (tbV8 12)) (tbV8 708) assumeHead)
        (hPolBranch false closeF_all_pos) (hPolBranch true closeF_all_neg)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
  have h0 := allE (Γ := [CloseF (.var 2) (.var 3) (.var 1) (.var 5), EnvAgreeExcept (.var 0) (.var 3) (.var 4), NotFreeFO (.var 0) (.var 1)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  exact hUse (tbV7 0) (tbV7 1) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (tbV8 5)
    (impE h1 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem closeF_notFreeFO {Γ : List Form} {x f pol e1 e2 out : Term}
    (hx : TermBelow 800 x) (hf : TermBelow 800 f) (hpol : TermBelow 800 pol) (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (ho : TermBelow 800 out)
    (hnf : Prov Γ (NotFreeFO x f)) (hag : Prov Γ (EnvAgreeExcept x e1 e2)) (hc : Prov Γ (CloseF pol e1 f out)) : Prov Γ (CloseF pol e2 f out) := by
  have hi := inst012345 (Γ := Γ) closeF_notFreeFO_closed
    (allBoundIn_imp (notFreeFO_boundIn _ _) (allBoundIn_imp (envAgreeExcept_boundIn _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))))
    hx hf hpol he1 he2 ho
  simp only [Form.subst,
    notFreeFO_subst (z := 0) (Or.inl (by omega)), notFreeFO_subst (z := 1) (Or.inl (by omega)), notFreeFO_subst (z := 2) (Or.inl (by omega)),
    notFreeFO_subst (z := 3) (Or.inl (by omega)), notFreeFO_subst (z := 4) (Or.inl (by omega)), notFreeFO_subst (z := 5) (Or.inl (by omega)),
    notFreeFO_subst (z := 906) (Or.inr (by omega)), notFreeFO_subst (z := 907) (Or.inr (by omega)), notFreeFO_subst (z := 908) (Or.inr (by omega)),
    notFreeFO_subst (z := 909) (Or.inr (by omega)), notFreeFO_subst (z := 910) (Or.inr (by omega)), notFreeFO_subst (z := 911) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 0) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 1) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 2) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 3) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 4) (by omega) (by omega) (Or.inl (by omega)), envAgreeExcept_subst (z := 5) (by omega) (by omega) (Or.inl (by omega)),
    envAgreeExcept_subst (z := 906) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 907) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 908) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 909) (by omega) (by omega) (Or.inr (by omega)),
    envAgreeExcept_subst (z := 910) (by omega) (by omega) (Or.inr (by omega)), envAgreeExcept_subst (z := 911) (by omega) (by omega) (Or.inr (by omega)),
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)), closeF_subst (z := 5) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)), closeF_subst (z := 911) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free x 907 f (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 pol (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 e1 (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 910 e2 (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free f 908 pol (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 909 e1 (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 910 e2 (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 911 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free pol 909 e1 (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 e2 (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 911 out (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free e1 910 e2 (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e1 911 out (termBelow_not_mem he1 (by omega)), term_subst_of_not_free e2 911 out (termBelow_not_mem he2 (by omega))] at hi
  exact impE (impE (impE hi hnf) hag) hc

/-! ## 4. `negF_closeF` -/

theorem negF_closeF_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (CloseF .zero (.var 0) (.var 1) (.var 2))
        (.imp (CloseF (.succ .zero) (.var 0) (.var 1) (.var 3)) (NegF (.var 2) (.var 3)))))))) := by
  let P : Form := .all 705 (.all 706 (.all 707
    (.imp (CloseF .zero (.var 705) (.var 0) (.var 706))
      (.imp (CloseF (.succ .zero) (.var 705) (.var 0) (.var 707)) (NegF (.var 706) (.var 707))))))
  have hBP : AllBoundIn 700 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _))))))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    simp only [P, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h; omega; omega; omega
    · have := closeF_boundIn .zero (.var 705) (.var 0) (.var 706) 795 h; omega
    · have := closeF_boundIn (.succ .zero) (.var 705) (.var 0) (.var 707) 795 h; omega
    · have := negF_boundIn (.var 706) (.var 707) 795 h; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1 with h1 | h2 | h3
    · have h := (pair4T_vars .zero (.var 705) (.var 0) (.var 706) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.2
    · have h := (pair4T_vars (.succ .zero) (.var 705) (.var 0) (.var 707) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pairT_vars (.var 706) (.var 707) z).mp (hornDerivable_freeVars negFBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact absurd rfl hz.2; exact absurd rfl hz.1.2
  have hPSub : ∀ f, TermBelow 700 f → P.subst 0 f = .all 705 (.all 706 (.all 707
      (.imp (CloseF .zero (.var 705) f (.var 706)) (.imp (CloseF (.succ .zero) (.var 705) f (.var 707)) (NegF (.var 706) (.var 707)))))) := fun f hf => by
    simp only [P, Form.subst, closeF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 0 by omega]
  have hUse : ∀ {Δ} {f e a b : Term}, TermBelow 700 f → TermBelow 706 e → TermBelow 800 a → 707 ∉ a.vars → TermBelow 800 b →
      Prov Δ (.all 705 (.all 706 (.all 707 (.imp (CloseF .zero (.var 705) f (.var 706)) (.imp (CloseF (.succ .zero) (.var 705) f (.var 707)) (NegF (.var 706) (.var 707))))))) →
      Prov Δ (CloseF .zero e f a) → Prov Δ (CloseF (.succ .zero) e f b) → Prov Δ (NegF a b) := fun {Δ f e a b} hf he ha ha707 hb hall h1 h2 => by
    have s1 := allE 705 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _)))))) he) hall
    simp only [Form.subst, closeF_subst (z := 705) (Or.inl (by omega)), negF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, term_subst_of_not_free f 705 e (termBelow_not_mem hf (by omega))] at s1
    have s2 := allE 706 a _ (safe_of_not_bound fun z hz hm => by
      simp only [boundVars, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | h1' | h2' | h3'
      · exact ha707 hm
      · have := closeF_boundIn .zero e f (.var 706) z h1'; have := ha z hm; omega
      · have := closeF_boundIn (.succ .zero) e f (.var 707) z h2'; have := ha z hm; omega
      · have := negF_boundIn (.var 706) (.var 707) z h3'; have := ha z hm; omega) s1
    simp only [Form.subst, closeF_subst (z := 706) (Or.inl (by omega)), negF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, term_subst_of_not_free f 706 a (termBelow_not_mem hf (by omega)), term_subst_of_not_free e 706 a (termBelow_not_mem he (by omega))] at s2
    have s3 := allE 707 b _ (safe_of_boundIn_below (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (negF_boundIn _ _))) hb) s2
    simp only [Form.subst, closeF_subst (z := 707) (Or.inl (by omega)), negF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free f 707 b (termBelow_not_mem hf (by omega)), term_subst_of_not_free e 707 b (termBelow_not_mem he (by omega)),
      term_subst_of_not_free a 707 b ha707] at s3
    exact impE (impE s3 h1) h2
  have hInd : Derives (.all 0 (.imp (IsFormO (.var 0)) P)) := by
    refine horn_ind_closed isFormOBody_valid P hBP hP795 hP1 ?_
    have hEv2 := allFreeBelow_horn_ind_eval isFormOBody_valid P hP1 (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 (P.subst 0 (.var 795)) t).subst z s = PAt 795 (P.subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free (P.subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub P 0 (.var 795) hm with ha | hb; have := hP1 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((isFormOBody.eval (fun u => .and (hornDerivable isFormOBody u) (PAt 795 (P.subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (eqnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (ltnO (.var hv0) (.var hv1))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1))))))
        (.or (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (impO (.var hv0) (.var hv1))) (.and (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))
              (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1)))))))
        (.or (.ex hv0 (.and (.eq (.var 1) (negO (.var hv0))) (.and (IsFormO (.var hv0)) (PAt 795 (P.subst 0 (.var 795)) (.var hv0)))))
             (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (allO (.var hv0) (.var hv1))) (.and (IsFormO (.var hv1)) (PAt 795 (P.subst 0 (.var 795)) (.var hv1))))))))) := by
      conv => lhs; arg 1; arg 2; unfold isFormOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and, form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hornV) (Or.inl (by omega)),
        horn_subst isFormOBody_valid (x := hornV) (Or.inl (by omega)), IsFormO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 (P.subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := hP1 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 (P.subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact hBP z hz))
    have hGoalSub : ∀ {Δ} {t : Term}, TermBelow 700 t → Prov Δ (.eq (.var 1) t) → Prov Δ (P.subst 0 t) → Prov Δ (P.subst 0 (.var 1)) := fun {Δ t} ht heq hp =>
      eqSubstCtx 0 t (.var 1) P (safe_of_boundIn_below hBP ht) (safe_of_boundIn_below hBP (tbV7 1)) (eqSymm heq) hp
    have hAtomStep : ∀ (tagO k1 k2 : Nat) (isLt : Bool)
        (hk : (k1 = 2 ∧ k2 = 3) ∨ (k1 = 4 ∧ k2 = 5))
        (hk1 : (tagO = 0 ∧ k1 = 2 ∧ isLt = false ∧ false = false) ∨ (tagO = 0 ∧ k1 = 3 ∧ isLt = false ∧ false = true) ∨
               (tagO = 1 ∧ k1 = 4 ∧ isLt = true ∧ false = false) ∨ (tagO = 1 ∧ k1 = 5 ∧ isLt = true ∧ false = true))
        (hk2 : (tagO = 0 ∧ k2 = 2 ∧ isLt = false ∧ true = false) ∨ (tagO = 0 ∧ k2 = 3 ∧ isLt = false ∧ true = true) ∨
               (tagO = 1 ∧ k2 = 4 ∧ isLt = true ∧ true = false) ∨ (tagO = 1 ∧ k2 = 5 ∧ isLt = true ∧ true = true)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))) →
        Prov [.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))] (P.subst 0 (.var 1)) := fun tagO k1 k2 isLt hk hk1 hk2 hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine hGoalSub (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11))) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_))))
      have hCtx708 : CtxFreeBelow 708 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 708)) (termBelow_var (x := 705) (by omega))
          (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 708) (termBelow_var (x := 705) (by omega))
          (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 706) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx12))
      have hG708 : AllFreeBelow 708 (NegF (.var 706) (.var 707)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)))
      refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k1 isLt false hk1 (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 706) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k1 isLt false _ _ _))) hCtx708 hG708
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (.var 705) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k1 isLt false (.var fb2) (.var fb3) (.var 706) z h3 with h | h | h <;> simp [Term.vars] at h
            · exact Or.inl h
            · exact absurd h hz.2
            · exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
            (allFreeBelow_foldBinR k1 isLt false (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 706) (by omega)))))
        (ctxFreeBelow_mono (by omega) hCtx708)
      refine exE2_low fb2 fb3 712 713 (closeF_atom_inv tagO k2 isLt true hk2 (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 707) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k2 isLt true _ _ _))) hCtx712 (allFreeBelow_mono (by omega) hG708)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
          rcases hz.1 with h1 | h2 | h3
          · have h := (pair3T_vars (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair3T_vars (.var 705) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · rcases foldBinR_freeVars k2 isLt true (.var fb2) (.var fb3) (.var 707) z h3 with h | h | h <;> simp [Term.vars] at h
            · exact Or.inl h
            · exact absurd h hz.2
            · exact Or.inr (by omega)) ?_
      simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
        foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (712 : Nat) ≠ fb3 by omega]
      exact foldBinR_dual_negF k1 k2 isLt hk (tbV8 710) (tbV8 711) (tbV8 706) (tbV8 707) (andER (andER (weakHead assumeHead)))
        (foldBinR_congr k2 isLt true (tbV8 712) (tbV8 713) (tbV8 707) (tbV8 710) (tbV8 711) (tbV8 707)
          (closeT_unique (tbV8 705) (tbV8 10) (tbV8 712) (tbV8 710) (andEL assumeHead) (andEL (weakHead assumeHead)))
          (closeT_unique (tbV8 705) (tbV8 11) (tbV8 713) (tbV8 711) (andEL (andER assumeHead)) (andEL (andER (weakHead assumeHead))))
          (eqRefl _) (andER (andER assumeHead)))
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head
      (hAtomStep 0 2 3 false (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (allFreeBelow_or_left hEv2))
      (hAtomStep 1 4 5 true (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      ?_ ?_ ?_
    · -- impO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH1 := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andEL (andER assumeHead)))
      have hIH2 := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER (andER assumeHead)))
      rw [hPSub _ (tbV7 10)] at hIH1; rw [hPSub _ (tbV7 11)] at hIH2
      refine hGoalSub (termBelow_impO (tbV7 10) (tbV7 11)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_impO (tbV7 10) (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_))))
      have hCtx708 : CtxFreeBelow 708 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 708)) (termBelow_var (x := 705) (by omega))
          (termBelow_impO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 708) (termBelow_var (x := 705) (by omega))
          (termBelow_impO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 706) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx12))
      have hG708 : AllFreeBelow 708 (NegF (.var 706) (.var 707)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)))
      refine exE2_low fb2 fb3 710 711 (closeF_imp_pos_inv (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 706) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hCtx708 hG708
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars (.succ .zero) (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars .zero (.var 705) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
      have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 712)) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
          (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 712) (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
            (allFreeBelow_eq (termBelow_var (x := 706) (by omega)) (termBelow_orF (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega))))))
        (ctxFreeBelow_mono (by omega) hCtx708)
      refine exE2_low fb2 fb3 712 713 (closeF_imp_neg_inv (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 707) (weakHead assumeHead))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hCtx712 (allFreeBelow_mono (by omega) hG708)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with h1 | h2 | rfl | rfl | rfl
          · have h := (pair4T_vars .zero (.var 705) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.succ .zero) (.var 705) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2) ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb3 ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega,
        show (705 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (712 : Nat) ≠ fb3 by omega]
      exact negF_congr (termBelow_orF (tbV8 710) (tbV8 711)) (termBelow_andF (tbV8 712) (tbV8 713)) (tbV8 706) (tbV8 707)
        (eqSymm (andER (andER (weakHead assumeHead)))) (eqSymm (andER (andER assumeHead)))
        (negF_or (tbV8 710) (tbV8 711) (tbV8 712) (tbV8 713)
          (negF_symm (tbV8 712) (tbV8 710) (hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (tbV8 712) (by simp [Term.vars]) (tbV8 710)
            (weakHead (weakHead (weakHead (weakHead hIH1)))) (andEL assumeHead) (andEL (weakHead assumeHead))))
          (hUse (tbV7 11) (termBelow_var (x := 705) (by omega)) (tbV8 711) (by simp [Term.vars]) (tbV8 713)
            (weakHead (weakHead (weakHead (weakHead hIH2)))) (andEL (andER (weakHead assumeHead))) (andEL (andER assumeHead))))
    · -- negO
      refine exE1_700_head hv0 10 (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx11 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), hPAtSub (show hv0 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega] at hCtx11 ⊢
      have hIH := pAtE_795 P (.var 10) hBP hP795 hP1 (tbV7 10) (ctxFreeBelow_mono (by omega) hCtx11) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 10)] at hIH
      refine hGoalSub (termBelow_negO (tbV7 10)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_negO (tbV7 10))]
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI (impI ?_))))
      have hCtx708 : CtxFreeBelow 708 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 708)) (termBelow_var (x := 705) (by omega)) (termBelow_negO (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 708) (termBelow_var (x := 705) (by omega)) (termBelow_negO (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 706) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx11))
      have hSwap : Prov _ (.all 710 (.all 711 (.imp (CloseF .zero (.var 705) (.var 10) (.var 710)) (.imp (CloseF (.succ .zero) (.var 705) (.var 10) (.var 711)) (NegF (.var 710) (.var 711)))))) :=
        allI 710 (ctxFreeBelow_fresh hCtx708 (by omega)) (allI 711 (ctxFreeBelow_fresh hCtx708 (by omega)) (impI (impI
          (hUse (tbV7 10) (termBelow_var (x := 705) (by omega)) (tbV8 710) (by simp [Term.vars]) (tbV8 711) (weakHead (weakHead (weakHead (weakHead hIH)))) (weakHead assumeHead) assumeHead))))
      have s1 := allE 710 (.var 707) _ (safe_of_boundIn_below (allBoundIn_all (lo := 711) (hi := 906) (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (negF_boundIn _ _))))) (termBelow_var (x := 707) (by omega))) hSwap
      simp only [Form.subst, closeF_subst (z := 710) (Or.inl (by omega)), negF_subst (z := 710) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (711 : Nat) ≠ 710 by omega, show (705 : Nat) ≠ 710 by omega, show (10 : Nat) ≠ 710 by omega] at s1
      have s2 := allE 711 (.var 706) _ (safe_of_boundIn_below (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (negF_boundIn _ _))) (tbV8 706)) s1
      simp only [Form.subst, closeF_subst (z := 711) (Or.inl (by omega)), negF_subst (z := 711) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (705 : Nat) ≠ 711 by omega, show (10 : Nat) ≠ 711 by omega, show (707 : Nat) ≠ 711 by omega] at s2
      exact negF_symm (tbV8 707) (tbV8 706)
        (impE (impE s2 (closeF_neg_neg_inv (tbV8 705) (tbV8 10) (tbV8 707) assumeHead)) (closeF_neg_pos_inv (tbV8 705) (tbV8 10) (tbV8 706) (weakHead assumeHead)))
    · -- allO
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      have hIH := pAtE_795 P (.var 11) hBP hP795 hP1 (tbV7 11) (ctxFreeBelow_mono (by omega) hCtx12) (andER (andER assumeHead))
      rw [hPSub _ (tbV7 11)] at hIH
      refine hGoalSub (termBelow_allO (tbV7 10) (tbV7 11)) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_allO (tbV7 10) (tbV7 11))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI (impI ?_))))
      have hCtx708 : CtxFreeBelow 708 _ :=
        ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_succ (termBelow_zero 708)) (termBelow_var (x := 705) (by omega))
          (termBelow_allO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 707) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 708) (termBelow_var (x := 705) (by omega))
          (termBelow_allO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 706) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx12))
      have hG708 : AllFreeBelow 708 (NegF (.var 706) (.var 707)) := allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)))
      refine exE1_low fb2 710 (closeF_all_pos_inv (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 706) (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hCtx708 hG708
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl | rfl
          · have h := (pair4T_vars .zero (consL (bindVar (.var 10)) (.var 705)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
            rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl) fun hCtx711 => ?_
      simp only [form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
      refine exE1_low fb2 711 (closeF_all_neg_inv (tbV8 705) (tbV8 10) (tbV8 11) (tbV8 707) (weakHead assumeHead)) (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hCtx711 (allFreeBelow_mono (by omega) hG708)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl | rfl
          · have h := (pair4T_vars (.succ .zero) (consL (bindVar (.var 10)) (.var 705)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
            simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at h
            rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega]
      exact negF_congr (termBelow_allF (tbV8 10) (tbV8 710)) (termBelow_exF (tbV8 10) (tbV8 711)) (tbV8 706) (tbV8 707)
        (eqSymm (andER (weakHead assumeHead))) (eqSymm (andER assumeHead))
        (negF_all (tbV8 10) (tbV8 710) (tbV8 711)
          (hUse (tbV7 11) (termBelow_consL (termBelow_bindVar (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 705) (by omega))) (tbV8 710) (by simp [Term.vars]) (tbV8 711)
            (weakHead (weakHead (weakHead (weakHead hIH)))) (andEL (weakHead assumeHead)) (andEL assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
  have h0 := allE (Γ := [CloseF (.succ .zero) (.var 0) (.var 1) (.var 3), CloseF .zero (.var 0) (.var 1) (.var 2)]) 0 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _)) hBP) (tbV7 1)) (ofDerives hInd)
  rw [Form.subst, isFormO_subst (x := 0) (Or.inl (by omega)), Term.subst, if_pos rfl, hPSub (.var 1) (tbV7 1)] at h0
  exact hUse (tbV7 1) (termBelow_var (x := 0) (by omega)) (tbV8 2) (by simp [Term.vars]) (tbV8 3)
    (impE h0 (closeF_isFormO (termBelow_zero 800) (tbV8 0) (tbV8 1) (tbV8 2) (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem negF_closeF {Γ : List Form} {env f a b : Term}
    (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (h1 : Prov Γ (CloseF .zero env f a)) (h2 : Prov Γ (CloseF (.succ .zero) env f b)) : Prov Γ (NegF a b) := by
  have hi := inst0123 (Γ := Γ) negF_closeF_closed
    (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (negF_boundIn _ _))) henv hf ha hb
  simp only [Form.subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    negF_subst (z := 0) (Or.inl (by omega)), negF_subst (z := 1) (Or.inl (by omega)), negF_subst (z := 2) (Or.inl (by omega)), negF_subst (z := 3) (Or.inl (by omega)),
    negF_subst (z := 906) (Or.inr (by omega)), negF_subst (z := 907) (Or.inr (by omega)), negF_subst (z := 908) (Or.inr (by omega)), negF_subst (z := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free env 907 f (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 908 a (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 909 b (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 908 a (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 909 b (termBelow_not_mem hf (by omega)), term_subst_of_not_free a 909 b (termBelow_not_mem ha (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ## 5. `RankF` Inversions & `closeF_rankF_le` -/

theorem rankF_bin_inv {Γ : List Form} (k : Nat) (hk : k = 6 ∨ k = 7) {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (h : Prov Γ (RankF (tagT k (pairT a b)) r)) :
    Prov Γ (.ex fb0 (.ex fb1 (.ex fb2 (.and (RankF a (.var fb0)) (.and (RankF b (.var fb1)) (.and (MaxN (.var fb0) (.var fb1) (.var fb2)) (.eq r (.succ (.var fb2))))))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (RankF (tagT k (pairT (.var 0) (.var 1))) (.var 2))
      (.ex fb0 (.ex fb1 (.ex fb2 (.and (RankF (.var 0) (.var fb0)) (.and (RankF (.var 1) (.var fb1)) (.and (MaxN (.var fb0) (.var fb1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hQ3 : AllFreeBelow 3 (.ex fb0 (.ex fb1 (.ex fb2 (.and (RankF (.var 0) (.var fb0)) (.and (RankF (.var 1) (.var fb1)) (.and (MaxN (.var fb0) (.var fb1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, MaxN, Form.or, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
        rcases hz.1.1 with h1 | h2 | (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) | (rfl | rfl)
        · have h := (pairT_vars (.var 0) (.var fb0) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pairT_vars (.var 1) (.var fb1) z).mp (hornDerivable_freeVars rankFBody_valid _ z h2)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2
        · exact Or.inl rfl
        · exact absurd rfl hz.2
        · exact absurd rfl hz.1.2
        · exact absurd rfl hz.2
        · exact absurd rfl hz.2
        · exact Or.inl rfl
        · exact absurd rfl hz.1.2
        · exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact absurd rfl hz.1.2
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ3
    have hEv3 : AllFreeBelow 3 _ := allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (termBelow_var (x := 2) (by omega)))
    refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) (tbV8 2)) ?_
    rw [rankF_eval_subst] at hEv3 ⊢
    have hMatch : AllFreeBelow 3 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k (pairT (.var 0) (.var 1))) (.var 2)) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
        (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (pairT (tagT k (pairT (.var 0) (.var 1))) (.var 2)) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv4))))
          (.and (MaxN (.var hv2) (.var hv3) (.var hv4)) (.and (RankF (.var hv0) (.var hv2)) (RankF (.var hv1) (.var hv3)))))))))]
          (.ex fb0 (.ex fb1 (.ex fb2 (.and (RankF (.var 0) (.var fb0)) (.and (RankF (.var 1) (.var fb1)) (.and (MaxN (.var fb0) (.var fb1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))))))) := fun hEvk => by
      refine exE5_low_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_and (rankF_boundIn _ _) (rankF_boundIn _ _))))
        (ctxFreeBelow_nil 3) hQ3 hEvk ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, maxN_subst,
        rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)), rankF_subst (z := hv2) (Or.inl (by omega)),
        rankF_subst (z := hv3) (Or.inl (by omega)), rankF_subst (z := hv4) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega, show (0 : Nat) ≠ hv3 by omega, show (0 : Nat) ≠ hv4 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv3 by omega, show (2 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega]
      refine exI_b fb0 (.var 12) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) (tbV8 12) ?_
      simp only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_ex_ne (show fb2 ≠ fb0 by omega), form_subst_and, Form.subst, maxN_subst,
        rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb1 ≠ fb0 by omega, show fb2 ≠ fb0 by omega,
        show (0 : Nat) ≠ fb0 by omega, show (1 : Nat) ≠ fb0 by omega, show (2 : Nat) ≠ fb0 by omega]
      refine exI_b fb1 (.var 13) _ (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))) (tbV8 13) ?_
      simp only [form_subst_ex_ne (show fb2 ≠ fb1 by omega), form_subst_and, Form.subst, maxN_subst,
        rankF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb2 ≠ fb1 by omega,
        show (0 : Nat) ≠ fb1 by omega, show (1 : Nat) ≠ fb1 by omega, show (2 : Nat) ≠ fb1 by omega, show (12 : Nat) ≠ fb1 by omega]
      refine exI_b fb2 (.var 14) _ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 14) ?_
      simp only [form_subst_and, Form.subst, maxN_subst, rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega]
      exact andI (rankF_congr (tbV8 10) (tbV8 12) (tbV8 0) (tbV8 12) (eqSymm (pair_injL (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andEL (andER (andER assumeHead))))
        (andI (rankF_congr (tbV8 11) (tbV8 13) (tbV8 1) (tbV8 13) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER (andER (andER assumeHead))))
          (andI (andEL (andER assumeHead)) (pair_injR (andEL assumeHead))))
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead)
    · exact tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead)
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · rcases hk with rfl | rfl
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3)))))))
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · rcases hk with rfl | rfl
      · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3))))))))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL (andEL assumeHead)))
    · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL (andEL assumeHead)))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (rankF_boundIn _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))) ha hb hr
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst, maxN_subst,
    form_subst_ex_ne (show fb0 ≠ 0 by omega), form_subst_ex_ne (show fb0 ≠ 1 by omega), form_subst_ex_ne (show fb0 ≠ 2 by omega),
    form_subst_ex_ne (show fb0 ≠ 906 by omega), form_subst_ex_ne (show fb0 ≠ 907 by omega), form_subst_ex_ne (show fb0 ≠ 908 by omega),
    form_subst_ex_ne (show fb1 ≠ 0 by omega), form_subst_ex_ne (show fb1 ≠ 1 by omega), form_subst_ex_ne (show fb1 ≠ 2 by omega),
    form_subst_ex_ne (show fb1 ≠ 906 by omega), form_subst_ex_ne (show fb1 ≠ 907 by omega), form_subst_ex_ne (show fb1 ≠ 908 by omega),
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show fb0 ≠ 0 by omega, show fb0 ≠ 1 by omega, show fb0 ≠ 2 by omega, show fb0 ≠ 906 by omega, show fb0 ≠ 907 by omega, show fb0 ≠ 908 by omega,
    show fb1 ≠ 0 by omega, show fb1 ≠ 1 by omega, show fb1 ≠ 2 by omega, show fb1 ≠ 906 by omega, show fb1 ≠ 907 by omega, show fb1 ≠ 908 by omega,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 b (termBelow_not_mem ha (by omega)), term_subst_of_not_free a 908 r (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 r (termBelow_not_mem hb (by omega))] at hi
  exact impE hi h

theorem rankF_q_inv {Γ : List Form} (k : Nat) (hk : k = 8 ∨ k = 9) {x a r : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hr : TermBelow 800 r)
    (h : Prov Γ (RankF (tagT k (pairT x a)) r)) :
    Prov Γ (.ex fb2 (.and (RankF a (.var fb2)) (.eq r (.succ (.var fb2))))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (RankF (tagT k (pairT (.var 0) (.var 1))) (.var 2))
      (.ex fb2 (.and (RankF (.var 1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    have hQ3 : AllFreeBelow 3 (.ex fb2 (.and (RankF (.var 1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))) :=
      allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
        rcases hz with h1 | rfl | rfl
        · have h := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact Or.inl rfl
    have hQ8 : AllFreeBelow 800 _ := allFreeBelow_mono (by omega) hQ3
    have hEv3 : AllFreeBelow 3 _ := allFreeBelow_horn_eval rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (termBelow_var (x := 2) (by omega)))
    refine horn_elim_head rankFBody_valid (termBelow_pairT (termBelow_tagT k (termBelow_pairT (tbV8 0) (tbV8 1))) (tbV8 2)) ?_
    rw [rankF_eval_subst] at hEv3 ⊢
    have hMatch : AllFreeBelow 3 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k (pairT (.var 0) (.var 1))) (.var 2)) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
        (RankF (.var hv1) (.var hv2)))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (pairT (tagT k (pairT (.var 0) (.var 1))) (.var 2)) (pairT (tagT k (pairT (.var hv0) (.var hv1))) (.succ (.var hv2))))
          (RankF (.var hv1) (.var hv2)))))] (.ex fb2 (.and (RankF (.var 1) (.var fb2)) (.eq (.var 2) (.succ (.var fb2))))) := fun hEvk => by
      refine exE3_low_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (rankF_boundIn _ _)) (ctxFreeBelow_nil 3) hQ3 hEvk ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        rankF_subst (z := hv0) (Or.inl (by omega)), rankF_subst (z := hv1) (Or.inl (by omega)), rankF_subst (z := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (0 : Nat) ≠ hv2 by omega,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show (2 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega]
      refine exI_b fb2 (.var 12) _ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_eq _ _ _ _)) (tbV8 12) ?_
      simp only [form_subst_and, Form.subst, rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega]
      exact andI (rankF_congr (tbV8 11) (tbV8 12) (tbV8 1) (tbV8 12) (eqSymm (pair_injR (tag_inj (pair_injL (andEL assumeHead))))) (eqRefl _) (andER assumeHead))
        (pair_injR (andEL assumeHead))
    refine orE10_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead)
    · exact tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead)
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE2_high_head hv0 hv1 (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL assumeHead))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL (andEL assumeHead)))
    · exact exE5_high_head hv0 hv1 hv2 hv3 hv4 (by omega) (by omega) (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by rcases hk with rfl | rfl <;> omega) (pair_injL (andEL assumeHead)))
    · rcases hk with rfl | rfl
      · exact hMatch (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3)))))))))
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
    · rcases hk with rfl | rfl
      · exact exE3_high_head hv0 hv1 hv2 (by omega) (by omega) (by omega) (ctxFreeBelow_nil 800) hQ8 (tag_contra (by omega) (pair_injL (andEL assumeHead)))
      · exact hMatch (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv3)))))))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_eq _ _ _ _)))) hx ha hr
  simp only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free x 907 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 r (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a 908 r (termBelow_not_mem ha (by omega))] at hi
  exact impE hi h

private theorem lt_tagT {Γ : List Form} (k : Nat) (u : Term) : Prov Γ (.lt u (tagT k u)) :=
  leLtTransCtx (rightLeAdd (.num k) u) (pair_add_lt (.num k) u)

theorem closeF_rankF_le_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) (.imp (RankF (.var 3) (.var 4)) (.le (.var 4) (.var 2))))))))) := by
  let Q : Form := .all 705 (.imp (RankF (.var 3) (.var 705)) (.le (.var 705) (.var 2)))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rankF_boundIn _ _)) (allBoundIn_lt _ _ _ _))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.le, boundVars, List.mem_cons, List.mem_append, List.not_mem_nil] at hm
    rcases hm with h | h | h; omega; have := rankF_boundIn (.var 3) (.var 705) 795 h; omega; exact h
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.le, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
    rcases hz with h1 | rfl | rfl
    · have h := (pairT_vars (.var 3) (.var 705) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  have hQ4AtEq : ∀ p e f o, TermBelow 700 p → TermBelow 700 e → TermBelow 700 f → TermBelow 700 o →
      Q4At Q p e f o = .all 705 (.imp (RankF o (.var 705)) (.le (.var 705) f)) := fun p e f o hp he hf ho => by
    simp only [Q4At, Q, Form.le, Form.subst,
      rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)), rankF_subst (z := 3) (Or.inl (by omega)),
      rankF_subst (z := 700) (Or.inl (by omega)), rankF_subst (z := 701) (Or.inl (by omega)), rankF_subst (z := 702) (Or.inl (by omega)), rankF_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (702 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free f 703 o (termBelow_not_mem hf (by omega))]
  have hUse : ∀ {Δ} {f o r : Term}, TermBelow 700 f → TermBelow 700 o → TermBelow 800 r →
      Prov Δ (.all 705 (.imp (RankF o (.var 705)) (.le (.var 705) f))) → Prov Δ (RankF o r) → Prov Δ (.le r f) := fun {Δ f o r} hf ho hr hall hrk => by
    have s := allE 705 r _ (safe_of_boundIn_below (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _)) hr) hall
    simp only [Form.subst, rankF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free f 705 r (termBelow_not_mem hf (by omega)), term_subst_of_not_free o 705 r (termBelow_not_mem ho (by omega))] at s
    exact impE s hrk
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (CloseF (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed closeFBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval closeFBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((closeFBody.eval (fun u => .and (hornDerivable closeFBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldEq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (eqnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldNeq (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldLt (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (ltnO (.var hv1) (.var hv2)) (.var hv5)))
              (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldGe (.var hv3) (.var hv4) (.var hv5)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (impO (.var hv1) (.var hv2)) (orF (.var hv3) (.var hv4))))
              (.and (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF .zero (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (impO (.var hv1) (.var hv2)) (andF (.var hv3) (.var hv4))))
              (.and (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv3))))
                    (.and (CloseF (.succ .zero) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv2) (.var hv4)))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF (.succ .zero) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (negO (.var hv1)) (.var hv2)))
              (.and (CloseF .zero (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (.var hv0) (.var hv1) (.var hv2))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T .zero (.var hv0) (allO (.var hv1) (.var hv2)) (allF (.var hv1) (.var hv3))))
              (.and (CloseF .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T .zero (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)))))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.succ .zero) (.var hv0) (allO (.var hv1) (.var hv2)) (exF (.var hv1) (.var hv3))))
              (.and (CloseF (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.succ .zero) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold closeFBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
        form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
        form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hornV) (Or.inl (by omega)), foldBinR_subst (z := hornV) (by omega) (by omega),
        horn_subst closeFBody_valid (x := hornV) (Or.inl (by omega)), CloseF, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO k : Nat) (isLt negPol : Bool) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (tagT tagO (pairT (.var hv1) (.var hv2))) (.var hv5)))
          (.and (CloseT (.var hv0) (.var hv1) (.var hv3)) (.and (CloseT (.var hv0) (.var hv2) (.var hv4)) (FoldBinR k isLt negPol (.var hv3) (.var hv4) (.var hv5))))))))))] ((P4 Q).subst 0 (.var 1)) := fun tagO k isLt negPol hk hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _)) (allBoundIn_mono (by omega) (by omega) (foldBinR_boundIn k isLt negPol _ _ _)))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeT_subst (z := hv0) (Or.inl (by omega)), closeT_subst (z := hv1) (Or.inl (by omega)), closeT_subst (z := hv2) (Or.inl (by omega)),
        closeT_subst (z := hv3) (Or.inl (by omega)), closeT_subst (z := hv4) (Or.inl (by omega)), closeT_subst (z := hv5) (Or.inl (by omega)),
        foldBinR_subst (z := hv0) (by omega) (by omega), foldBinR_subst (z := hv1) (by omega) (by omega), foldBinR_subst (z := hv2) (by omega) (by omega),
        foldBinR_subst (z := hv3) (by omega) (by omega), foldBinR_subst (z := hv4) (by omega) (by omega), foldBinR_subst (z := hv5) (by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_tagT tagO (termBelow_pairT (tbV7 11) (tbV7 12))) (tbV7 15)]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI ?_)
      exact leRwL (tagT tagO (pairT (.var 11) (.var 12)))
        (rankF_unique (tbV8 15) (termBelow_zero 800) (tbV8 705) (foldBinR_rankF_zero k isLt negPol hk (tbV8 13) (tbV8 14) (tbV8 15) (andER (andER (andER (weakHead assumeHead))))) assumeHead)
        (zeroLe _)
    have hImpStep : ∀ (negPol : Bool) (outK : Nat) (hout : outK = 6 ∨ outK = 7),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (impO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv3) (.var hv4)))))
          (.and (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv3))))
                (.and (CloseF (polTerm negPol) (.var hv0) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (.var hv0) (.var hv2) (.var hv4))))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hout hEvk => by
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        closeF_subst (z := hv3) (Or.inl (by omega)), closeF_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH1 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andEL (andER assumeHead)))
      have hIH2 := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 13)] at hIH1
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (tbV7 12) (tbV7 14)] at hIH2
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_impO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 13) (tbV7 14)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI ?_)
      refine exE3_low (N := 706) fb0 fb1 fb2 710 711 712 (rankF_bin_inv outK hout (tbV8 13) (tbV8 14) (tbV8 705) assumeHead)
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (maxN_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
        (ctxFreeBelow_cons (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_tagT outK (termBelow_pairT (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 14) (by omega)))) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx15))
        (allFreeBelow_le (termBelow_var (x := 705) (by omega)) (termBelow_impO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, MaxN, Form.or, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
          rcases hz.1.1 with h1 | h2 | (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) | (rfl | rfl)
          · have h := (pairT_vars (.var 13) (.var fb0) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pairT_vars (.var 14) (.var fb1) z).mp (hornDerivable_freeVars rankFBody_valid _ z h2)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · exact absurd rfl hz.1.2
          · exact absurd rfl hz.2
          · exact absurd rfl hz.2
          · exact Or.inl rfl
          · exact absurd rfl hz.1.2
          · exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact absurd rfl hz.1.2) ?_
      simp only [form_subst_and, Form.subst, maxN_subst,
        rankF_subst (z := fb0) (Or.inl (by omega)), rankF_subst (z := fb1) (Or.inl (by omega)), rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show fb1 ≠ fb0 by omega, show fb2 ≠ fb0 by omega, show fb2 ≠ fb1 by omega,
        show (13 : Nat) ≠ fb0 by omega, show (14 : Nat) ≠ fb0 by omega, show (705 : Nat) ≠ fb0 by omega,
        show (13 : Nat) ≠ fb1 by omega, show (14 : Nat) ≠ fb1 by omega, show (705 : Nat) ≠ fb1 by omega, show (710 : Nat) ≠ fb1 by omega,
        show (13 : Nat) ≠ fb2 by omega, show (14 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
      exact leRwL (impO (.var 11) (.var 12)) (eqSymm (andER (andER (andER assumeHead))))
        (leTransCtx (succLeOfLt (leLtTransCtx (maxN_le_of_le_le (andEL (andER (andER assumeHead)))
            (leTransCtx (hUse (tbV7 11) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH1)) (andEL assumeHead)) (leftLeAdd (.var 11) (.var 12)))
            (leTransCtx (hUse (tbV7 12) (tbV7 14) (tbV8 711) (weakHead (weakHead hIH2)) (andEL (andER assumeHead))) (rightLeAdd (.var 11) (.var 12))))
          (pair_add_lt (.var 11) (.var 12)))) (leOfLt (lt_tagT 2 (pairT (.var 11) (.var 12)))))
    have hNegStep : ∀ (negPol : Bool),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (negO (.var hv1)) (.var hv2)))
          (.and (CloseF (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm (!negPol)) (.var hv0) (.var hv1) (.var hv2)))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol hEvk => by
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12) (ctxFreeBelow_mono (by omega) hCtx13) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 (!negPol)) (tbV7 10) (tbV7 11) (tbV7 12)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_negO (tbV7 11)) (tbV7 12)]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI ?_)
      exact leTransCtx (hUse (tbV7 11) (tbV7 12) (tbV8 705) (weakHead hIH) assumeHead) (leOfLt (lt_tagT 3 (.var 11)))
    have hAllStep : ∀ (negPol : Bool) (outK : Nat) (hout : outK = 8 ∨ outK = 9),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (polTerm negPol) (.var hv0) (allO (.var hv1) (.var hv2)) (tagT outK (pairT (.var hv1) (.var hv3)))))
          (.and (CloseF (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))
                (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (polTerm negPol) (consL (bindVar (.var hv1)) (.var hv0)) (.var hv2) (.var hv3))))))))] ((P4 Q).subst 0 (.var 1)) := fun negPol outK hout hEvk => by
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
        closeF_subst (z := hv0) (Or.inl (by omega)), closeF_subst (z := hv1) (Or.inl (by omega)), closeF_subst (z := hv2) (Or.inl (by omega)), closeF_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (termBelow_consL (termBelow_bindVar (tbV7 11)) (tbV7 10)) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (termBelow_polTerm 700 negPol) (tbV7 10) (termBelow_allO (tbV7 11) (tbV7 12)) (termBelow_tagT outK (termBelow_pairT (tbV7 11) (tbV7 13)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI ?_)
      refine exE1_low (N := 706) fb2 710 (rankF_q_inv outK hout (tbV8 11) (tbV8 13) (tbV8 705) assumeHead) (by omega) ⟨by omega, by omega⟩
        (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_eq _ _ _ _))
        (ctxFreeBelow_cons (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_tagT outK (termBelow_pairT (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 705) (by omega)))) (ctxFreeBelow_mono (by omega) hCtx14))
        (allFreeBelow_le (termBelow_var (x := 705) (by omega)) (termBelow_allO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))))
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, Term.vars, List.mem_singleton] at hz
          rcases hz with h1 | rfl | rfl
          · have h := (pairT_vars (.var 13) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · exact Or.inr (by omega)
          · exact Or.inl rfl) fun _ => ?_
      simp only [form_subst_and, Form.subst, rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (13 : Nat) ≠ fb2 by omega, show (705 : Nat) ≠ fb2 by omega]
      exact leRwL (allO (.var 11) (.var 12)) (eqSymm (andER assumeHead))
        (leTransCtx (succLeOfLt (leLtTransCtx (leTransCtx (hUse (tbV7 12) (tbV7 13) (tbV8 710) (weakHead (weakHead hIH)) (andEL assumeHead)) (rightLeAdd (.var 11) (.var 12)))
          (pair_add_lt (.var 11) (.var 12)))) (leOfLt (lt_tagT 4 (pairT (.var 11) (.var 12)))))
    rw [hEvEq] at hEv2 ⊢
    exact orE10_head
      (hAtomStep 0 2 false false (Or.inl rfl) (allFreeBelow_or_left hEv2))
      (hAtomStep 0 3 false true (Or.inr (Or.inl rfl)) (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      (hAtomStep 1 4 true false (Or.inr (Or.inr (Or.inl rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))
      (hAtomStep 1 5 true true (Or.inr (Or.inr (Or.inr rfl))) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))
      (hImpStep false 7 (Or.inr rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))
      (hImpStep true 6 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))
      (hNegStep false (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))
      (hNegStep true (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))))))))
      (hAllStep false 8 (Or.inl rfl) (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
      (hAllStep true 9 (Or.inr rfl) (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))))))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI ?_))))))
  have h0 := allE (Γ := [RankF (.var 3) (.var 4), CloseF (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 2) (tbV7 3) (tbV8 4) (impE h3 (weakHead assumeHead)) assumeHead

theorem closeF_rankF_le {Γ : List Form} {pol env f out r : Term}
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hf : TermBelow 800 f) (ho : TermBelow 800 out) (hr : TermBelow 800 r)
    (hc : Prov Γ (CloseF pol env f out)) (hrk : Prov Γ (RankF out r)) : Prov Γ (.le r f) := by
  have hi := inst01234 (Γ := Γ) closeF_rankF_le_closed
    (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))) hpol henv hf ho hr
  simp only [Form.le, Form.subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
    closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
    closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)),
    rankF_subst (z := 0) (Or.inl (by omega)), rankF_subst (z := 1) (Or.inl (by omega)), rankF_subst (z := 2) (Or.inl (by omega)),
    rankF_subst (z := 3) (Or.inl (by omega)), rankF_subst (z := 4) (Or.inl (by omega)),
    rankF_subst (z := 906) (Or.inr (by omega)), rankF_subst (z := 907) (Or.inr (by omega)), rankF_subst (z := 908) (Or.inr (by omega)),
    rankF_subst (z := 909) (Or.inr (by omega)), rankF_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free pol 907 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 out (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 r (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free env 908 f (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 909 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 910 r (termBelow_not_mem henv (by omega)), term_subst_of_not_free f 909 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 910 r (termBelow_not_mem hf (by omega)), term_subst_of_not_free out 910 r (termBelow_not_mem ho (by omega))] at hi
  exact impE (impE hi hc) hrk

end PAKit.Buchholz

import PAKit.BuchholzCloseF2

/-!
# Formula Closing (`CloseF`) — Part 3: Instantiation & Substitution Commutation

Proves:
- `instF_closeF_exists_closed` and `instF_closeF`:
  `CloseF pol (consL (bindVar x) env) f a → InstF x n a b → CloseF pol (consL (bindVal x n) env) f b`
- `closeF_substFO_closed` and `closeF_substFO`:
  `SubstFO x w f g → SafeSubstO x w f → CloseT env w (constF n) → (CloseF pol (consL (bindVal x n) env) f out ↔ CloseF pol env g out)`
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.Peel

set_option autoImplicit false

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

private theorem instT_closeT_exists {Γ : List Form} {t x env n a : Term}
    (ht : TermBelow 800 t) (hx : TermBelow 800 x) (henv : TermBelow 800 env) (hn : TermBelow 800 n) (ha : TermBelow 800 a)
    (h1 : Prov Γ (IsTermO t)) (h2 : Prov Γ (CloseT (consL (bindVar x) env) t a)) :
    Prov Γ (.ex fb2 (.and (InstT x n a (.var fb2)) (CloseT (consL (bindVal x n) env) t (.var fb2)))) := by
  have hi := inst01234 (Γ := Γ) instT_closeT_exists_closed
    (allBoundIn_imp (isTermO_boundIn _) (allBoundIn_imp (closeT_boundIn _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _))))) ht hx henv hn ha
  simp only [Form.subst, form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
    form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
    form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega),
    form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
    form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega),
    isTermO_subst (x := 0) (Or.inl (by omega)), isTermO_subst (x := 1) (Or.inl (by omega)), isTermO_subst (x := 2) (Or.inl (by omega)),
    isTermO_subst (x := 3) (Or.inl (by omega)), isTermO_subst (x := 4) (Or.inl (by omega)),
    isTermO_subst (x := 906) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)),
    isTermO_subst (x := 909) (Or.inr (by omega)), isTermO_subst (x := 910) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)),
    instT_subst (z := 0) (Or.inl (by omega)), instT_subst (z := 1) (Or.inl (by omega)), instT_subst (z := 2) (Or.inl (by omega)),
    instT_subst (z := 3) (Or.inl (by omega)), instT_subst (z := 4) (Or.inl (by omega)),
    instT_subst (z := 906) (Or.inr (by omega)), instT_subst (z := 907) (Or.inr (by omega)), instT_subst (z := 908) (Or.inr (by omega)),
    instT_subst (z := 909) (Or.inr (by omega)), instT_subst (z := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 4 by omega,
    show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega, show fb2 ≠ 910 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 4 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free t 907 x (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 908 env (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free t 909 n (termBelow_not_mem ht (by omega)), term_subst_of_not_free t 910 a (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free env 909 n (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 910 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free n 910 a (termBelow_not_mem hn (by omega))] at hi
  exact impE (impE hi h1) h2

/-! ## 1. `instF_closeF_exists_closed` and `instF_closeF` -/

theorem instF_closeF_exists_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (IsFormO (.var 0))
        (.imp (CloseF (.var 1) (consL (bindVar (.var 2)) (.var 3)) (.var 0) (.var 5))
          (.ex fb2 (.and (InstF (.var 2) (.var 4) (.var 5) (.var fb2))
                         (CloseF (.var 1) (consL (bindVal (.var 2) (.var 4)) (.var 3)) (.var 0) (.var fb2)))))))))))) := by
  let P : Form := .all 705 (.all 706 (.all 707 (.all 708 (.all 709
    (.imp (CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) (.var 0) (.var 709))
      (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
                     (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 0) (.var fb2)))))))))
  have hBP : AllBoundIn 700 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))))))
  have hP795 : 795 ∉ boundVars P := fun hm => by
    simp only [P, Form.ex, Form.and, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | h | h | h; omega; omega; omega; omega; omega
    · have := closeF_boundIn (.var 705) (consL (bindVar (.var 706)) (.var 707)) (.var 0) (.var 709) 795 h; omega
    · omega
    · have := instF_boundIn (.var 706) (.var 708) (.var 709) (.var fb2) 795 h; omega
    · have := closeF_boundIn (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 0) (.var fb2) 795 h; omega
  have hP1 : AllFreeBelow 1 P := allFreeBelow_all fun z hz => by
    simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1.1 with h1 | h2
    · have h := (pair4T_vars (.var 705) (consL (bindVar (.var 706)) (.var 707)) (.var 0) (.var 709) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
      simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h
      rcases h with rfl | (rfl | rfl) | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact absurd rfl hz.1.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.1.2
    · rcases h2.1 with h2a | h2b
      · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h2a)
        simp only [Term.vars, List.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl; exact absurd rfl hz.2; exact absurd rfl hz.1.1.2; exact absurd rfl hz.1.1.1.2; exact absurd rfl h2.2
      · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 0) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2b)
        simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
        rcases h with rfl | ((rfl | rfl) | rfl) | rfl | rfl
        exact Or.inl rfl; exact absurd rfl hz.2; exact absurd rfl hz.1.1.2; exact absurd rfl hz.1.2; exact Or.inr (by omega); exact absurd rfl h2.2
  have hPSub : ∀ f, TermBelow 700 f → P.subst 0 f = .all 705 (.all 706 (.all 707 (.all 708 (.all 709
      (.imp (CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) f (.var 709))
        (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
                       (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) f (.var fb2))))))))) := fun f hf => by
    simp only [P, Form.subst, form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 0 by omega, show (709 : Nat) ≠ 0 by omega, show fb2 ≠ 0 by omega]
  have hUse : ∀ {Δ} {f p x e n a : Term}, TermBelow 700 f → TermBelow 706 p → TermBelow 707 x → TermBelow 708 e → TermBelow 709 n → TermBelow 800 a →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.all 709 (.imp (CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) f (.var 709))
        (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2)) (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) f (.var fb2)))))))))) →
      Prov Δ (CloseF p (consL (bindVar x) e) f a) → Prov Δ (.ex fb2 (.and (InstF x n a (.var fb2)) (CloseF p (consL (bindVal x n) e) f (.var fb2)))) := fun {Δ f p x e n a} hf hp hx he hn ha hall hc => by
    have s1 := allE 705 p _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))))) hp) hall
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 705 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 705) (Or.inl (by omega)), instF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega, show (709 : Nat) ≠ 705 by omega, show fb2 ≠ 705 by omega,
      term_subst_of_not_free f 705 p (termBelow_not_mem hf (by omega))] at s1
    have s2 := allE 706 x _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))))) hx) s1
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 706 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 706) (Or.inl (by omega)), instF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega, show (709 : Nat) ≠ 706 by omega, show fb2 ≠ 706 by omega,
      term_subst_of_not_free f 706 x (termBelow_not_mem hf (by omega)), term_subst_of_not_free p 706 x (termBelow_not_mem hp (by omega))] at s2
    have s3 := allE 707 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))) he) s2
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 707 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 707) (Or.inl (by omega)), instF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega, show (709 : Nat) ≠ 707 by omega, show fb2 ≠ 707 by omega,
      term_subst_of_not_free f 707 e (termBelow_not_mem hf (by omega)), term_subst_of_not_free p 707 e (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free x 707 e (termBelow_not_mem hx (by omega))] at s3
    have s4 := allE 708 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 709) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (instF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))) hn) s3
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 708 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 708) (Or.inl (by omega)), instF_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (709 : Nat) ≠ 708 by omega, show fb2 ≠ 708 by omega,
      term_subst_of_not_free f 708 n (termBelow_not_mem hf (by omega)), term_subst_of_not_free p 708 n (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free x 708 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free e 708 n (termBelow_not_mem he (by omega))] at s4
    have s5 := allE 709 a _ (safe_of_boundIn_below (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))) ha) s4
    simp only [Form.subst, form_subst_ex_ne (show fb2 ≠ 709 by omega), form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
      closeF_subst (z := 709) (Or.inl (by omega)), instF_subst (z := 709) (Or.inl (by omega)), Term.subst, ↓reduceIte, show fb2 ≠ 709 by omega,
      term_subst_of_not_free f 709 a (termBelow_not_mem hf (by omega)), term_subst_of_not_free p 709 a (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free x 709 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free e 709 a (termBelow_not_mem he (by omega)),
      term_subst_of_not_free n 709 a (termBelow_not_mem hn (by omega))] at s5
    exact impE s5 hc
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
    have hAtomStep : ∀ (tagO kPos kNeg : Nat) (isLt : Bool)
        (hkPos : (tagO = 0 ∧ kPos = 2 ∧ isLt = false ∧ false = false) ∨ (tagO = 0 ∧ kPos = 3 ∧ isLt = false ∧ false = true) ∨
                 (tagO = 1 ∧ kPos = 4 ∧ isLt = true ∧ false = false) ∨ (tagO = 1 ∧ kPos = 5 ∧ isLt = true ∧ false = true))
        (hkNeg : (tagO = 0 ∧ kNeg = 2 ∧ isLt = false ∧ true = false) ∨ (tagO = 0 ∧ kNeg = 3 ∧ isLt = false ∧ true = true) ∨
                 (tagO = 1 ∧ kNeg = 4 ∧ isLt = true ∧ true = false) ∨ (tagO = 1 ∧ kNeg = 5 ∧ isLt = true ∧ true = true))
        (hPosC : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kPos isLt false a' b' o) → Prov Δ (CloseF .zero e (tagT tagO (pairT a b)) o))
        (hNegC : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kNeg isLt true a' b' o) → Prov Δ (CloseF (.succ .zero) e (tagT tagO (pairT a b)) o))
        (hPosI : ∀ {Δ} {x n a b a' b' o}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (FoldBinR kPos isLt false a' b' o) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstF x n (tagT kPos (pairT a b)) o))
        (hNegI : ∀ {Δ} {x n a b a' b' o}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (FoldBinR kNeg isLt true a' b' o) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstF x n (tagT kNeg (pairT a b)) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))) →
        Prov [.ex hv0 (.ex hv1 (.and (.eq (.var 1) (tagT tagO (pairT (.var hv0) (.var hv1)))) (.and (IsTermO (.var hv0)) (IsTermO (.var hv1)))))] (P.subst 0 (.var 1)) :=
      fun tagO kPos kNeg isLt hkPos hkNeg hPosC hNegC hPosI hNegI hEvk => by
      refine exE2_700_head hv0 hv1 10 11 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx12 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show hv1 ≠ hv0 by omega, show (10 : Nat) ≠ hv1 by omega] at hCtx12 ⊢
      refine hGoalSub (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11))) (andEL assumeHead) ?_
      rw [hPSub _ (termBelow_tagT tagO (termBelow_pairT (tbV7 10) (tbV7 11)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 709 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)))))
      have hCtx710 : CtxFreeBelow 710 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
          (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega)))
          (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))) (termBelow_var (x := 709) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hG710 : AllFreeBelow 710 (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
          (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | ((rfl | rfl) | rfl) | (rfl | rfl) | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      have hPolBranch : ∀ (negPol : Bool) (k : Nat)
          (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨ (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
                (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨ (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true))
          (hMkC : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
            Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (CloseF (polTerm negPol) e (tagT tagO (pairT a b)) o))
          (hMkI : ∀ {Δ} {x n a b a' b' o}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
            Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (InstT x n a a') → Prov Δ (InstT x n b b') → Prov Δ (InstF x n (tagT k (pairT a b)) o)),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) (tagT tagO (pairT (.var 10) (.var 11))) (.var 709) :: _)
            (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2)) (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (tagT tagO (pairT (.var 10) (.var 11))) (.var fb2)))) :=
        fun negPol k hk hMkC hMkI => by
        have hCtx710' : CtxFreeBelow 710 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 710 negPol)) hCtx710
        refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k isLt negPol hk (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 709)
            (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_tagT tagO (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 709)
              (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_tagT tagO (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 709)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _))) hCtx710' hG710
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
            rcases hz.1 with h1 | h2 | h3
            · have h := (pair3T_vars (consL (bindVar (.var 706)) (.var 707)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
              simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (consL (bindVar (.var 706)) (.var 707)) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [consL_vars, tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 709) z h3 with h | h | h <;> simp [Term.vars] at h
              · exact Or.inl h
              · exact absurd h hz.2
              · exact Or.inr (by omega)) ?_
        simp only [form_subst_and, consT_subst, tagT_subst, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
          foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (709 : Nat) ≠ fb2 by omega,
          show (706 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (709 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
          (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
            (allFreeBelow_and (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
              (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 709) (by omega)))))
          (ctxFreeBelow_mono (by omega) hCtx710')
        refine exE1_low fb2 712 (instT_closeT_exists (tbV8 10) (tbV8 706) (tbV8 707) (tbV8 708) (tbV8 710) (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) hCtx712 (allFreeBelow_mono (by omega) hG710)
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair4T_vars (.var 706) (.var 708) (.var 710) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
              rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx713 => ?_
        simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega] at hCtx713 ⊢
        refine exE1_low fb2 713 (instT_closeT_exists (tbV8 11) (tbV8 706) (tbV8 707) (tbV8 708) (tbV8 711) (andER (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL (andER (weakHead assumeHead))))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instT_boundIn _ _ _ _) (closeT_boundIn _ _ _)) hCtx713 (allFreeBelow_mono (by omega) hG710)
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair4T_vars (.var 706) (.var 708) (.var 711) (.var fb2) z).mp (hornDerivable_freeVars instTBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair3T_vars (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
              simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
              rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx714 => ?_
        simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega] at hCtx714 ⊢
        refine exE1_low fb2 714 (foldBinR_total k isLt negPol (tbV8 712) (tbV8 713)) (by omega) ⟨by omega, by omega⟩
          (foldBinR_boundIn k isLt negPol _ _ _) hCtx714 (allFreeBelow_mono (by omega) hG710)
          (allFreeBelow_ex fun z hz => by
            rcases foldBinR_freeVars k isLt negPol (.var 712) (.var 713) (.var fb2) z hz with h | h | h <;> simp [Term.vars] at h
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl h) fun hCtx715 => ?_
        simp only [foldBinR_subst (z := fb2) (by omega) (by omega), Term.subst, ↓reduceIte, show (712 : Nat) ≠ fb2 by omega, show (713 : Nat) ≠ fb2 by omega] at hCtx715 ⊢
        refine exI_b fb2 (.var 714) _ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) (tbV8 714) ?_
        simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
          show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        refine andI ?_
          (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_tagT tagO (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 714)
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_tagT tagO (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 714)
            (eqSymm (weakHead (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMkC (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 712) (tbV8 713) (tbV8 714)
              (andER (weakHead (weakHead assumeHead))) (andER (weakHead assumeHead)) assumeHead))
        refine orE (andER (andER (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_
        · refine exE2_low_head fb0 fb1 715 716 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _)
              (allBoundIn_or (allBoundIn_and (relForm_boundIn _ _ _ _ _) (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_neg (relForm_boundIn _ _ _ _ _)) (allBoundIn_eq _ _ _ _)))))
            hCtx715 (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 708) (by omega)) (termBelow_var (x := 709) (by omega)) (termBelow_var (x := 714) (by omega))))
            (allFreeBelow_or_left (allFreeBelow_foldBinR k isLt negPol (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)) (termBelow_var (x := 709) (by omega)))) ?_
          simp only [form_subst_and, form_subst_or, Form.subst, tagT_subst, relForm_subst, polTrue_subst, polFalse_subst, Term.subst, ↓reduceIte,
            show (710 : Nat) ≠ fb0 by omega, show (711 : Nat) ≠ fb0 by omega, show (709 : Nat) ≠ fb0 by omega,
            show (710 : Nat) ≠ fb1 by omega, show (711 : Nat) ≠ fb1 by omega, show (709 : Nat) ≠ fb1 by omega, show fb1 ≠ fb0 by omega, show (715 : Nat) ≠ fb1 by omega]
          refine orE (andER (andER assumeHead)) ?_ ?_
          · refine instF_congr (tbV8 706) (tbV8 708) (termBelow_polTrue 800 negPol) (termBelow_polTrue 800 negPol) (tbV8 706) (tbV8 708) (tbV8 709) (tbV8 714)
              (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
              (eqSymm (foldBinR_const_pos_inv k isLt negPol (tbV8 715) (tbV8 716) (tbV8 714) (andEL assumeHead)
                (foldBinR_congr k isLt negPol (tbV8 712) (tbV8 713) (tbV8 714) (termBelow_constF (tbV8 715)) (termBelow_constF (tbV8 716)) (tbV8 714)
                  (instT_const_inv (tbV8 706) (tbV8 708) (tbV8 715) (tbV8 712)
                    (instT_congr (tbV8 706) (tbV8 708) (tbV8 710) (tbV8 712) (tbV8 706) (tbV8 708) (termBelow_constF (tbV8 715)) (tbV8 712)
                      (eqRefl _) (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                  (instT_const_inv (tbV8 706) (tbV8 708) (tbV8 716) (tbV8 713)
                    (instT_congr (tbV8 706) (tbV8 708) (tbV8 711) (tbV8 713) (tbV8 706) (tbV8 708) (termBelow_constF (tbV8 716)) (tbV8 713)
                      (eqRefl _) (eqRefl _) (andEL (andER (weakHead assumeHead))) (eqRefl _) (andEL (weakHead (weakHead (weakHead assumeHead))))))
                  (eqRefl _) (weakHead (weakHead assumeHead))))) ?_
            cases negPol; exact instF_true (tbV8 706) (tbV8 708); exact instF_false (tbV8 706) (tbV8 708)
          · refine instF_congr (tbV8 706) (tbV8 708) (termBelow_polFalse 800 negPol) (termBelow_polFalse 800 negPol) (tbV8 706) (tbV8 708) (tbV8 709) (tbV8 714)
              (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
              (eqSymm (foldBinR_const_neg_inv k isLt negPol (tbV8 715) (tbV8 716) (tbV8 714) (andEL assumeHead)
                (foldBinR_congr k isLt negPol (tbV8 712) (tbV8 713) (tbV8 714) (termBelow_constF (tbV8 715)) (termBelow_constF (tbV8 716)) (tbV8 714)
                  (instT_const_inv (tbV8 706) (tbV8 708) (tbV8 715) (tbV8 712)
                    (instT_congr (tbV8 706) (tbV8 708) (tbV8 710) (tbV8 712) (tbV8 706) (tbV8 708) (termBelow_constF (tbV8 715)) (tbV8 712)
                      (eqRefl _) (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                  (instT_const_inv (tbV8 706) (tbV8 708) (tbV8 716) (tbV8 713)
                    (instT_congr (tbV8 706) (tbV8 708) (tbV8 711) (tbV8 713) (tbV8 706) (tbV8 708) (termBelow_constF (tbV8 716)) (tbV8 713)
                      (eqRefl _) (eqRefl _) (andEL (andER (weakHead assumeHead))) (eqRefl _) (andEL (weakHead (weakHead (weakHead assumeHead))))))
                  (eqRefl _) (weakHead (weakHead assumeHead))))) ?_
            cases negPol; exact instF_false (tbV8 706) (tbV8 708); exact instF_true (tbV8 706) (tbV8 708)
        · exact instF_congr (tbV8 706) (tbV8 708) (termBelow_tagT k (termBelow_pairT (tbV8 710) (tbV8 711))) (tbV8 714)
            (tbV8 706) (tbV8 708) (tbV8 709) (tbV8 714) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _)
            (hMkI (tbV8 706) (tbV8 708) (tbV8 710) (tbV8 711) (tbV8 712) (tbV8 713) (tbV8 714)
              (weakHead assumeHead) (andEL (weakHead (weakHead (weakHead assumeHead)))) (andEL (weakHead (weakHead assumeHead))))
      exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_tagT tagO (termBelow_pairT (tbV8 10) (tbV8 11))) (tbV8 709) assumeHead)
        (hPolBranch false kPos hkPos hPosC hPosI) (hPolBranch true kNeg hkNeg hNegC hNegI)
    rw [hEvEq] at hEv2 ⊢
    refine orE5_head
      (hAtomStep 0 2 3 false (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) closeF_eqn_pos closeF_eqn_neg instF_eq instF_neq (allFreeBelow_or_left hEv2))
      (hAtomStep 1 4 5 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) closeF_ltn_pos closeF_ltn_neg instF_lt instF_ge (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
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
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 709 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)))))
      have hCtx710 : CtxFreeBelow 710 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
          (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega)))
          (termBelow_impO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 709) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hG710 : AllFreeBelow 710 (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
          (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (impO (.var 10) (.var 11)) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (impO (.var 10) (.var 11)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | ((rfl | rfl) | rfl) | (rfl | rfl) | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      have hPolBranch : ∀ (negPol : Bool)
          (hMkC : ∀ {Δ} {e a b a' b'}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
            Prov Δ (CloseF (polTerm (!negPol)) e a a') → Prov Δ (CloseF (polTerm negPol) e b b') →
            Prov Δ (CloseF (polTerm negPol) e (impO a b) (tagT (if negPol then 6 else 7) (pairT a' b'))))
          (hMkI : ∀ {Δ} {x n a b a' b'}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
            Prov Δ (InstF x n a a') → Prov Δ (InstF x n b b') →
            Prov Δ (InstF x n (tagT (if negPol then 6 else 7) (pairT a b)) (tagT (if negPol then 6 else 7) (pairT a' b')))),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) (impO (.var 10) (.var 11)) (.var 709) :: _)
            (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2)) (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (impO (.var 10) (.var 11)) (.var fb2)))) :=
        fun negPol hMkC hMkI => by
        let outK : Nat := if negPol then 6 else 7
        have hCtx710' : CtxFreeBelow 710 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 710 negPol)) hCtx710
        refine exE2_low fb2 fb3 710 711 (closeF_imp_inv negPol (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 709)
            (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_impO (tbV8 10) (tbV8 11)) (tbV8 709)
              (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_impO (tbV8 10) (tbV8 11)) (tbV8 709)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))) hCtx710' hG710
          (allFreeBelow_ex fun z hz => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz.1 with h1 | h2 | rfl | rfl | rfl
            · have h := (pair4T_vars (polTerm (!negPol)) (consL (bindVar (.var 706)) (.var 707)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
              simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 706)) (.var 707)) (.var 11) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
              simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
            · exact Or.inr (by omega)
            · exact Or.inl rfl
            · exact absurd rfl hz.2) ?_
        simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
          closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (709 : Nat) ≠ fb2 by omega,
          show (706 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (10 : Nat) ≠ fb3 by omega, show (11 : Nat) ≠ fb3 by omega, show (709 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
        have hCtx712 : CtxFreeBelow 712 _ := ctxFreeBelow_cons
          (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 712 (!negPol)) (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 710) (by omega))))
            (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_polTerm 712 negPol) (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 711) (by omega))))
              (allFreeBelow_eq (termBelow_var (x := 709) (by omega)) (termBelow_tagT outK (termBelow_pairT (termBelow_var (x := 710) (by omega)) (termBelow_var (x := 711) (by omega)))))))
          (ctxFreeBelow_mono (by omega) hCtx710')
        refine exE1_low fb2 712 (hUse (tbV7 10) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)) (tbV8 710)
            (weakHead (weakHead (weakHead hIH1))) (andEL assumeHead))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) hCtx712 (allFreeBelow_mono (by omega) hG710)
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair4T_vars (.var 706) (.var 708) (.var 710) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair4T_vars (polTerm (!negPol)) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
              simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun hCtx713 => ?_
        simp only [form_subst_and, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega] at hCtx713 ⊢
        refine exE1_low fb2 713 (hUse (tbV7 11) (termBelow_polTerm 706 negPol) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)) (tbV8 711)
            (weakHead (weakHead (weakHead (weakHead hIH2)))) (andEL (andER (weakHead assumeHead))))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) hCtx713 (allFreeBelow_mono (by omega) hG710)
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair4T_vars (.var 706) (.var 708) (.var 711) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair4T_vars (polTerm negPol) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
              simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (711 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (tagT outK (pairT (.var 712) (.var 713))) _ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) (termBelow_tagT outK (termBelow_pairT (tbV8 712) (tbV8 713))) ?_
        simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
          show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
        exact andI
          (instF_congr (tbV8 706) (tbV8 708) (termBelow_tagT outK (termBelow_pairT (tbV8 710) (tbV8 711))) (termBelow_tagT outK (termBelow_pairT (tbV8 712) (tbV8 713)))
            (tbV8 706) (tbV8 708) (tbV8 709) (termBelow_tagT outK (termBelow_pairT (tbV8 712) (tbV8 713)))
            (eqRefl _) (eqRefl _) (eqSymm (andER (andER (weakHead (weakHead assumeHead))))) (eqRefl _)
            (hMkI (tbV8 706) (tbV8 708) (tbV8 710) (tbV8 711) (tbV8 712) (tbV8 713) (andEL (weakHead assumeHead)) (andEL assumeHead)))
          (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_impO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 712) (tbV8 713)))
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_impO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 712) (tbV8 713)))
            (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMkC (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 712) (tbV8 713) (andER (weakHead assumeHead)) (andER assumeHead)))
      exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_impO (tbV8 10) (tbV8 11)) (tbV8 709) assumeHead)
        (hPolBranch false closeF_imp_pos instF_or) (hPolBranch true closeF_imp_neg instF_and)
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
      refine allI 705 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx11 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx11 (by omega)) (allI 709 (ctxFreeBelow_fresh hCtx11 (by omega)) (impI ?_)))))
      have hCtx710 : CtxFreeBelow 710 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
          (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega)))
          (termBelow_negO (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 709) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx11)
      have hG710 : AllFreeBelow 710 (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
          (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (negO (.var 10)) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (negO (.var 10)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | ((rfl | rfl) | rfl) | rfl | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      have hPolBranch : ∀ (negPol : Bool)
          (hMkC : ∀ {Δ} {e a o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 o → Prov Δ (CloseF (polTerm (!negPol)) e a o) → Prov Δ (CloseF (polTerm negPol) e (negO a) o)),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) (negO (.var 10)) (.var 709) :: _)
            (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2)) (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (negO (.var 10)) (.var fb2)))) :=
        fun negPol hMkC => by
        refine exE1_low fb2 710 (hUse (tbV7 10) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (termBelow_var (x := 708) (by omega)) (tbV8 709)
            (weakHead (weakHead hIH)) (closeF_neg_inv negPol (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (tbV8 10) (tbV8 709)
              (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_negO (tbV8 10)) (tbV8 709)
                (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_negO (tbV8 10)) (tbV8 709)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead))))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 710 negPol)) hCtx710) hG710
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append] at hz
            rcases hz with h1 | h2
            · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
              simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · have h := (pair4T_vars (polTerm (!negPol)) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
              simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
        simp only [form_subst_and, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        refine exI_b fb2 (.var 710) _ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) (tbV8 710) ?_
        simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega]
        exact andI (andEL assumeHead)
          (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_negO (tbV8 10)) (tbV8 710)
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_negO (tbV8 10)) (tbV8 710)
            (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMkC (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (tbV8 10) (tbV8 710) (andER assumeHead)))
      exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_negO (tbV8 10)) (tbV8 709) assumeHead)
        (hPolBranch false closeF_neg_pos) (hPolBranch true closeF_neg_neg)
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
      refine allI 705 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx12 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx12 (by omega)) (allI 709 (ctxFreeBelow_fresh hCtx12 (by omega)) (impI ?_)))))
      have hCtx710 : CtxFreeBelow 710 _ := ctxFreeBelow_cons
        (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
          (termBelow_consL (termBelow_bindVar (termBelow_var (x := 706) (by omega))) (termBelow_var (x := 707) (by omega)))
          (termBelow_allO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 709) (by omega))))
        (ctxFreeBelow_mono (by omega) hCtx12)
      have hG710 : AllFreeBelow 710 (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2))
          (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (allO (.var 10) (.var 11)) (.var fb2)))) :=
        allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append] at hz
          rcases hz with h1 | h2
          · have h := (pair4T_vars (.var 706) (.var 708) (.var 709) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
            simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
          · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (allO (.var 10) (.var 11)) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
            simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
            rcases h with rfl | ((rfl | rfl) | rfl) | (rfl | rfl) | rfl
            exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
      have hPolBranch : ∀ (negPol : Bool)
          (hMkC : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
            Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') →
            Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT (if negPol then 9 else 8) (pairT v a'))))
          (hMkIEq : ∀ {Δ} {x n a}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 a →
            Prov Δ (InstF x n (tagT (if negPol then 9 else 8) (pairT x a)) (tagT (if negPol then 9 else 8) (pairT x a))))
          (hMkINe : ∀ {Δ} {x n y a a'}, TermBelow 800 x → TermBelow 800 n → TermBelow 800 y → TermBelow 800 a → TermBelow 800 a' →
            Prov Δ (.neg (.eq y x)) → Prov Δ (InstF x n a a') →
            Prov Δ (InstF x n (tagT (if negPol then 9 else 8) (pairT y a)) (tagT (if negPol then 9 else 8) (pairT y a')))),
          Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVar (.var 706)) (.var 707)) (allO (.var 10) (.var 11)) (.var 709) :: _)
            (.ex fb2 (.and (InstF (.var 706) (.var 708) (.var 709) (.var fb2)) (CloseF (.var 705) (consL (bindVal (.var 706) (.var 708)) (.var 707)) (allO (.var 10) (.var 11)) (.var fb2)))) :=
        fun negPol hMkC hMkIEq hMkINe => by
        let outK : Nat := if negPol then 9 else 8
        have hCtx710' : CtxFreeBelow 710 _ := ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 710 negPol)) hCtx710
        refine exE1_low fb2 710 (closeF_all_inv negPol (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 709)
            (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 709)
              (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 709)
              assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
          (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) hCtx710' hG710
          (allFreeBelow_ex fun z hz => by
            simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl
            · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 10)) (consL (bindVar (.var 706)) (.var 707))) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
              simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
              rcases h with (rfl | rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inl rfl) fun hCtx711 => ?_
        simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (709 : Nat) ≠ fb2 by omega] at hCtx711 ⊢
        refine orE (em (.eq (.var 10) (.var 706))) ?_ ?_
        · refine exI_b fb2 (.var 709) _ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) (tbV8 709) ?_
          simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
          exact andI
            (instF_congr (tbV8 706) (tbV8 708) (termBelow_tagT outK (termBelow_pairT (tbV8 706) (tbV8 710))) (termBelow_tagT outK (termBelow_pairT (tbV8 706) (tbV8 710)))
              (tbV8 706) (tbV8 708) (tbV8 709) (tbV8 709) (eqRefl _) (eqRefl _)
              (eqTrans (b := tagT outK (pairT (.var 10) (.var 710)))
                (tag_congr outK (pair_congr (eqSymm assumeHead) (eqRefl (.var 710)))) (eqSymm (andER (weakHead assumeHead))))
              (eqTrans (b := tagT outK (pairT (.var 10) (.var 710)))
                (tag_congr outK (pair_congr (eqSymm assumeHead) (eqRefl (.var 710)))) (eqSymm (andER (weakHead assumeHead))))
              (hMkIEq (tbV8 706) (tbV8 708) (tbV8 710)))
            (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 710)))
              (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 709)
              (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _) (eqRefl _) (eqSymm (andER (weakHead assumeHead)))
              (hMkC (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 710)
                (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707))) (tbV8 11) (tbV8 710)
                  (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 10)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707))) (tbV8 11) (tbV8 710)
                  (eqRefl _) (cons_congr (tag_congr 0 (eqSymm assumeHead)) (eqRefl _)) (eqRefl _) (eqRefl _)
                  (closeF_envEq (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)))
                    (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707))) (tbV8 11) (tbV8 710)
                    (envEq_trans (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)))
                      (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)))
                      (envEq_shadow_var_var (tbV8 706) (tbV8 707))
                      (envEq_symm (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)))
                        (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (envEq_shadow_var_val (tbV8 706) (tbV8 708) (tbV8 707))))
                    (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 10)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707))) (tbV8 11) (tbV8 710)
                      (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707))) (tbV8 11) (tbV8 710)
                      (eqRefl _) (cons_congr (tag_congr 0 assumeHead) (eqRefl _)) (eqRefl _) (eqRefl _) (andEL (weakHead assumeHead)))))))
        · refine exE1_low fb2 711 (hUse (tbV7 11) (termBelow_polTerm 706 negPol) (termBelow_var (x := 706) (by omega))
              (termBelow_consL (termBelow_bindVar (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 707) (by omega)))
              (termBelow_var (x := 708) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead (weakHead hIH))))
              (closeF_envEq (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVar (tbV8 10)) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)))
                (termBelow_consL (termBelow_bindVar (tbV8 706)) (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 707))) (tbV8 11) (tbV8 710)
                (envEq_swap_var_var (tbV8 10) (tbV8 706) (tbV8 707) assumeHead) (andEL (weakHead assumeHead))))
            (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))
            (ctxFreeBelow_cons (allFreeBelow_neg (allFreeBelow_eq (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 706) (by omega)))) hCtx711)
            (allFreeBelow_mono (by omega) hG710)
            (allFreeBelow_ex fun z hz => by
              simp only [Form.and, Form.freeVars, List.mem_append] at hz
              rcases hz with h1 | h2
              · have h := (pair4T_vars (.var 706) (.var 708) (.var 710) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
                simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair4T_vars (polTerm negPol) (consL (bindVal (.var 706) (.var 708)) (consL (bindVar (.var 10)) (.var 707))) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
                simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
                rcases h with ((rfl | rfl) | rfl | rfl) | rfl | rfl
                exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
          simp only [form_subst_and, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega, show (710 : Nat) ≠ fb2 by omega]
          refine exI_b fb2 (tagT outK (pairT (.var 10) (.var 711))) _ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 711))) ?_
          simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (705 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (709 : Nat) ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (11 : Nat) ≠ fb2 by omega]
          exact andI
            (instF_congr (tbV8 706) (tbV8 708) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 710))) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 711)))
              (tbV8 706) (tbV8 708) (tbV8 709) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 711)))
              (eqRefl _) (eqRefl _) (eqSymm (andER (weakHead (weakHead assumeHead)))) (eqRefl _)
              (hMkINe (tbV8 706) (tbV8 708) (tbV8 10) (tbV8 710) (tbV8 711) (weakHead assumeHead) (andEL assumeHead)))
            (closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 711)))
              (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (termBelow_tagT outK (termBelow_pairT (tbV8 10) (tbV8 711)))
              (eqSymm (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (eqRefl _) (eqRefl _)
              (hMkC (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)) (tbV8 10) (tbV8 11) (tbV8 711)
                (closeF_envEq (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 707)))
                  (termBelow_consL (termBelow_bindVar (tbV8 10)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707))) (tbV8 11) (tbV8 711)
                  (envEq_symm (termBelow_consL (termBelow_bindVar (tbV8 10)) (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (tbV8 707)))
                    (termBelow_consL (termBelow_bindVal (tbV8 706) (tbV8 708)) (termBelow_consL (termBelow_bindVar (tbV8 10)) (tbV8 707)))
                    (envEq_swap_var_val (tbV8 10) (tbV8 706) (tbV8 708) (tbV8 707) (weakHead assumeHead))) (andER assumeHead))))
      exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVar (tbV8 706)) (tbV8 707)) (termBelow_allO (tbV8 10) (tbV8 11)) (tbV8 709) assumeHead)
        (hPolBranch false closeF_all_pos instF_all_eq instF_all_ne) (hPolBranch true closeF_all_neg instF_ex_eq instF_ex_ne)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI ?_)))))))
  have h0 := allE (Γ := [CloseF (.var 1) (consL (bindVar (.var 2)) (.var 3)) (.var 0) (.var 5), IsFormO (.var 0)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  exact hUse (tbV7 0) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 4) (by omega)) (tbV8 5)
    (impE h0 (weakHead assumeHead)) assumeHead

theorem instF_closeF {Γ : List Form} {pol x env n f a b : Term}
    (hpol : TermBelow 800 pol) (hx : TermBelow 800 x) (henv : TermBelow 800 env) (hn : TermBelow 800 n)
    (hf : TermBelow 800 f) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : Prov Γ (CloseF pol (consL (bindVar x) env) f a)) (hi : Prov Γ (InstF x n a b)) :
    Prov Γ (CloseF pol (consL (bindVal x n) env) f b) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (CloseF (.var 0) (consL (bindVar (.var 1)) (.var 2)) (.var 4) (.var 5))
        (.imp (InstF (.var 1) (.var 3) (.var 5) (.var 6))
          (CloseF (.var 0) (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 4) (.var 6))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (impI (impI ?_))))))))
    have hEx : Prov [InstF (.var 1) (.var 3) (.var 5) (.var 6), CloseF (.var 0) (consL (bindVar (.var 1)) (.var 2)) (.var 4) (.var 5)]
        (.ex fb2 (.and (InstF (.var 1) (.var 3) (.var 5) (.var fb2)) (CloseF (.var 0) (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 4) (.var fb2)))) := by
      have h0 := inst012345 (Γ := [InstF (.var 1) (.var 3) (.var 5) (.var 6), CloseF (.var 0) (consL (bindVar (.var 1)) (.var 2)) (.var 4) (.var 5)]) instF_closeF_exists_closed
        (allBoundIn_imp (isFormO_boundIn _) (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))))
        (tbV8 4) (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3) (tbV8 5)
      simp only [Form.subst, form_subst_and, consT_subst, tagT_subst, Code.pairT_subst,
        form_subst_ex_ne (show fb2 ≠ 0 by omega), form_subst_ex_ne (show fb2 ≠ 1 by omega), form_subst_ex_ne (show fb2 ≠ 2 by omega),
        form_subst_ex_ne (show fb2 ≠ 3 by omega), form_subst_ex_ne (show fb2 ≠ 4 by omega), form_subst_ex_ne (show fb2 ≠ 5 by omega),
        form_subst_ex_ne (show fb2 ≠ 906 by omega), form_subst_ex_ne (show fb2 ≠ 907 by omega), form_subst_ex_ne (show fb2 ≠ 908 by omega),
        form_subst_ex_ne (show fb2 ≠ 909 by omega), form_subst_ex_ne (show fb2 ≠ 910 by omega), form_subst_ex_ne (show fb2 ≠ 911 by omega),
        isFormO_subst (x := 0) (Or.inl (by omega)), isFormO_subst (x := 1) (Or.inl (by omega)), isFormO_subst (x := 2) (Or.inl (by omega)),
        isFormO_subst (x := 3) (Or.inl (by omega)), isFormO_subst (x := 4) (Or.inl (by omega)), isFormO_subst (x := 5) (Or.inl (by omega)),
        isFormO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)),
        isFormO_subst (x := 909) (Or.inr (by omega)), isFormO_subst (x := 910) (Or.inr (by omega)), isFormO_subst (x := 911) (Or.inr (by omega)),
        closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)),
        closeF_subst (z := 3) (Or.inl (by omega)), closeF_subst (z := 4) (Or.inl (by omega)), closeF_subst (z := 5) (Or.inl (by omega)),
        closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)),
        closeF_subst (z := 909) (Or.inr (by omega)), closeF_subst (z := 910) (Or.inr (by omega)), closeF_subst (z := 911) (Or.inr (by omega)),
        instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)),
        instF_subst (z := 3) (Or.inl (by omega)), instF_subst (z := 4) (Or.inl (by omega)), instF_subst (z := 5) (Or.inl (by omega)),
        instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)),
        instF_subst (z := 909) (Or.inr (by omega)), instF_subst (z := 910) (Or.inr (by omega)), instF_subst (z := 911) (Or.inr (by omega)),
        Term.subst, ↓reduceIte,
        show fb2 ≠ 0 by omega, show fb2 ≠ 1 by omega, show fb2 ≠ 2 by omega, show fb2 ≠ 3 by omega, show fb2 ≠ 4 by omega, show fb2 ≠ 5 by omega,
        show fb2 ≠ 906 by omega, show fb2 ≠ 907 by omega, show fb2 ≠ 908 by omega, show fb2 ≠ 909 by omega, show fb2 ≠ 910 by omega, show fb2 ≠ 911 by omega,
        show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
        show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
        show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
        show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
        show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
        show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
        show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
        show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
        show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
        show (4 : Nat) ≠ 907 by omega, show (4 : Nat) ≠ 908 by omega, show (4 : Nat) ≠ 909 by omega, show (4 : Nat) ≠ 910 by omega, show (4 : Nat) ≠ 911 by omega,
        show (0 : Nat) ≠ 908 by omega, show (0 : Nat) ≠ 909 by omega, show (0 : Nat) ≠ 910 by omega, show (0 : Nat) ≠ 911 by omega,
        show (1 : Nat) ≠ 909 by omega, show (1 : Nat) ≠ 910 by omega, show (1 : Nat) ≠ 911 by omega, show (2 : Nat) ≠ 910 by omega, show (2 : Nat) ≠ 911 by omega, show (3 : Nat) ≠ 911 by omega] at h0
      exact impE (impE h0 (closeF_isFormO (tbV8 0) (termBelow_consL (termBelow_bindVar (tbV8 1)) (tbV8 2)) (tbV8 4) (tbV8 5) (weakHead assumeHead))) (weakHead assumeHead)
    refine exE1_low fb2 10 hEx (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_consL (termBelow_bindVar (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)))) (ctxFreeBelow_nil 7)))
      (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_consL (termBelow_bindVal (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega))) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 6) (by omega))))
      (allFreeBelow_ex fun z hz => by
        simp only [Form.and, Form.freeVars, List.mem_append] at hz
        rcases hz with h1 | h2
        · have h := (pair4T_vars (.var 1) (.var 3) (.var 5) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
          simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
        · have h := (pair4T_vars (.var 0) (consL (bindVal (.var 1) (.var 3)) (.var 2)) (.var 4) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
          simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
          rcases h with rfl | ((rfl | rfl) | rfl) | rfl | rfl
          exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, instF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (0 : Nat) ≠ fb2 by omega, show (1 : Nat) ≠ fb2 by omega, show (2 : Nat) ≠ fb2 by omega, show (3 : Nat) ≠ fb2 by omega, show (4 : Nat) ≠ fb2 by omega, show (5 : Nat) ≠ fb2 by omega]
    exact closeF_congr (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 3)) (tbV8 2)) (tbV8 4) (tbV8 10)
      (tbV8 0) (termBelow_consL (termBelow_bindVal (tbV8 1) (tbV8 3)) (tbV8 2)) (tbV8 4) (tbV8 6)
      (eqRefl _) (eqRefl _) (eqRefl _) (instF_unique (tbV8 1) (tbV8 3) (tbV8 5) (tbV8 10) (tbV8 6) (andEL assumeHead) (weakHead assumeHead)) (andER assumeHead)
  have h0 := inst0123456 (Γ := Γ) hClosed (allBoundIn_imp (closeF_boundIn _ _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))) hpol hx henv hn hf ha hb
  simp only [Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 4) (Or.inl (by omega)), closeF_subst (z := 5) (Or.inl (by omega)), closeF_subst (z := 6) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    closeF_subst (z := 910) (Or.inr (by omega)), closeF_subst (z := 911) (Or.inr (by omega)), closeF_subst (z := 912) (Or.inr (by omega)),
    instF_subst (z := 0) (Or.inl (by omega)), instF_subst (z := 1) (Or.inl (by omega)), instF_subst (z := 2) (Or.inl (by omega)), instF_subst (z := 3) (Or.inl (by omega)),
    instF_subst (z := 4) (Or.inl (by omega)), instF_subst (z := 5) (Or.inl (by omega)), instF_subst (z := 6) (Or.inl (by omega)),
    instF_subst (z := 906) (Or.inr (by omega)), instF_subst (z := 907) (Or.inr (by omega)), instF_subst (z := 908) (Or.inr (by omega)), instF_subst (z := 909) (Or.inr (by omega)),
    instF_subst (z := 910) (Or.inr (by omega)), instF_subst (z := 911) (Or.inr (by omega)), instF_subst (z := 912) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega, show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega,
    term_subst_of_not_free pol 907 x (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 908 env (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 909 n (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 910 f (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free pol 911 a (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 912 b (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free x 908 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 n (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 f (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 a (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 912 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free env 909 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 910 f (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free env 911 a (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 912 b (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free n 910 f (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 911 a (termBelow_not_mem hn (by omega)), term_subst_of_not_free n 912 b (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free f 911 a (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 912 b (termBelow_not_mem hf (by omega)), term_subst_of_not_free a 912 b (termBelow_not_mem ha (by omega))] at h0
  exact impE (impE h0 hc) hi

/-! ## 2. `closeF_substFO_closed` and `closeF_substFO` -/

theorem closeF_substFO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (SubstFO (.var 0) (.var 1) (.var 2) (.var 3))
        (.imp (SafeSubstO (.var 0) (.var 1) (.var 2))
          (.imp (CloseT (.var 5) (.var 1) (constF (.var 6)))
            (.iff (CloseF (.var 4) (consL (bindVal (.var 0) (.var 6)) (.var 5)) (.var 2) (.var 7))
                  (CloseF (.var 4) (.var 5) (.var 3) (.var 7)))))))))))))) := by
  let Q : Form := .all 705 (.all 706 (.all 707 (.all 708
    (.imp (SafeSubstO (.var 0) (.var 1) (.var 2))
      (.imp (CloseT (.var 706) (.var 1) (constF (.var 707)))
        (.iff (CloseF (.var 705) (consL (bindVal (.var 0) (.var 707)) (.var 706)) (.var 2) (.var 708))
              (CloseF (.var 705) (.var 706) (.var 3) (.var 708))))))))
  have hBQ : AllBoundIn 704 906 Q :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (safeSubstO_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
          (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))))
  have hQ795 : 795 ∉ boundVars Q := fun hm => by
    simp only [Q, Form.iff, Form.and, boundVars, List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h | h | h | ((h | h) | (h | h))
    · omega
    · omega
    · omega
    · omega
    · have := safeSubstO_boundIn (.var 0) (.var 1) (.var 2) 795 h; omega
    · have := closeT_boundIn (.var 706) (.var 1) (constF (.var 707)) 795 h; omega
    · have := closeF_boundIn (.var 705) (consL (bindVal (.var 0) (.var 707)) (.var 706)) (.var 2) (.var 708) 795 h; omega
    · have := closeF_boundIn (.var 705) (.var 706) (.var 3) (.var 708) 795 h; omega
    · have := closeF_boundIn (.var 705) (.var 706) (.var 3) (.var 708) 795 h; omega
    · have := closeF_boundIn (.var 705) (consL (bindVal (.var 0) (.var 707)) (.var 706)) (.var 2) (.var 708) 795 h; omega
  have hQ4 : AllFreeBelow 4 Q := allFreeBelow_all fun z hz => by
    simp only [Form.iff, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz.1.1.1 with h0 | h1 | ((h2 | h3) | (h4 | h5))
    · have h := (pair3T_vars (.var 0) (.var 1) (.var 2) z).mp (hornDerivable_freeVars safeSubstOBody_valid _ z h0)
      simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)
    · have h := (pair3T_vars (.var 706) (.var 1) (constF (.var 707)) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
      simp only [tagT_vars, Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.2
    · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 0) (.var 707)) (.var 706)) (.var 2) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
      simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
      rcases h with rfl | ((rfl | rfl) | rfl) | rfl | rfl
      exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 3) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h3)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pair4T_vars (.var 705) (.var 706) (.var 3) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h4)
      simp only [Term.vars, List.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
    · have h := (pair4T_vars (.var 705) (consL (bindVal (.var 0) (.var 707)) (.var 706)) (.var 2) (.var 708) z).mp (hornDerivable_freeVars closeFBody_valid _ z h5)
      simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
      rcases h with rfl | ((rfl | rfl) | rfl) | rfl | rfl
      exact Or.inl rfl; exact Or.inr (by omega); exact absurd rfl hz.1.2; exact absurd rfl hz.2; exact Or.inr (by omega); exact absurd rfl hz.1.1.2
  have hQ4AtEq : ∀ x w f g, TermBelow 700 x → TermBelow 700 w → TermBelow 700 f → TermBelow 700 g →
      Q4At Q x w f g = .all 705 (.all 706 (.all 707 (.all 708
        (.imp (SafeSubstO x w f) (.imp (CloseT (.var 706) w (constF (.var 707)))
          (.iff (CloseF (.var 705) (consL (bindVal x (.var 707)) (.var 706)) f (.var 708)) (CloseF (.var 705) (.var 706) g (.var 708)))))))) := fun x w f g hx hw hf hg => by
    simp only [Q4At, Q, Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := 0) (Or.inl (by omega)), safeSubstO_subst (z := 1) (Or.inl (by omega)), safeSubstO_subst (z := 2) (Or.inl (by omega)), safeSubstO_subst (z := 3) (Or.inl (by omega)),
      safeSubstO_subst (z := 700) (Or.inl (by omega)), safeSubstO_subst (z := 701) (Or.inl (by omega)), safeSubstO_subst (z := 702) (Or.inl (by omega)), safeSubstO_subst (z := 703) (Or.inl (by omega)),
      closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
      closeT_subst (z := 700) (Or.inl (by omega)), closeT_subst (z := 701) (Or.inl (by omega)), closeT_subst (z := 702) (Or.inl (by omega)), closeT_subst (z := 703) (Or.inl (by omega)),
      closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
      closeF_subst (z := 700) (Or.inl (by omega)), closeF_subst (z := 701) (Or.inl (by omega)), closeF_subst (z := 702) (Or.inl (by omega)), closeF_subst (z := 703) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (705 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 1 by omega, show (705 : Nat) ≠ 2 by omega, show (705 : Nat) ≠ 3 by omega,
      show (705 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 703 by omega,
      show (706 : Nat) ≠ 0 by omega, show (706 : Nat) ≠ 1 by omega, show (706 : Nat) ≠ 2 by omega, show (706 : Nat) ≠ 3 by omega,
      show (706 : Nat) ≠ 700 by omega, show (706 : Nat) ≠ 701 by omega, show (706 : Nat) ≠ 702 by omega, show (706 : Nat) ≠ 703 by omega,
      show (707 : Nat) ≠ 0 by omega, show (707 : Nat) ≠ 1 by omega, show (707 : Nat) ≠ 2 by omega, show (707 : Nat) ≠ 3 by omega,
      show (707 : Nat) ≠ 700 by omega, show (707 : Nat) ≠ 701 by omega, show (707 : Nat) ≠ 702 by omega, show (707 : Nat) ≠ 703 by omega,
      show (708 : Nat) ≠ 0 by omega, show (708 : Nat) ≠ 1 by omega, show (708 : Nat) ≠ 2 by omega, show (708 : Nat) ≠ 3 by omega,
      show (708 : Nat) ≠ 700 by omega, show (708 : Nat) ≠ 701 by omega, show (708 : Nat) ≠ 702 by omega, show (708 : Nat) ≠ 703 by omega,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
      show (700 : Nat) ≠ 1 by omega, show (700 : Nat) ≠ 2 by omega, show (700 : Nat) ≠ 3 by omega, show (701 : Nat) ≠ 2 by omega, show (701 : Nat) ≠ 3 by omega, show (702 : Nat) ≠ 3 by omega,
      show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 702 by omega,
      term_subst_of_not_free x 701 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 702 f (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 703 g (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free w 702 f (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 703 g (termBelow_not_mem hw (by omega)), term_subst_of_not_free f 703 g (termBelow_not_mem hf (by omega))]
  have hUse : ∀ {Δ} {x w f g p e n o : Term}, TermBelow 700 x → TermBelow 700 w → TermBelow 700 f → TermBelow 700 g →
      TermBelow 706 p → TermBelow 707 e → TermBelow 708 n → TermBelow 800 o →
      Prov Δ (.all 705 (.all 706 (.all 707 (.all 708 (.imp (SafeSubstO x w f) (.imp (CloseT (.var 706) w (constF (.var 707)))
        (.iff (CloseF (.var 705) (consL (bindVal x (.var 707)) (.var 706)) f (.var 708)) (CloseF (.var 705) (.var 706) g (.var 708))))))))) →
      Prov Δ (SafeSubstO x w f) → Prov Δ (CloseT e w (constF n)) →
      Prov Δ (.iff (CloseF p (consL (bindVal x n) e) f o) (CloseF p e g o)) := fun {Δ x w f g p e n o} hx hw hf hg hp he hn ho hall hsafe hcw => by
    have s1 := allE 705 p _ (safe_of_boundIn_below (allBoundIn_all (lo := 706) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (safeSubstO_boundIn _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))))) hp) hall
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := 705) (Or.inl (by omega)), closeT_subst (z := 705) (Or.inl (by omega)), closeF_subst (z := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (706 : Nat) ≠ 705 by omega, show (707 : Nat) ≠ 705 by omega, show (708 : Nat) ≠ 705 by omega,
      term_subst_of_not_free x 705 p (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 705 p (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free f 705 p (termBelow_not_mem hf (by omega)), term_subst_of_not_free g 705 p (termBelow_not_mem hg (by omega))] at s1
    have s2 := allE 706 e _ (safe_of_boundIn_below (allBoundIn_all (lo := 707) (hi := 906) (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (safeSubstO_boundIn _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _))))))) he) s1
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := 706) (Or.inl (by omega)), closeT_subst (z := 706) (Or.inl (by omega)), closeF_subst (z := 706) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (707 : Nat) ≠ 706 by omega, show (708 : Nat) ≠ 706 by omega,
      term_subst_of_not_free x 706 e (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 706 e (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free f 706 e (termBelow_not_mem hf (by omega)), term_subst_of_not_free g 706 e (termBelow_not_mem hg (by omega)),
      term_subst_of_not_free p 706 e (termBelow_not_mem hp (by omega))] at s2
    have s3 := allE 707 n _ (safe_of_boundIn_below (allBoundIn_all (lo := 708) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (safeSubstO_boundIn _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (closeT_boundIn _ _ _))
        (allBoundIn_iff (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (closeF_boundIn _ _ _ _)))))) hn) s2
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := 707) (Or.inl (by omega)), closeT_subst (z := 707) (Or.inl (by omega)), closeF_subst (z := 707) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (708 : Nat) ≠ 707 by omega,
      term_subst_of_not_free x 707 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 707 n (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free f 707 n (termBelow_not_mem hf (by omega)), term_subst_of_not_free g 707 n (termBelow_not_mem hg (by omega)),
      term_subst_of_not_free p 707 n (termBelow_not_mem hp (by omega)), term_subst_of_not_free e 707 n (termBelow_not_mem he (by omega))] at s3
    have s4 := allE 708 o _ (safe_of_boundIn_below (allBoundIn_imp (safeSubstO_boundIn _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _)
      (allBoundIn_iff (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _)))) ho) s3
    simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
      safeSubstO_subst (z := 708) (Or.inl (by omega)), closeT_subst (z := 708) (Or.inl (by omega)), closeF_subst (z := 708) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      term_subst_of_not_free x 708 o (termBelow_not_mem hx (by omega)), term_subst_of_not_free w 708 o (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free f 708 o (termBelow_not_mem hf (by omega)), term_subst_of_not_free g 708 o (termBelow_not_mem hg (by omega)),
      term_subst_of_not_free p 708 o (termBelow_not_mem hp (by omega)), term_subst_of_not_free e 708 o (termBelow_not_mem he (by omega)),
      term_subst_of_not_free n 708 o (termBelow_not_mem hn (by omega))] at s4
    exact impE (impE s4 hsafe) hcw
  have hInd : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (SubstFO (.var 0) (.var 1) (.var 2) (.var 3)) Q))))) := by
    refine horn_ind4_closed substFOBody_valid Q hBQ hQ795 hQ4 ?_
    have hEv2 := allFreeBelow_horn_ind_eval substFOBody_valid (P4 Q) (p4_freeBelow1 hQ4) (N := 2) (by omega)
    have hPAtSub : ∀ {z : Nat} {t s : Term}, z ≠ 795 → 1 ≤ z → (PAt 795 ((P4 Q).subst 0 (.var 795)) t).subst z s = PAt 795 ((P4 Q).subst 0 (.var 795)) (t.subst z s) := fun {z t s} h1 h2 => by
      simp only [PAt, form_subst_ex_ne (Ne.symm h1), form_subst_and, Form.subst, Term.subst, Ne.symm h1, ↓reduceIte,
        Horn.form_subst_of_not_free ((P4 Q).subst 0 (.var 795)) z s (fun hm => by rcases form_freeVars_subst_sub (P4 Q) 0 (.var 795) hm with ha | hb; have := p4_freeBelow1 hQ4 z ha.1; omega; simp [Term.vars] at hb; omega)]
    have hEvEq : ((substFOBody.eval (fun u => .and (hornDerivable substFOBody u) (PAt 795 ((P4 Q).subst 0 (.var 795)) u))).subst hornV (.var 1)) =
        .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (eqnO (.var hv2) (.var hv3)) (eqnO (.var hv4) (.var hv5))))
              (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (ltnO (.var hv2) (.var hv3)) (ltnO (.var hv4) (.var hv5))))
              (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (impO (.var hv2) (.var hv3)) (impO (.var hv4) (.var hv5))))
              (.and (.and (SubstFO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv4))))
                    (.and (SubstFO (.var hv0) (.var hv1) (.var hv3) (.var hv5)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv5))))))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (negO (.var hv2)) (negO (.var hv3))))
              (.and (SubstFO (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv2) (.var hv3)))))))))
        (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (allO (.var hv0) (.var hv2)) (allO (.var hv0) (.var hv2))))
              (.and (IsTermO (.var hv1)) (IsFormO (.var hv2)))))))
             (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (allO (.var hv2) (.var hv3)) (allO (.var hv2) (.var hv4))))
              (.and (.neg (.eq (.var hv2) (.var hv0))) (.and (SubstFO (.var hv0) (.var hv1) (.var hv3) (.var hv4)) (PAt 795 ((P4 Q).subst 0 (.var 795)) (pair4T (.var hv0) (.var hv1) (.var hv3) (.var hv4))))))))))))))) := by
      conv => lhs; arg 1; arg 2; unfold substFOBody
      simp only [HornBody.eval, form_subst_or, form_subst_and,
        form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega), form_subst_ex_ne (show hv2 ≠ hornV by omega),
        form_subst_ex_ne (show hv3 ≠ hornV by omega), form_subst_ex_ne (show hv4 ≠ hornV by omega), form_subst_ex_ne (show hv5 ≠ hornV by omega),
        Form.subst, tagT_subst, Code.pairT_subst,
        substTO_subst (z := hornV) (Or.inl (by omega)), isTermO_subst (x := hornV) (Or.inl (by omega)), isFormO_subst (x := hornV) (Or.inl (by omega)),
        horn_subst substFOBody_valid (x := hornV) (Or.inl (by omega)), SubstFO, hPAtSub (show hornV ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega, show hv2 ≠ hornV by omega,
        show hv3 ≠ hornV by omega, show hv4 ≠ hornV by omega, show hv5 ≠ hornV by omega]
    have hQgoal2 : AllFreeBelow 2 ((P4 Q).subst 0 (.var 1)) := allFreeBelow_subst (fun z hz => Or.inl (by have := p4_freeBelow1 hQ4 z hz; omega)) (termBelow_var (by omega))
    have hAtB : ∀ t, AllBoundIn 700 906 (PAt 795 ((P4 Q).subst 0 (.var 795)) t) := fun t =>
      allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (fun z hz => by rw [boundVars_subst] at hz; exact p4_boundIn hBQ z hz))
    have hAtomStep : ∀ (tagO kPos kNeg : Nat) (isLt : Bool)
        (hkPos : (tagO = 0 ∧ kPos = 2 ∧ isLt = false ∧ false = false) ∨ (tagO = 0 ∧ kPos = 3 ∧ isLt = false ∧ false = true) ∨
                 (tagO = 1 ∧ kPos = 4 ∧ isLt = true ∧ false = false) ∨ (tagO = 1 ∧ kPos = 5 ∧ isLt = true ∧ false = true))
        (hkNeg : (tagO = 0 ∧ kNeg = 2 ∧ isLt = false ∧ true = false) ∨ (tagO = 0 ∧ kNeg = 3 ∧ isLt = false ∧ true = true) ∨
                 (tagO = 1 ∧ kNeg = 4 ∧ isLt = true ∧ true = false) ∨ (tagO = 1 ∧ kNeg = 5 ∧ isLt = true ∧ true = true))
        (hPos : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kPos isLt false a' b' o) → Prov Δ (CloseF .zero e (tagT tagO (pairT a b)) o))
        (hNeg : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
          Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR kNeg isLt true a' b' o) → Prov Δ (CloseF (.succ .zero) e (tagT tagO (pairT a b)) o)),
        AllFreeBelow 2 (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT tagO (pairT (.var hv2) (.var hv3))) (tagT tagO (pairT (.var hv4) (.var hv5)))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))) →
        Prov [.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 (.and (.eq (.var 1) (pair4T (.var hv0) (.var hv1) (tagT tagO (pairT (.var hv2) (.var hv3))) (tagT tagO (pairT (.var hv4) (.var hv5)))))
          (.and (SubstTO (.var hv0) (.var hv1) (.var hv2) (.var hv4)) (SubstTO (.var hv0) (.var hv1) (.var hv3) (.var hv5)))))))))] ((P4 Q).subst 0 (.var 1)) :=
      fun tagO kPos kNeg isLt hkPos hkNeg hPos hNeg hEvk => by
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substTO_boundIn _ _ _ _)) (allBoundIn_mono (by omega) (by omega) (substTO_boundIn _ _ _ _))))
        (ctxFreeBelow_nil 2) hQgoal2 hEvk fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substTO_subst (z := hv0) (Or.inl (by omega)), substTO_subst (z := hv1) (Or.inl (by omega)), substTO_subst (z := hv2) (Or.inl (by omega)),
        substTO_subst (z := hv3) (Or.inl (by omega)), substTO_subst (z := hv4) (Or.inl (by omega)), substTO_subst (z := hv5) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega, show (1 : Nat) ≠ hv5 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega, show hv5 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv5 ≠ hv1 by omega,
        show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv5 ≠ hv2 by omega, show hv4 ≠ hv3 by omega, show hv5 ≠ hv3 by omega, show hv5 ≠ hv4 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega, show (10 : Nat) ≠ hv5 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega, show (11 : Nat) ≠ hv5 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (12 : Nat) ≠ hv5 by omega,
        show (13 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv5 by omega, show (14 : Nat) ≠ hv5 by omega] at hCtx16 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (tbV7 11) (termBelow_tagT tagO (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT tagO (termBelow_pairT (tbV7 14) (tbV7 15))) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_tagT tagO (termBelow_pairT (tbV7 12) (tbV7 13))) (termBelow_tagT tagO (termBelow_pairT (tbV7 14) (tbV7 15)))]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx16 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI (impI (iffI ?_ ?_))))))
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
            (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
            (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))))) (ctxFreeBelow_mono (by omega) hCtx16)))
        have hPol : ∀ (negPol : Bool) (k : Nat)
            (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨ (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
                  (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨ (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true))
            (hMk : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
              Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (CloseF (polTerm negPol) e (tagT tagO (pairT a b)) o)),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (tagT tagO (pairT (.var 12) (.var 13))) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (tagT tagO (pairT (.var 12) (.var 13))) :: _)
              (CloseF (.var 705) (.var 706) (tagT tagO (pairT (.var 14) (.var 15))) (.var 708)) := fun negPol k hk hMk => by
          refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k isLt negPol hk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 708)
              (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_tagT tagO (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 708)
                (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_tagT tagO (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
              (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
              rcases hz.1 with h1 | h2 | h3
              · have h := (pair3T_vars (consL (bindVal (.var 10) (.var 707)) (.var 706)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
                simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
                rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair3T_vars (consL (bindVal (.var 10) (.var 707)) (.var 706)) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
                simp only [consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h
                rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
              · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h <;> simp [Term.vars] at h
                · exact Or.inl h
                · exact absurd h hz.2
                · exact Or.inr (by omega)) ?_
          simp only [form_subst_and, consT_subst, tagT_subst, Code.pairT_subst, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
            foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
            show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (10 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 14) (tbV8 15))) (tbV8 708)
            (tbV8 705) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 14) (tbV8 15))) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMk (tbV8 706) (tbV8 14) (tbV8 15) (tbV8 710) (tbV8 711) (tbV8 708)
              (impE (andEL (closeT_substTO (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 14) (tbV8 706) (tbV8 707) (tbV8 710)
                (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
              (impE (andEL (closeT_substTO (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 15) (tbV8 706) (tbV8 707) (tbV8 711)
                (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER assumeHead)))
              (andER (andER assumeHead)))
        exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_tagT tagO (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 708) assumeHead)
          (hPol false kPos hkPos hPos) (hPol true kNeg hkNeg hNeg)
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))))) (ctxFreeBelow_mono (by omega) hCtx16)))
        have hPol : ∀ (negPol : Bool) (k : Nat)
            (hk : (tagO = 0 ∧ k = 2 ∧ isLt = false ∧ negPol = false) ∨ (tagO = 0 ∧ k = 3 ∧ isLt = false ∧ negPol = true) ∨
                  (tagO = 1 ∧ k = 4 ∧ isLt = true ∧ negPol = false) ∨ (tagO = 1 ∧ k = 5 ∧ isLt = true ∧ negPol = true))
            (hMk : ∀ {Δ} {e a b a' b' o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' → TermBelow 800 o →
              Prov Δ (CloseT e a a') → Prov Δ (CloseT e b b') → Prov Δ (FoldBinR k isLt negPol a' b' o) → Prov Δ (CloseF (polTerm negPol) e (tagT tagO (pairT a b)) o)),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (tagT tagO (pairT (.var 14) (.var 15))) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (tagT tagO (pairT (.var 12) (.var 13))) :: _)
              (CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (tagT tagO (pairT (.var 12) (.var 13))) (.var 708)) := fun negPol k hk hMk => by
          refine exE2_low fb2 fb3 710 711 (closeF_atom_inv tagO k isLt negPol hk (tbV8 706) (tbV8 14) (tbV8 15) (tbV8 708)
              (closeF_congr (tbV8 705) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 14) (tbV8 15))) (tbV8 708)
                (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 14) (tbV8 15))) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_and (closeT_boundIn _ _ _) (allBoundIn_and (closeT_boundIn _ _ _) (foldBinR_boundIn k isLt negPol _ _ _)))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
              (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
              (termBelow_tagT tagO (termBelow_pairT (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
              rcases hz.1 with h1 | h2 | h3
              · have h := (pair3T_vars (.var 706) (.var 14) (.var fb2) z).mp (hornDerivable_freeVars closeTBody_valid _ z h1)
                simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair3T_vars (.var 706) (.var 15) (.var fb3) z).mp (hornDerivable_freeVars closeTBody_valid _ z h2)
                simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
              · rcases foldBinR_freeVars k isLt negPol (.var fb2) (.var fb3) (.var 708) z h3 with h | h | h <;> simp [Term.vars] at h
                · exact Or.inl h
                · exact absurd h hz.2
                · exact Or.inr (by omega)) ?_
          simp only [form_subst_and, closeT_subst (z := fb2) (Or.inl (by omega)), closeT_subst (z := fb3) (Or.inl (by omega)),
            foldBinR_subst (z := fb2) (by omega) (by omega), foldBinR_subst (z := fb3) (by omega) (by omega), Term.subst, ↓reduceIte,
            show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (14 : Nat) ≠ fb2 by omega, show (15 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (706 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega, show (15 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_tagT tagO (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 708)
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_tagT tagO (termBelow_pairT (tbV8 12) (tbV8 13))) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 710) (tbV8 711) (tbV8 708)
              (impE (andER (closeT_substTO (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 14) (tbV8 706) (tbV8 707) (tbV8 710)
                (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
              (impE (andER (closeT_substTO (tbV8 10) (tbV8 11) (tbV8 13) (tbV8 15) (tbV8 706) (tbV8 707) (tbV8 711)
                (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER assumeHead)))
              (andER (andER assumeHead)))
        exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_tagT tagO (termBelow_pairT (tbV8 14) (tbV8 15))) (tbV8 708) assumeHead)
          (hPol false kPos hkPos hPos) (hPol true kNeg hkNeg hNeg)
    rw [hEvEq] at hEv2 ⊢
    refine orE6_head
      (hAtomStep 0 2 3 false (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) closeF_eqn_pos closeF_eqn_neg (allFreeBelow_or_left hEv2))
      (hAtomStep 1 4 5 true (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) closeF_ltn_pos closeF_ltn_neg (allFreeBelow_or_left (allFreeBelow_or_right hEv2)))
      ?_ ?_ ?_ ?_
    · -- impO
      refine exE6_700_head hv0 hv1 hv2 hv3 hv4 hv5 10 11 12 13 14 15 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substFO_boundIn _ _ _ _)) (hAtB _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substFO_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEv2))) fun hCtx16 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substFO_subst (z := hv0) (Or.inl (by omega)), substFO_subst (z := hv1) (Or.inl (by omega)), substFO_subst (z := hv2) (Or.inl (by omega)),
        substFO_subst (z := hv3) (Or.inl (by omega)), substFO_subst (z := hv4) (Or.inl (by omega)), substFO_subst (z := hv5) (Or.inl (by omega)),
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
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx16) (tbV7 10) (tbV7 11) (termBelow_impO (tbV7 12) (tbV7 13)) (termBelow_impO (tbV7 14) (tbV7 15)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_impO (tbV7 12) (tbV7 13)) (termBelow_impO (tbV7 14) (tbV7 15))]
      refine allI 705 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx16 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx16 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx16 (by omega)) (impI (impI (iffI ?_ ?_))))))
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
            (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
            (termBelow_impO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_impO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))))) (ctxFreeBelow_mono (by omega) hCtx16)))
        have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e a b a' b'}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
              Prov Δ (CloseF (polTerm (!negPol)) e a a') → Prov Δ (CloseF (polTerm negPol) e b b') →
              Prov Δ (CloseF (polTerm negPol) e (impO a b) (tagT (if negPol then 6 else 7) (pairT a' b')))),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (impO (.var 12) (.var 13)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (impO (.var 12) (.var 13)) :: _)
              (CloseF (.var 705) (.var 706) (impO (.var 14) (.var 15)) (.var 708)) := fun negPol hMk => by
          let outK : Nat := if negPol then 6 else 7
          refine exE2_low fb2 fb3 710 711 (closeF_imp_inv negPol (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 708)
              (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_impO (tbV8 12) (tbV8 13)) (tbV8 708)
                (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_impO (tbV8 12) (tbV8 13)) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
              (termBelow_impO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz.1 with h1 | h2 | rfl | rfl | rfl
              · have h := (pair4T_vars (polTerm (!negPol)) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
                simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
                rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair4T_vars (polTerm negPol) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (.var 13) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
                simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
                rcases h with ((rfl | rfl) | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
              · exact Or.inr (by omega)
              · exact Or.inl rfl
              · exact absurd rfl hz.2) ?_
          simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst,
            closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show fb3 ≠ fb2 by omega, show (10 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (10 : Nat) ≠ fb3 by omega, show (706 : Nat) ≠ fb3 by omega, show (707 : Nat) ≠ fb3 by omega, show (12 : Nat) ≠ fb3 by omega, show (13 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_impO (tbV8 14) (tbV8 15)) (termBelow_tagT outK (termBelow_pairT (tbV8 710) (tbV8 711)))
            (tbV8 705) (tbV8 706) (termBelow_impO (tbV8 14) (tbV8 15)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER (andER assumeHead)))
            (hMk (tbV8 706) (tbV8 14) (tbV8 15) (tbV8 710) (tbV8 711)
              (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710)
                (weakHead (weakHead (weakHead (weakHead (weakHead hIH1)))))
                (andEL (safeSubstO_imp_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
              (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (termBelow_polTerm 706 negPol) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 711)
                (weakHead (weakHead (weakHead (weakHead (weakHead hIH2)))))
                (andER (safeSubstO_imp_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER assumeHead))))
        exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_impO (tbV8 12) (tbV8 13)) (tbV8 708) assumeHead)
          (hPol false closeF_imp_pos) (hPol true closeF_imp_neg)
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_impO (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_impO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))))) (ctxFreeBelow_mono (by omega) hCtx16)))
        have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e a b a' b'}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 b → TermBelow 800 a' → TermBelow 800 b' →
              Prov Δ (CloseF (polTerm (!negPol)) e a a') → Prov Δ (CloseF (polTerm negPol) e b b') →
              Prov Δ (CloseF (polTerm negPol) e (impO a b) (tagT (if negPol then 6 else 7) (pairT a' b')))),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (impO (.var 14) (.var 15)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (impO (.var 12) (.var 13)) :: _)
              (CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (impO (.var 12) (.var 13)) (.var 708)) := fun negPol hMk => by
          let outK : Nat := if negPol then 6 else 7
          refine exE2_low fb2 fb3 710 711 (closeF_imp_inv negPol (tbV8 706) (tbV8 14) (tbV8 15) (tbV8 708)
              (closeF_congr (tbV8 705) (tbV8 706) (termBelow_impO (tbV8 14) (tbV8 15)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_impO (tbV8 14) (tbV8 15)) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
            (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
              (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
              (termBelow_impO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz.1 with h1 | h2 | rfl | rfl | rfl
              · have h := (pair4T_vars (polTerm (!negPol)) (.var 706) (.var 14) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
                simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · have h := (pair4T_vars (polTerm negPol) (.var 706) (.var 15) (.var fb3) z).mp (hornDerivable_freeVars closeFBody_valid _ z h2)
                simp only [polTerm_vars, Term.vars, List.mem_singleton, false_or] at h; rcases h with rfl | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact absurd rfl hz.2
              · exact Or.inr (by omega)
              · exact Or.inl rfl
              · exact absurd rfl hz.2) ?_
          simp only [form_subst_and, Form.subst, polTerm_subst, tagT_subst, Code.pairT_subst,
            closeF_subst (z := fb2) (Or.inl (by omega)), closeF_subst (z := fb3) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show fb3 ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (14 : Nat) ≠ fb2 by omega, show (15 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega,
            show (706 : Nat) ≠ fb3 by omega, show (14 : Nat) ≠ fb3 by omega, show (15 : Nat) ≠ fb3 by omega, show (708 : Nat) ≠ fb3 by omega, show (710 : Nat) ≠ fb3 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_impO (tbV8 12) (tbV8 13)) (termBelow_tagT outK (termBelow_pairT (tbV8 710) (tbV8 711)))
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_impO (tbV8 12) (tbV8 13)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER (andER assumeHead)))
            (hMk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 710) (tbV8 711)
              (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 14) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 710)
                (weakHead (weakHead (weakHead (weakHead (weakHead hIH1)))))
                (andEL (safeSubstO_imp_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (weakHead (weakHead (weakHead assumeHead))))) (andEL assumeHead))
              (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 15) (termBelow_polTerm 706 negPol) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 711)
                (weakHead (weakHead (weakHead (weakHead (weakHead hIH2)))))
                (andER (safeSubstO_imp_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER assumeHead))))
        exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_impO (tbV8 14) (tbV8 15)) (tbV8 708) assumeHead)
          (hPol false closeF_imp_pos) (hPol true closeF_imp_neg)
    · -- negO
      refine exE4_700_head hv0 hv1 hv2 hv3 10 11 12 13 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substFO_boundIn _ _ _ _)) (hAtB _)))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2)))) fun hCtx14 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substFO_subst (z := hv0) (Or.inl (by omega)), substFO_subst (z := hv1) (Or.inl (by omega)), substFO_subst (z := hv2) (Or.inl (by omega)), substFO_subst (z := hv3) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega), hPAtSub (show hv3 ≠ 795 by omega) (by omega),
        Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv3 ≠ hv2 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv3 by omega] at hCtx14 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (ctxFreeBelow_mono (by omega) hCtx14) (andER (andER assumeHead))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx14) (tbV7 10) (tbV7 11) (termBelow_negO (tbV7 12)) (termBelow_negO (tbV7 13)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_negO (tbV7 12)) (termBelow_negO (tbV7 13))]
      refine allI 705 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx14 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx14 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx14 (by omega)) (impI (impI (iffI ?_ ?_))))))
      · have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e a o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 o → Prov Δ (CloseF (polTerm (!negPol)) e a o) → Prov Δ (CloseF (polTerm negPol) e (negO a) o)),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (negO (.var 12)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (negO (.var 12)) :: _)
              (CloseF (.var 705) (.var 706) (negO (.var 13)) (.var 708)) := fun negPol hMk =>
          closeF_congr (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_negO (tbV8 13)) (tbV8 708) (tbV8 705) (tbV8 706) (termBelow_negO (tbV8 13)) (tbV8 708)
            (eqSymm assumeHead) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMk (tbV8 706) (tbV8 13) (tbV8 708)
              (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 708)
                (weakHead (weakHead (weakHead (weakHead hIH)))) (safeSubstO_neg_inv (tbV8 10) (tbV8 11) (tbV8 12) (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))))
                (closeF_neg_inv negPol (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 708)
                  (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_negO (tbV8 12)) (tbV8 708)
                    (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_negO (tbV8 12)) (tbV8 708)
                    assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))))
        exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_negO (tbV8 12)) (tbV8 708) assumeHead)
          (hPol false closeF_neg_pos) (hPol true closeF_neg_neg)
      · have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e a o}, TermBelow 800 e → TermBelow 800 a → TermBelow 800 o → Prov Δ (CloseF (polTerm (!negPol)) e a o) → Prov Δ (CloseF (polTerm negPol) e (negO a) o)),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (negO (.var 13)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (negO (.var 12)) :: _)
              (CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (negO (.var 12)) (.var 708)) := fun negPol hMk =>
          closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_negO (tbV8 12)) (tbV8 708)
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_negO (tbV8 12)) (tbV8 708) (eqSymm assumeHead) (eqRefl _) (eqRefl _) (eqRefl _)
            (hMk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 708)
              (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 12) (tbV7 13) (termBelow_polTerm 706 (!negPol)) (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 707) (by omega)) (tbV8 708)
                (weakHead (weakHead (weakHead (weakHead hIH)))) (safeSubstO_neg_inv (tbV8 10) (tbV8 11) (tbV8 12) (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))))
                (closeF_neg_inv negPol (tbV8 706) (tbV8 13) (tbV8 708)
                  (closeF_congr (tbV8 705) (tbV8 706) (termBelow_negO (tbV8 13)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_negO (tbV8 13)) (tbV8 708)
                    assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))))
        exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_negO (tbV8 13)) (tbV8 708) assumeHead)
          (hPol false closeF_neg_pos) (hPol true closeF_neg_neg)
    · -- allO eq
      refine exE3_700_head hv0 hv1 hv2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isTermO_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isFormO_boundIn _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx13 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        isTermO_subst (x := hv0) (Or.inl (by omega)), isTermO_subst (x := hv1) (Or.inl (by omega)), isTermO_subst (x := hv2) (Or.inl (by omega)),
        isFormO_subst (x := hv0) (Or.inl (by omega)), isFormO_subst (x := hv1) (Or.inl (by omega)), isFormO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv2 ≠ hv1 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv2 by omega] at hCtx13 ⊢
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx13) (tbV7 10) (tbV7 11) (termBelow_allO (tbV7 10) (tbV7 12)) (termBelow_allO (tbV7 10) (tbV7 12)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_allO (tbV7 10) (tbV7 12)) (termBelow_allO (tbV7 10) (tbV7 12))]
      refine allI 705 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx13 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx13 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx13 (by omega)) (impI (impI (iffI ?_ ?_))))))
      · exact closeF_notFreeFO (tbV8 10) (termBelow_allO (tbV8 10) (tbV8 12)) (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 706) (tbV8 708)
          (notFreeFO_all_eq (tbV8 10) (tbV8 12) (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          (envAgreeExcept_of_bindVal (tbV8 10) (tbV8 707) (tbV8 706)) assumeHead
      · exact closeF_notFreeFO (tbV8 10) (termBelow_allO (tbV8 10) (tbV8 12)) (tbV8 705) (tbV8 706) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 708)
          (notFreeFO_all_eq (tbV8 10) (tbV8 12) (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          (envAgreeExcept_symm (tbV8 10) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 706) (envAgreeExcept_of_bindVal (tbV8 10) (tbV8 707) (tbV8 706))) assumeHead
    · -- allO ne
      refine exE5_700_head hv0 hv1 hv2 hv3 hv4 10 11 12 13 14 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (substFO_boundIn _ _ _ _)) (hAtB _))))
        (ctxFreeBelow_nil 2) hQgoal2 (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEv2))))) fun hCtx15 => ?_
      simp only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        substFO_subst (z := hv0) (Or.inl (by omega)), substFO_subst (z := hv1) (Or.inl (by omega)), substFO_subst (z := hv2) (Or.inl (by omega)),
        substFO_subst (z := hv3) (Or.inl (by omega)), substFO_subst (z := hv4) (Or.inl (by omega)),
        hPAtSub (show hv0 ≠ 795 by omega) (by omega), hPAtSub (show hv1 ≠ 795 by omega) (by omega), hPAtSub (show hv2 ≠ 795 by omega) (by omega),
        hPAtSub (show hv3 ≠ 795 by omega) (by omega), hPAtSub (show hv4 ≠ 795 by omega) (by omega), Term.subst, ↓reduceIte,
        show (1 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv2 by omega, show (1 : Nat) ≠ hv3 by omega, show (1 : Nat) ≠ hv4 by omega,
        show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega, show hv4 ≠ hv0 by omega,
        show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show hv4 ≠ hv1 by omega, show hv3 ≠ hv2 by omega, show hv4 ≠ hv2 by omega, show hv4 ≠ hv3 by omega,
        show (10 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv2 by omega, show (10 : Nat) ≠ hv3 by omega, show (10 : Nat) ≠ hv4 by omega,
        show (11 : Nat) ≠ hv2 by omega, show (11 : Nat) ≠ hv3 by omega, show (11 : Nat) ≠ hv4 by omega,
        show (12 : Nat) ≠ hv3 by omega, show (12 : Nat) ≠ hv4 by omega, show (13 : Nat) ≠ hv4 by omega] at hCtx15 ⊢
      have hIH := pAt4_use hBQ hQ795 hQ4 (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14) (ctxFreeBelow_mono (by omega) hCtx15) (andER (andER (andER assumeHead)))
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14)] at hIH
      refine p4_mk hBQ (ctxFreeBelow_mono (by omega) hCtx15) (tbV7 10) (tbV7 11) (termBelow_allO (tbV7 12) (tbV7 13)) (termBelow_allO (tbV7 12) (tbV7 14)) (andEL assumeHead) ?_
      rw [hQ4AtEq _ _ _ _ (tbV7 10) (tbV7 11) (termBelow_allO (tbV7 12) (tbV7 13)) (termBelow_allO (tbV7 12) (tbV7 14))]
      refine allI 705 (ctxFreeBelow_fresh hCtx15 (by omega)) (allI 706 (ctxFreeBelow_fresh hCtx15 (by omega)) (allI 707 (ctxFreeBelow_fresh hCtx15 (by omega))
        (allI 708 (ctxFreeBelow_fresh hCtx15 (by omega)) (impI (impI (iffI ?_ ?_))))))
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
            (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
            (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))))) (ctxFreeBelow_mono (by omega) hCtx15)))
        have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
              Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') →
              Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT (if negPol then 9 else 8) (pairT v a')))),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (allO (.var 12) (.var 13)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (allO (.var 12) (.var 13)) :: _)
              (CloseF (.var 705) (.var 706) (allO (.var 12) (.var 14)) (.var 708)) := fun negPol hMk => by
          let outK : Nat := if negPol then 9 else 8
          refine exE1_low fb2 710 (closeF_all_inv negPol (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 708)
              (closeF_congr (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_allO (tbV8 12) (tbV8 13)) (tbV8 708)
                (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_allO (tbV8 12) (tbV8 13)) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
              (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 14) (by omega))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz with h1 | rfl | rfl | rfl
              · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 12)) (consL (bindVal (.var 10) (.var 707)) (.var 706))) (.var 13) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
                simp only [polTerm_vars, consL_vars, tagT_vars, pairT_vars, Term.vars, List.mem_singleton, false_or] at h
                rcases h with (rfl | ((rfl | rfl) | rfl)) | rfl | rfl
                exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl rfl) fun _ => ?_
          simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ fb2 by omega, show (12 : Nat) ≠ fb2 by omega, show (13 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (707 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_allO (tbV8 12) (tbV8 14)) (termBelow_tagT outK (termBelow_pairT (tbV8 12) (tbV8 710)))
            (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 12) (tbV8 14)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
            (hMk (tbV8 706) (tbV8 12) (tbV8 14) (tbV8 710)
              (impE (andEL (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14) (termBelow_polTerm 706 negPol)
                (termBelow_consL (termBelow_bindVar (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 706) (by omega)))
                (termBelow_var (x := 707) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead (weakHead (weakHead hIH)))))
                (andER (safeSubstO_all_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13)
                  (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                  (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                (closeT_notFreeTO (tbV8 12) (tbV8 11) (tbV8 706) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)) (termBelow_constF (tbV8 707))
                  (andEL (safeSubstO_all_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13)
                    (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                    (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                  (envAgreeExcept_symm (tbV8 12) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)) (tbV8 706) (envAgreeExcept_of_bindVar (tbV8 12) (tbV8 706)))
                  (weakHead (weakHead (weakHead assumeHead))))))
                (closeF_envEq (termBelow_polTerm 800 negPol)
                  (termBelow_consL (termBelow_bindVar (tbV8 12)) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)))
                  (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706))) (tbV8 13) (tbV8 710)
                  (envEq_swap_var_val (tbV8 12) (tbV8 10) (tbV8 707) (tbV8 706)
                    (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
                  (andEL assumeHead))))
        exact orE (closeF_pol_cases (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_allO (tbV8 12) (tbV8 13)) (tbV8 708) assumeHead)
          (hPol false closeF_all_pos) (hPol true closeF_all_neg)
      · have hCtx709 : CtxFreeBelow 709 _ :=
          ctxFreeBelow_cons (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega)) (termBelow_var (x := 706) (by omega))
            (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 14) (by omega))) (termBelow_var (x := 708) (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (x := 706) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_constF (termBelow_var (x := 707) (by omega)))))
            (ctxFreeBelow_cons (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
              (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))))) (ctxFreeBelow_mono (by omega) hCtx15)))
        have hPol : ∀ (negPol : Bool)
            (hMk : ∀ {Δ} {e v a a'}, TermBelow 800 e → TermBelow 800 v → TermBelow 800 a → TermBelow 800 a' →
              Prov Δ (CloseF (polTerm negPol) (consL (bindVar v) e) a a') →
              Prov Δ (CloseF (polTerm negPol) e (allO v a) (tagT (if negPol then 9 else 8) (pairT v a')))),
            Prov (.eq (.var 705) (polTerm negPol) :: CloseF (.var 705) (.var 706) (allO (.var 12) (.var 14)) (.var 708) ::
              CloseT (.var 706) (.var 11) (constF (.var 707)) :: SafeSubstO (.var 10) (.var 11) (allO (.var 12) (.var 13)) :: _)
              (CloseF (.var 705) (consL (bindVal (.var 10) (.var 707)) (.var 706)) (allO (.var 12) (.var 13)) (.var 708)) := fun negPol hMk => by
          let outK : Nat := if negPol then 9 else 8
          refine exE1_low fb2 710 (closeF_all_inv negPol (tbV8 706) (tbV8 12) (tbV8 14) (tbV8 708)
              (closeF_congr (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 12) (tbV8 14)) (tbV8 708) (termBelow_polTerm 800 negPol) (tbV8 706) (termBelow_allO (tbV8 12) (tbV8 14)) (tbV8 708)
                assumeHead (eqRefl _) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
            (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))
            (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_var (x := 705) (by omega)) (termBelow_polTerm 709 negPol)) hCtx709)
            (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_var (x := 705) (by omega))
              (termBelow_consL (termBelow_bindVal (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 707) (by omega))) (termBelow_var (x := 706) (by omega)))
              (termBelow_allO (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))) (termBelow_var (x := 708) (by omega))))
            (allFreeBelow_ex fun z hz => by
              simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
              rcases hz with h1 | rfl | rfl | rfl
              · have h := (pair4T_vars (polTerm negPol) (consL (bindVar (.var 12)) (.var 706)) (.var 14) (.var fb2) z).mp (hornDerivable_freeVars closeFBody_valid _ z h1)
                simp only [polTerm_vars, consL_vars, tagT_vars, Term.vars, List.mem_singleton, false_or] at h
                rcases h with (rfl | rfl) | rfl | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl
              · exact Or.inr (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl rfl) fun _ => ?_
          simp only [form_subst_and, Form.subst, polTerm_subst, consT_subst, tagT_subst, Code.pairT_subst, closeF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
            show (12 : Nat) ≠ fb2 by omega, show (14 : Nat) ≠ fb2 by omega, show (706 : Nat) ≠ fb2 by omega, show (708 : Nat) ≠ fb2 by omega]
          exact closeF_congr (termBelow_polTerm 800 negPol) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_allO (tbV8 12) (tbV8 13)) (termBelow_tagT outK (termBelow_pairT (tbV8 12) (tbV8 710)))
            (tbV8 705) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (termBelow_allO (tbV8 12) (tbV8 13)) (tbV8 708) (eqSymm (weakHead assumeHead)) (eqRefl _) (eqRefl _) (eqSymm (andER assumeHead))
            (hMk (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)) (tbV8 12) (tbV8 13) (tbV8 710)
              (closeF_envEq (termBelow_polTerm 800 negPol)
                (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)))
                (termBelow_consL (termBelow_bindVar (tbV8 12)) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706))) (tbV8 13) (tbV8 710)
                (envEq_symm (termBelow_consL (termBelow_bindVar (tbV8 12)) (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (tbV8 706)))
                  (termBelow_consL (termBelow_bindVal (tbV8 10) (tbV8 707)) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)))
                  (envEq_swap_var_val (tbV8 12) (tbV8 10) (tbV8 707) (tbV8 706)
                    (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
                (impE (andER (hUse (tbV7 10) (tbV7 11) (tbV7 13) (tbV7 14) (termBelow_polTerm 706 negPol)
                  (termBelow_consL (termBelow_bindVar (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 706) (by omega)))
                  (termBelow_var (x := 707) (by omega)) (tbV8 710) (weakHead (weakHead (weakHead (weakHead (weakHead hIH)))))
                  (andER (safeSubstO_all_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13)
                    (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                    (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                  (closeT_notFreeTO (tbV8 12) (tbV8 11) (tbV8 706) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)) (termBelow_constF (tbV8 707))
                    (andEL (safeSubstO_all_ne_inv (tbV8 10) (tbV8 11) (tbV8 12) (tbV8 13)
                      (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
                      (weakHead (weakHead (weakHead (weakHead assumeHead))))))
                    (envAgreeExcept_symm (tbV8 12) (termBelow_consL (termBelow_bindVar (tbV8 12)) (tbV8 706)) (tbV8 706) (envAgreeExcept_of_bindVar (tbV8 12) (tbV8 706)))
                    (weakHead (weakHead (weakHead assumeHead)))))) (andEL assumeHead))))
        exact orE (closeF_pol_cases (tbV8 705) (tbV8 706) (termBelow_allO (tbV8 12) (tbV8 14)) (tbV8 708) assumeHead)
          (hPol false closeF_all_pos) (hPol true closeF_all_neg)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI (impI ?_))))))))))
  have h0 := allE (Γ := [CloseT (.var 5) (.var 1) (constF (.var 6)), SafeSubstO (.var 0) (.var 1) (.var 2), SubstFO (.var 0) (.var 1) (.var 2) (.var 3)]) 0 (.var 0) _ (safe_self 0 _) (ofDerives hInd)
  rw [form_subst_self] at h0
  have h1 := allE 1 (.var 1) _ (safe_self 1 _) h0; rw [form_subst_self] at h1
  have h2 := allE 2 (.var 2) _ (safe_self 2 _) h1; rw [form_subst_self] at h2
  have h3 := allE 3 (.var 3) _ (safe_self 3 _) h2; rw [form_subst_self] at h3
  exact hUse (tbV7 0) (tbV7 1) (tbV7 2) (tbV7 3) (termBelow_var (x := 4) (by omega)) (termBelow_var (x := 5) (by omega)) (termBelow_var (x := 6) (by omega)) (tbV8 7)
    (impE h3 (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead

theorem closeF_substFO {Γ : List Form} {x w f g pol env n out : Term}
    (hx : TermBelow 800 x) (hw : TermBelow 800 w) (hf : TermBelow 800 f) (hg : TermBelow 800 g)
    (hpol : TermBelow 800 pol) (henv : TermBelow 800 env) (hn : TermBelow 800 n) (ho : TermBelow 800 out)
    (hs : Prov Γ (SubstFO x w f g)) (hsafe : Prov Γ (SafeSubstO x w f)) (hcw : Prov Γ (CloseT env w (constF n))) :
    Prov Γ (.iff (CloseF pol (consL (bindVal x n) env) f out) (CloseF pol env g out)) := by
  have hi := inst01234567 (Γ := Γ) closeF_substFO_closed
    (allBoundIn_imp (substFO_boundIn _ _ _ _) (allBoundIn_imp (safeSubstO_boundIn _ _ _) (allBoundIn_imp (closeT_boundIn _ _ _)
      (allBoundIn_iff (closeF_boundIn _ _ _ _) (closeF_boundIn _ _ _ _))))) hx hw hf hg hpol henv hn ho
  simp only [Form.iff, form_subst_and, Form.subst, consT_subst, tagT_subst, Code.pairT_subst,
    substFO_subst (z := 0) (Or.inl (by omega)), substFO_subst (z := 1) (Or.inl (by omega)), substFO_subst (z := 2) (Or.inl (by omega)), substFO_subst (z := 3) (Or.inl (by omega)),
    substFO_subst (z := 4) (Or.inl (by omega)), substFO_subst (z := 5) (Or.inl (by omega)), substFO_subst (z := 6) (Or.inl (by omega)), substFO_subst (z := 7) (Or.inl (by omega)),
    substFO_subst (z := 906) (Or.inr (by omega)), substFO_subst (z := 907) (Or.inr (by omega)), substFO_subst (z := 908) (Or.inr (by omega)), substFO_subst (z := 909) (Or.inr (by omega)),
    substFO_subst (z := 910) (Or.inr (by omega)), substFO_subst (z := 911) (Or.inr (by omega)), substFO_subst (z := 912) (Or.inr (by omega)), substFO_subst (z := 913) (Or.inr (by omega)),
    safeSubstO_subst (z := 0) (Or.inl (by omega)), safeSubstO_subst (z := 1) (Or.inl (by omega)), safeSubstO_subst (z := 2) (Or.inl (by omega)), safeSubstO_subst (z := 3) (Or.inl (by omega)),
    safeSubstO_subst (z := 4) (Or.inl (by omega)), safeSubstO_subst (z := 5) (Or.inl (by omega)), safeSubstO_subst (z := 6) (Or.inl (by omega)), safeSubstO_subst (z := 7) (Or.inl (by omega)),
    safeSubstO_subst (z := 906) (Or.inr (by omega)), safeSubstO_subst (z := 907) (Or.inr (by omega)), safeSubstO_subst (z := 908) (Or.inr (by omega)), safeSubstO_subst (z := 909) (Or.inr (by omega)),
    safeSubstO_subst (z := 910) (Or.inr (by omega)), safeSubstO_subst (z := 911) (Or.inr (by omega)), safeSubstO_subst (z := 912) (Or.inr (by omega)), safeSubstO_subst (z := 913) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)), closeT_subst (z := 3) (Or.inl (by omega)),
    closeT_subst (z := 4) (Or.inl (by omega)), closeT_subst (z := 5) (Or.inl (by omega)), closeT_subst (z := 6) (Or.inl (by omega)), closeT_subst (z := 7) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)), closeT_subst (z := 909) (Or.inr (by omega)),
    closeT_subst (z := 910) (Or.inr (by omega)), closeT_subst (z := 911) (Or.inr (by omega)), closeT_subst (z := 912) (Or.inr (by omega)), closeT_subst (z := 913) (Or.inr (by omega)),
    closeF_subst (z := 0) (Or.inl (by omega)), closeF_subst (z := 1) (Or.inl (by omega)), closeF_subst (z := 2) (Or.inl (by omega)), closeF_subst (z := 3) (Or.inl (by omega)),
    closeF_subst (z := 4) (Or.inl (by omega)), closeF_subst (z := 5) (Or.inl (by omega)), closeF_subst (z := 6) (Or.inl (by omega)), closeF_subst (z := 7) (Or.inl (by omega)),
    closeF_subst (z := 906) (Or.inr (by omega)), closeF_subst (z := 907) (Or.inr (by omega)), closeF_subst (z := 908) (Or.inr (by omega)), closeF_subst (z := 909) (Or.inr (by omega)),
    closeF_subst (z := 910) (Or.inr (by omega)), closeF_subst (z := 911) (Or.inr (by omega)), closeF_subst (z := 912) (Or.inr (by omega)), closeF_subst (z := 913) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega, show (7 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega, show (7 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, show (7 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (7 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega, show (7 : Nat) ≠ 5 by omega, show (7 : Nat) ≠ 6 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega, show (906 : Nat) ≠ 7 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega, show (907 : Nat) ≠ 7 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega, show (908 : Nat) ≠ 7 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega, show (909 : Nat) ≠ 7 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (910 : Nat) ≠ 7 by omega, show (911 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 7 by omega, show (912 : Nat) ≠ 7 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega, show (913 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega, show (913 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega, show (913 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega, show (913 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (913 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega, show (913 : Nat) ≠ 911 by omega, show (913 : Nat) ≠ 912 by omega,
    term_subst_of_not_free x 907 w (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 908 f (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 909 g (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 pol (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 911 env (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 912 n (termBelow_not_mem hx (by omega)), term_subst_of_not_free x 913 out (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 908 f (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 909 g (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 910 pol (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free w 911 env (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 912 n (termBelow_not_mem hw (by omega)), term_subst_of_not_free w 913 out (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free f 909 g (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 910 pol (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 911 env (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free f 912 n (termBelow_not_mem hf (by omega)), term_subst_of_not_free f 913 out (termBelow_not_mem hf (by omega)),
    term_subst_of_not_free g 910 pol (termBelow_not_mem hg (by omega)), term_subst_of_not_free g 911 env (termBelow_not_mem hg (by omega)), term_subst_of_not_free g 912 n (termBelow_not_mem hg (by omega)), term_subst_of_not_free g 913 out (termBelow_not_mem hg (by omega)),
    term_subst_of_not_free pol 911 env (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 912 n (termBelow_not_mem hpol (by omega)), term_subst_of_not_free pol 913 out (termBelow_not_mem hpol (by omega)),
    term_subst_of_not_free env 912 n (termBelow_not_mem henv (by omega)), term_subst_of_not_free env 913 out (termBelow_not_mem henv (by omega)),
    term_subst_of_not_free n 913 out (termBelow_not_mem hn (by omega))] at hi
  exact impE (impE (impE hi hs) hsafe) hcw

end PAKit.Buchholz

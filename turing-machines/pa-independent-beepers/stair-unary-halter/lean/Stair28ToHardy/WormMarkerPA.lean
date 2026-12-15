import Stair28ToHardy.WormLexPA

/-!
# Stair28 Shifted Worm Norm (`SumSizeJ`), Fundamental-Sequence Norm Bound, `OmegaSqMul`, and `MarkerO` in PA

Proves inside `BeeperPA.Spec.PA`:
1. `SumSizeJ w j out`: shifted worm norm `∑_{a ∈ w} (a + j + 1)` with full API (`nil`, `cons`,
   `elim_nil`, `elim_cons`, `total`, `unique`, `app`, `incr`, `sumSize_to_sumSizeJ0`, `ge_succ_of_ne_nil`).
2. `RawCanonWorm` norm identities, `normJ_predSucc`, `normJ_repeatOmegaO_zero`, `normJ_repeatOmegaO_pos`,
   and `wormNormJ_fund_le` (`FundO a x b → N_j(b) ≤ (x + 1) * N_j(a)`).
3. `Add2O`, `OmegaSqMul`, `TauO` strict monotonicity + `omegaSqMul_tau_ge3`, `RepeatOmegaO`/`AppendO`
   monotonicity, and `MarkerO` (`total`, `unique`, `isCNF`, `isLimit`, `norm_le`, `fast`, `slow`,
   `stage`, `tower`).
-/

namespace Stair28ToHardy.WormMarkerPA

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

/-! ## 0. Small Arithmetic & Quantifier Helpers -/

/-- `a + b = c → b + a = c` and 4-term addition reassociation helpers. -/
theorem addLeAdd {Γ : List Form} {a b c d : Term}
    (h1 : Prov Γ (.le a b)) (h2 : Prov Γ (.le c d)) : Prov Γ (.le (.add a c) (.add b d)) :=
  leTransCtx (addLeAddR c h1) (addLeAddL b h2)

theorem le_mul_succ {Γ : List Form} (x a : Term) : Prov Γ (.le a (.mul (.succ x) a)) :=
  leRwR _ (eqSymm (succMul x a)) (rightLeAdd (.mul x a) a)

theorem mul_succ_le_of_le {Γ : List Form} {x a b c : Term}
    (h : Prov Γ (.le b (.mul (.succ x) c))) :
    Prov Γ (.le (.add a b) (.mul (.succ x) (.add a c))) := by
  have h1 : Prov Γ (.le (.add a b) (.add (.mul (.succ x) a) (.mul (.succ x) c))) :=
    addLeAdd (le_mul_succ x a) h
  exact leRwR _ (eqSymm (mulAddL (.succ x) a c)) h1

theorem add_assoc_swap2 {Γ : List Form} (a b c : Term) :
    Prov Γ (.eq (.add (.add a b) c) (.add (.add a c) b)) :=
  eqTrans (addAssoc a b c) (eqTrans (congrAddR a (addComm b c)) (eqSymm (addAssoc a c b)))

theorem tup3_subst (a b c : Term) (x : Nat) (s : Term) :
    (tup3 a b c).subst x s = tup3 (a.subst x s) (b.subst x s) (c.subst x s) := by
  simp only [tup3, PAKit.Code.pairT_subst]

/-! ## 1. `SumSizeJ(w, j, out)`: Shifted Worm Norm `∑_{a ∈ w} (a + j + 1)` -/

def sumSizeJBody : HornBody :=
  .or
    (.ex 800 (.pure (.eq (.var hornV) (tup3 .zero (.var 800) .zero))))
    (.ex 800 (.ex 801 (.ex 802 (.ex 803
      (.and (.pure (.eq (.var hornV)
              (tup3 (consT (.var 800) (.var 801)) (.var 802)
                    (.add (.succ (.add (.var 800) (.var 802))) (.var 803)))))
            (.req (tup3 (.var 801) (.var 802) (.var 803))))))))

theorem sumSizeJBody_valid : sumSizeJBody.Valid [] := by
  refine ⟨⟨by decide, by decide, by decide, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup3 vars_in_bound_zero (vars_in_bound_var (by decide)) vars_in_bound_zero)
  · exact Stair28ToHardy.PlanCyclePA.valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup3
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
        (vars_in_bound_var (by decide))
        (vars_in_bound_add (vars_in_bound_succ (vars_in_bound_add (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
          (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_tup3 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def SumSizeJ (w j out : Term) : Form := hornDerivable sumSizeJBody (tup3 w j out)

theorem sumSizeJ_boundIn (w j out : Term) : AllBoundIn 800 906 (SumSizeJ w j out) :=
  hornDerivable_boundIn sumSizeJBody_valid (tup3 w j out)

theorem sumSizeJ_freeVars (w j out : Term) (z : Nat) (h : z ∈ (SumSizeJ w j out).freeVars) :
    z ∈ w.vars ∨ z ∈ j.vars ∨ z ∈ out.vars := by
  have hm := hornDerivable_freeVars sumSizeJBody_valid (tup3 w j out) z h
  rcases (pairT_vars w (pairT j out) z).mp hm with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((pairT_vars j out z).mp h2)

theorem sumSizeJ_not_free {w j out : Term} {z : Nat}
    (h1 : z ∉ w.vars) (h2 : z ∉ j.vars) (h3 : z ∉ out.vars) : z ∉ (SumSizeJ w j out).freeVars := fun hm => by
  rcases sumSizeJ_freeVars w j out z hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem sumSizeJ_subst (w j out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (SumSizeJ w j out).subst x s = SumSizeJ (w.subst x s) (j.subst x s) (out.subst x s) := by
  rw [SumSizeJ, hornDerivable_subst sumSizeJBody_valid _ hx s, tup3_subst]; rfl

theorem sumSizeJ_eval_subst (t : Term) :
    (HornBody.eval (hornDerivable sumSizeJBody) sumSizeJBody).subst hornV t =
    .or
      (.ex 800 (.eq t (tup3 .zero (.var 800) .zero)))
      (.ex 800 (.ex 801 (.ex 802 (.ex 803
        (.and (.eq t (tup3 (consT (.var 800) (.var 801)) (.var 802)
                      (.add (.succ (.add (.var 800) (.var 802))) (.var 803))))
              (SumSizeJ (.var 801) (.var 802) (.var 803))))))) := by
  simp only [sumSizeJBody, HornBody.eval, Form.or, Form.ex, Form.and, Form.subst,
    show (800 : Nat) ≠ hornV by decide, show (801 : Nat) ≠ hornV by decide,
    show (802 : Nat) ≠ hornV by decide, show (803 : Nat) ≠ hornV by decide,
    ↓reduceIte, tup3_subst, consT_subst, Term.subst]
  rfl

theorem sumSizeJ_congr {Γ : List Form} {w1 j1 o1 w2 j2 o2 : Term}
    (hw1 : TermOutside 900 906 w1) (hj1 : TermOutside 900 906 j1) (ho1 : TermOutside 900 906 o1)
    (hw2 : TermOutside 900 906 w2) (hj2 : TermOutside 900 906 j2) (ho2 : TermOutside 900 906 o2)
    (ew : Prov Γ (.eq w1 w2)) (ej : Prov Γ (.eq j1 j2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (SumSizeJ w1 j1 o1)) : Prov Γ (SumSizeJ w2 j2 o2) :=
  hornDerivable_congr_any sumSizeJBody_valid
    (termOutside_tup3 hw1 hj1 ho1) (termOutside_tup3 hw2 hj2 ho2)
    (tup3_congr ew ej eo) h

theorem sumSizeJ_nil {Γ : List Form} {j : Term} (hj : TermBelow 800 j) :
    Prov Γ (SumSizeJ .zero j .zero) := by
  refine horn_intro sumSizeJBody_valid (termBelow_tup3 tb0 hj tb0) ?_
  rw [sumSizeJ_eval_subst]
  refine orIL (exI_below 800 j _ (allBoundIn_eq _ _ _ _) hj ?_)
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free j 800 j (termBelow_not_mem hj (by omega))]
  exact eqRefl _

theorem sumSizeJ_cons {Γ : List Form} {a xs j r : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hj : TermBelow 800 j) (hr : TermBelow 800 r)
    (h : Prov Γ (SumSizeJ xs j r)) :
    Prov Γ (SumSizeJ (consT a xs) j (.add (.succ (.add a j)) r)) := by
  refine horn_intro sumSizeJBody_valid
    (termBelow_tup3 (termBelow_consT ha hxs) hj (termBelow_add (termBelow_succ (termBelow_add ha hj)) hr)) ?_
  rw [sumSizeJ_eval_subst]
  refine orIR ?_
  refine exI_below 800 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _))))) ha ?_
  simp only [Form.ex, Form.and, Form.subst, show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide,
    show (803 : Nat) ≠ 800 by decide, ↓reduceIte, tup3_subst, consT_subst, sumSizeJ_subst _ _ _ 800 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 800 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 800 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j 800 _ (termBelow_not_mem hj (by omega)), term_subst_of_not_free r 800 _ (termBelow_not_mem hr (by omega))]
  refine exI_below 801 xs _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)))) hxs ?_
  simp only [Form.subst, show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide,
    ↓reduceIte, tup3_subst, consT_subst, sumSizeJ_subst _ _ _ 801 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 801 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 801 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j 801 _ (termBelow_not_mem hj (by omega)), term_subst_of_not_free r 801 _ (termBelow_not_mem hr (by omega))]
  refine exI_below 802 j _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _))) hj ?_
  simp only [Form.subst, show (803 : Nat) ≠ 802 by decide, ↓reduceIte,
    tup3_subst, consT_subst, sumSizeJ_subst _ _ _ 802 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 802 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 802 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j 802 _ (termBelow_not_mem hj (by omega)), term_subst_of_not_free r 802 _ (termBelow_not_mem hr (by omega))]
  refine exI_below 803 r _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) hr ?_
  simp only [Form.subst, ↓reduceIte, tup3_subst, consT_subst, sumSizeJ_subst _ _ _ 803 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free a 803 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free xs 803 _ (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j 803 _ (termBelow_not_mem hj (by omega)), term_subst_of_not_free r 803 _ (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

theorem sumSizeJ_singleton_zero {Γ : List Form} {j : Term} (hj : TermBelow 800 j) :
    Prov Γ (SumSizeJ (consT .zero .zero) j (.succ j)) :=
  sumSizeJ_congr (to900 (termBelow_consT tb0 tb0)) (to900 hj) (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 hj)) tb0))
    (to900 (termBelow_consT tb0 tb0)) (to900 hj) (to900 (termBelow_succ hj))
    (eqRefl _) (eqRefl _) (eqTrans (addZero _) (congrSucc (zeroAdd j)))
    (sumSizeJ_cons tb0 tb0 hj tb0 (sumSizeJ_nil hj))

theorem sumSizeJ_elim_nil {Γ : List Form} {j out : Term}
    (hj : TermBelow 800 j) (ho : TermBelow 800 out) (h : Prov Γ (SumSizeJ .zero j out)) :
    Prov Γ (.eq out .zero) := by
  have hCl : Prov [] (.all 700 (.all 710 (.imp (SumSizeJ .zero (.var 700) (.var 710)) (.eq (.var 710) .zero)))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI ?_))
    haveP he := horn_elim sumSizeJBody_valid (termBelow_tup3 tb0 (tbv 700) (tbv 710)) assumeHead
    rw [sumSizeJ_eval_subst] at he
    have hFr : ∀ z, 800 ≤ z → z ≤ 803 → FreshInCtx z [SumSizeJ .zero (.var 700) (.var 710)] := fun z _ _ =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hNF : ∀ z, 800 ≤ z → z ≤ 803 → z ∉ (Form.eq (.var 710) .zero).freeVars := fun z _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])
    refine orE he ?_ ?_
    · refine exE 800 (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (hFr 800 (by omega) (by omega))) (hNF 800 (by omega) (by omega)) assumeHead ?_
      exact andER (andER (tup3_inj assumeHead))
    · refine WormOpsPA.exE4 800 801 802 803
        (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (hFr 800 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (hFr 801 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (hFr 802 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))) (hFr 803 (by omega) (by omega)))
        (hNF 800 (by omega) (by omega)) (hNF 801 (by omega) (by omega)) (hNF 802 (by omega) (by omega)) (hNF 803 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (cons_ne_zero (.var 800) (.var 801)) (eqSymm (andEL (tup3_inj (andEL assumeHead)))))
  have hI := inst_closed_fn2 (Γ := Γ) (fun j' o' => .imp (SumSizeJ .zero j' o') (.eq o' .zero))
    (fun _ _ => allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
    (fun _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, sumSizeJ_subst _ _ _ v hv9, Term.subst])
    hj ho hCl
  exact impE hI h

theorem sumSizeJ_elim_cons {Γ : List Form} {a xs j out : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (h : Prov Γ (SumSizeJ (consT a xs) j out)) :
    Prov Γ (.ex 820 (.and (.eq out (.add (.succ (.add a j)) (.var 820))) (SumSizeJ xs j (.var 820)))) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (SumSizeJ (consT (.var 700) (.var 710)) (.var 711) (.var 712))
        (.ex 820 (.and (.eq (.var 712) (.add (.succ (.add (.var 700) (.var 711))) (.var 820)))
                       (SumSizeJ (.var 710) (.var 711) (.var 820))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    haveP he := horn_elim sumSizeJBody_valid (termBelow_tup3 (termBelow_consT (tbv 700) (tbv 710)) (tbv 711) (tbv 712)) assumeHead
    rw [sumSizeJ_eval_subst] at he
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (800 ≤ z ∧ z ≤ 803) → FreshInCtx z [SumSizeJ (consT (.var 700) (.var 710)) (.var 711) (.var 712)] := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (800 ≤ z ∧ z ≤ 803) → z ∉ (Form.ex 820 (.and (.eq (.var 712) (.add (.succ (.add (.var 700) (.var 711))) (.var 820))) (SumSizeJ (.var 710) (.var 711) (.var 820)))).freeVars := fun z hz =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine orE he ?_ ?_
    · refine exE 800 (freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (hFr 800 (Or.inr (by omega)))) (hNF 800 (Or.inr (by omega))) assumeHead ?_
      exact botE (negE (cons_ne_zero (.var 700) (.var 710)) (andEL (tup3_inj assumeHead)))
    · refine exE4_as 800 801 802 803 10 11 12 13 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) ⟨by omega, by omega, by omega, by omega⟩
        ⟨freshInCtx_cons (not_mem_freeVars_ex_self 800 _) (hFr 800 (Or.inr (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 801 _))) (hFr 801 (Or.inr (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 802 _))))) (hFr 802 (Or.inr (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 803 _))))))) (hFr 803 (Or.inr (by omega)))⟩
        ⟨hNF 800 (Or.inr (by omega)), hNF 801 (Or.inr (by omega)), hNF 802 (Or.inr (by omega)), hNF 803 (Or.inr (by omega))⟩
        ⟨freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))))) (hFr 10 (Or.inl (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))))) (hFr 11 (Or.inl (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))))) (hFr 12 (Or.inl (by omega))),
         freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))))) (hFr 13 (Or.inl (by omega)))⟩
        ⟨hNF 10 (Or.inl (by omega)), hNF 11 (Or.inl (by omega)), hNF 12 (Or.inl (by omega)), hNF 13 (Or.inl (by omega))⟩
        ⟨not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])),
         not_mem_freeVars_and (by intro hm; simp [Form.freeVars, tup3, pairT_vars, consT, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))⟩ ?_
      haveP hW : Form.and (.eq (tup3 (consT (.var 700) (.var 710)) (.var 711) (.var 712))
          (tup3 (consT (.var 10) (.var 11)) (.var 12) (.add (.succ (.add (.var 10) (.var 12))) (.var 13))))
          (SumSizeJ (.var 11) (.var 12) (.var 13)) := by
        simpa only [Form.and, Form.subst, tup3_subst, consT_subst, sumSizeJ_subst _ _ _ 800 (Or.inl (by decide)),
          sumSizeJ_subst _ _ _ 801 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 802 (Or.inl (by decide)),
          sumSizeJ_subst _ _ _ 803 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 800 by decide, show (700 : Nat) ≠ 801 by decide, show (700 : Nat) ≠ 802 by decide, show (700 : Nat) ≠ 803 by decide,
          show (710 : Nat) ≠ 800 by decide, show (710 : Nat) ≠ 801 by decide, show (710 : Nat) ≠ 802 by decide, show (710 : Nat) ≠ 803 by decide,
          show (711 : Nat) ≠ 800 by decide, show (711 : Nat) ≠ 801 by decide, show (711 : Nat) ≠ 802 by decide, show (711 : Nat) ≠ 803 by decide,
          show (712 : Nat) ≠ 800 by decide, show (712 : Nat) ≠ 801 by decide, show (712 : Nat) ≠ 802 by decide, show (712 : Nat) ≠ 803 by decide,
          show (801 : Nat) ≠ 800 by decide, show (802 : Nat) ≠ 800 by decide, show (803 : Nat) ≠ 800 by decide,
          show (802 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 801 by decide, show (803 : Nat) ≠ 802 by decide,
          show (10 : Nat) ≠ 801 by decide, show (10 : Nat) ≠ 802 by decide, show (10 : Nat) ≠ 803 by decide,
          show (11 : Nat) ≠ 802 by decide, show (11 : Nat) ≠ 803 by decide, show (12 : Nat) ≠ 803 by decide] using assumeHead
      haveP ht := tup3_inj (andEL hW)
      haveP haEq := cons_injL (andEL ht)
      haveP hxsEq := cons_injR (andEL ht)
      haveP hjEq := andEL (andER ht)
      haveP hoEq := andER (andER ht)
      refine exI_below 820 (.var 13) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (tbv 13) ?_
      simp only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide]
      exact andI
        (eqTrans hoEq (congrAdd (congrSucc (congrAdd (eqSymm haEq) (eqSymm hjEq))) (eqRefl _)))
        (sumSizeJ_congr (to900v 11) (to900v 12) (to900v 13) (to900v 710) (to900v 711) (to900v 13)
          (eqSymm hxsEq) (eqSymm hjEq) (eqRefl _) (andER hW))
  have hI := inst_closed_fn4 (Γ := Γ) (fun a' xs' j' o' =>
      .imp (SumSizeJ (consT a' xs') j' o') (.ex 820 (.and (.eq o' (.add (.succ (.add a' j')) (.var 820))) (SumSizeJ xs' j' (.var 820)))))
    (fun _ _ _ _ => allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _))))
    (fun _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne : (820 : Nat) ≠ v := by omega
      simp only [Form.ex, Form.and, Form.subst, hne, ↓reduceIte, sumSizeJ_subst _ _ _ v hv9, consT_subst, Term.subst])
    ha hxs hj ho hCl
  exact impE hI h

theorem sumSizeJ_total {Γ : List Form} {w j : Term}
    (hw : TermBelow 800 w) (hj : TermBelow 800 j) (hW : Prov Γ (IsWord w)) :
    Prov Γ (.ex 820 (SumSizeJ w j (.var 820))) := by
  let F (w' j' : Term) : Form := .ex 820 (SumSizeJ w' j' (.var 820))
  exact word_ind_fn1 (Γ := Γ) F
    (fun _ _ => allBoundIn_ex (by omega) (by omega) (sumSizeJ_boundIn _ _ _))
    (fun _ _ z hz => by
      simp only [F, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
      rcases sumSizeJ_freeVars _ _ _ z hz.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp [Term.vars] at h; exact absurd h hz.2)
    (fun _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne : (820 : Nat) ≠ v := by omega
      simp only [F, Form.ex, Form.subst, hne, ↓reduceIte, sumSizeJ_subst _ _ _ v hv9, Term.subst])
    (by
      refine exI_below 820 .zero _ (sumSizeJ_boundIn _ _ _) tb0 ?_
      simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (710 : Nat) ≠ 820 by decide]
      exact sumSizeJ_nil (tbv 710))
    (by
      haveP hIH := allE_self 710 _ assumeHead
      refine exE_as 820 10 hIH (sumSizeJ_boundIn _ _ _) (by decide)
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex_self 820 _))) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
        (not_mem_freeVars_ex_self 820 _)
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex (Or.inr (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
        (not_mem_freeVars_ex (Or.inr (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP h10 : SumSizeJ (.var 703) (.var 710) (.var 10) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide] using assumeHead
      refine exI_below 820 (.add (.succ (.add (.var 702) (.var 710))) (.var 10)) _ (sumSizeJ_boundIn _ _ _)
        (termBelow_add (termBelow_succ (termBelow_add (tbv 702) (tbv 710))) (tbv 10)) ?_
      simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), consT_subst, Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide]
      exact sumSizeJ_cons (tbv 702) (tbv 703) (tbv 710) (tbv 10) h10)
    hw hj hW

theorem sumSizeJ_unique {Γ : List Form} {w j o1 o2 : Term}
    (hw : TermBelow 800 w) (hj : TermBelow 800 j) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord w)) (h1 : Prov Γ (SumSizeJ w j o1)) (h2 : Prov Γ (SumSizeJ w j o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (w' j' o1' o2' : Term) : Form := .imp (SumSizeJ w' j' o1') (.imp (SumSizeJ w' j' o2') (.eq o1' o2'))
  have hR := word_ind_fn3 (Γ := Γ) F
    (fun _ _ _ _ => allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rcases sumSizeJ_freeVars _ _ _ z h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases sumSizeJ_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4)))
    (fun _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [F, Form.subst, sumSizeJ_subst _ _ _ v hv9])
    (by
      refine impI (impI ?_)
      exact eqTrans (sumSizeJ_elim_nil (tbv 710) (tbv 711) (weakHead assumeHead))
        (eqSymm (sumSizeJ_elim_nil (tbv 710) (tbv 712) assumeHead)))
    (by
      refine impI (impI ?_)
      let Δ0 := [SumSizeJ (consT (.var 702) (.var 703)) (.var 710) (.var 712),
        SumSizeJ (consT (.var 702) (.var 703)) (.var 710) (.var 711),
        .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → z ∉ (Form.eq (.var 711) (.var 712)).freeVars := fun z hz =>
        not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE_as 820 10 (sumSizeJ_elim_cons (tbv 702) (tbv 703) (tbv 710) (tbv 711) (weakHead assumeHead))
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
        (hFr 820 (Or.inr rfl)) (hGNF 820 (Or.inr rfl)) (hFr 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h10 : Form.and (.eq (.var 711) (.add (.succ (.add (.var 702) (.var 710))) (.var 10))) (SumSizeJ (.var 703) (.var 710) (.var 10)) := by
        simpa only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide] using assumeHead
      refine exE_as 820 11 (sumSizeJ_elim_cons (tbv 702) (tbv 703) (tbv 710) (tbv 712) (weakHead assumeHead))
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
        (freshInCtx_cons (by
          simp only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 820 (Or.inr rfl)))
        (hGNF 820 (Or.inr rfl))
        (freshInCtx_cons (by
          simp only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide]
          exact not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 11 (Or.inl (by omega))))
        (hGNF 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h11 : Form.and (.eq (.var 712) (.add (.succ (.add (.var 702) (.var 710))) (.var 11))) (SumSizeJ (.var 703) (.var 710) (.var 11)) := by
        simpa only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide] using assumeHead
      haveP hIH1 := allE 710 (.var 710) _ (safe_of_not_bound fun y hy hm => by
        simp only [Term.vars, List.mem_singleton] at hm; cases hm
        change 710 ∈ 711 :: 712 :: boundVars (F (.var 703) (.var 710) (.var 711) (.var 712)) at hy
        simp only [List.mem_cons] at hy; rcases hy with h | h | h; omega; omega
        have hB : AllBoundIn 800 906 (F (.var 703) (.var 710) (.var 711) (.var 712)) :=
          allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
        have := hB 710 h; omega) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      rw [form_subst_self] at hIH1
      haveP hIH2 := allE 711 (.var 10) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH1
      simp only [F, Form.subst, show (712 : Nat) ≠ 711 by decide, ↓reduceIte, sumSizeJ_subst _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at hIH2
      haveP hIH3 := allE 712 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _))) (tbv 11)) hIH2
      simp only [Form.subst, sumSizeJ_subst _ _ _ 712 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (703 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide, show (10 : Nat) ≠ 712 by decide] at hIH3
      haveP hEq := impE (impE hIH3 (andER (weakHead h10))) (andER h11)
      exact eqTrans (andEL (weakHead h10)) (eqTrans (congrAddR _ hEq) (eqSymm (andEL h11))))
    hw hj ho1 ho2 hW
  exact impE (impE hR h1) h2

theorem sumSizeJ_app {Γ : List Form} {u v w j nu nv : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hj : TermBelow 800 j) (hnu : TermBelow 800 nu) (hnv : TermBelow 800 nv)
    (hWu : Prov Γ (IsWord u)) (hAp : Prov Γ (App u v w))
    (hSu : Prov Γ (SumSizeJ u j nu)) (hSv : Prov Γ (SumSizeJ v j nv)) :
    Prov Γ (SumSizeJ w j (.add nu nv)) := by
  let F (u' v' w' j' nu' nv' : Term) : Form :=
    .imp (App u' v' w') (.imp (SumSizeJ u' j' nu') (.imp (SumSizeJ v' j' nv') (SumSizeJ w' j' (.add nu' nv'))))
  have hBi : ∀ a b c d e f, AllBoundIn 800 906 (F a b c d e f) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (sumSizeJ_boundIn _ _ _)))
  let P : Form := .all 710 (.all 711 (.all 712 (.all 713 (.all 714
    (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))
  have hPSub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (F s (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))) := fun s => by
    simp only [P, F, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, show (714 : Nat) ≠ 700 by decide, ↓reduceIte,
      app_subst _ _ _ 700 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4, n4⟩, n3⟩, n2⟩, n1⟩, n0⟩
    · rcases app_freeVars _ _ _ z h1 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ z h2 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ z h3 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ z h4 with h | h | h <;> simp [Term.vars] at h <;> omega
  have hCl0 : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind (Γ := []) P (fun _ h => nomatch h)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBi _ _ _ _ _ _)))))))
      hPfree ?_ ?_
    · rw [hPSub .zero]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _)
        (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI ?_)))))))
      haveP hvEq := app_elim_nil (tbv 710) (tbv 711) (weakHead (weakHead assumeHead))
      haveP hnu0 := sumSizeJ_elim_nil (tbv 712) (tbv 713) (weakHead assumeHead)
      exact sumSizeJ_congr (to900v 710) (to900v 712) (to900v 714) (to900v 711) (to900v 712) (to900 (termBelow_add (tbv 713) (tbv 714)))
        (eqSymm hvEq) (eqRefl _) (eqSymm (eqTrans (congrAddL _ hnu0) (zeroAdd (.var 714)))) assumeHead
    · rw [hPSub (.var 703), hPSub (consT (.var 702) (.var 703))]
      have hFrA : ∀ z, 710 ≤ z → z ≤ 714 → FreshInCtx z
          [.all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))), IsWord (.var 703)] :=
        fun z h1 h2 =>
          freshInCtx_cons (by
            by_cases h0 : z = 710; exact not_mem_freeVars_all (Or.inl h0)
            by_cases h1' : z = 711; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl h1')))
            by_cases h2' : z = 712; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl h2')))))
            by_cases h3' : z = 713; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl h3')))))))
            have h4' : z = 714 := by omega
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl h4'))))))))))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrA 710 (by omega) (by omega)) (allI 711 (hFrA 711 (by omega) (by omega))
        (allI 712 (hFrA 712 (by omega) (by omega)) (allI 713 (hFrA 713 (by omega) (by omega))
        (allI 714 (hFrA 714 (by omega) (by omega)) (impI (impI (impI ?_)))))))
      let Δ0 := [SumSizeJ (.var 710) (.var 712) (.var 714), SumSizeJ (consT (.var 702) (.var 703)) (.var 712) (.var 713),
        App (consT (.var 702) (.var 703)) (.var 710) (.var 711),
        .all 710 (.all 711 (.all 712 (.all 713 (.all 714 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))), IsWord (.var 703)]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega)))))))))))))))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → z ∉ (SumSizeJ (.var 711) (.var 712) (.add (.var 713) (.var 714))).freeVars := fun z hz =>
        sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega)
      refine exE 10 (hFr 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
        (app_elim_cons 10 (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (weakHead (weakHead assumeHead))) ?_
      refine exE_as 820 11 (sumSizeJ_elim_cons (tbv 702) (tbv 703) (tbv 712) (tbv 713) (weakHead (weakHead assumeHead)))
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 820 (Or.inr rfl)))
        (hGNF 820 (Or.inr rfl))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 11 (Or.inl (by omega))))
        (hGNF 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h11 : Form.and (.eq (.var 713) (.add (.succ (.add (.var 702) (.var 712))) (.var 11))) (SumSizeJ (.var 703) (.var 712) (.var 11)) := by
        simpa only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide, show (713 : Nat) ≠ 820 by decide] using assumeHead
      haveP hI1 := allE_self 710 _ (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hI2 := allE 711 (.var 10) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBi _ _ _ _ _ _))))) (fun z hz => by simp [Term.vars] at hz; omega)) hI1
      simp only [F, Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide, ↓reduceIte,
        app_subst _ _ _ 711 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide] at hI2
      haveP hI3 := allE_self 712 _ hI2
      haveP hI4 := allE 713 (.var 11) _ (safe_of_boundIn_below (lo := 714) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBi _ _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI3
      simp only [F, Form.subst, show (714 : Nat) ≠ 713 by decide, ↓reduceIte,
        app_subst _ _ _ 713 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 713 (Or.inl (by decide)), Term.subst,
        show (703 : Nat) ≠ 713 by decide, show (710 : Nat) ≠ 713 by decide, show (10 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide] at hI4
      haveP hI5 := allE_self 714 _ hI4
      haveP hSub := impE (impE (impE hI5 (andER (weakHead assumeHead))) (andER h11)) (weakHead (weakHead assumeHead))
      haveP hCons := sumSizeJ_cons (tbv 702) (tbv 10) (tbv 712) (termBelow_add (tbv 11) (tbv 714)) hSub
      exact sumSizeJ_congr (to900 (termBelow_consT (tbv 702) (tbv 10))) (to900v 712)
        (to900 (termBelow_add (termBelow_succ (termBelow_add (tbv 702) (tbv 712))) (termBelow_add (tbv 11) (tbv 714))))
        (to900v 711) (to900v 712) (to900 (termBelow_add (tbv 713) (tbv 714)))
        (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
        (eqTrans (eqSymm (addAssoc _ _ _)) (congrAddL _ (eqSymm (andEL h11)))) hCons
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsWord (.var 700)) (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI ?_))))))
    haveP h0 := impE (allE_self 700 _ (ofDerives hCl0)) assumeHead
    exact allE_self 714 _ (allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0))))
  have hI := inst_closed_fn6 (Γ := Γ) (fun u' v' w' j' nu' nv' => .imp (IsWord u') (F u' v' w' j' nu' nv'))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isWord_boundIn _) (hBi _ _ _ _ _ _))
    (fun _ _ _ _ _ _ x hx _ => by have hx9 : x < 900 ∨ 906 ≤ x := (by omega); simp only [F, Form.subst, isWord_subst _ x hx9, app_subst _ _ _ x hx9, sumSizeJ_subst _ _ _ x hx9, Term.subst])
    hu hv hw hj hnu hnv hCl
  exact impE (impE (impE (impE hI hWu) hAp) hSu) hSv

theorem sumSizeJ_incr {Γ : List Form} {w w' j n : Term}
    (hw : TermBelow 800 w) (hw' : TermBelow 800 w') (hj : TermBelow 800 j) (hn : TermBelow 800 n)
    (hW : Prov Γ (IsWord w)) (hI : Prov Γ (IncrWorm w w')) (hS : Prov Γ (SumSizeJ w (.succ j) n)) :
    Prov Γ (SumSizeJ w' j n) := by
  let F (w_ w'_ j_ n_ : Term) : Form := .imp (IncrWorm w_ w'_) (.imp (SumSizeJ w_ (.succ j_) n_) (SumSizeJ w'_ j_ n_))
  have hR := word_ind_fn3 (Γ := Γ) F
    (fun _ _ _ _ => allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (sumSizeJ_boundIn _ _ _)))
    (fun _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3
      · rcases incrWorm_freeVars _ _ z h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rcases sumSizeJ_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl (by simpa [Term.vars] using h)))
        · exact Or.inr (Or.inr (Or.inr h))
      · rcases sumSizeJ_freeVars _ _ _ z h3 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h)))
    (fun _ _ _ _ x hx _ => by have hx9 : x < 900 ∨ 906 ≤ x := (by omega); simp only [F, Form.subst, incrWorm_subst _ _ x hx9, sumSizeJ_subst _ _ _ x hx9, Term.subst])
    (by
      refine impI (impI ?_)
      haveP hw0 := incrWorm_elim_nil (tbv 710) (weakHead assumeHead)
      haveP hn0 := sumSizeJ_elim_nil (termBelow_succ (tbv 711)) (tbv 712) assumeHead
      exact sumSizeJ_congr (to900 tb0) (to900v 711) (to900 tb0) (to900v 710) (to900v 711) (to900v 712)
        (eqSymm hw0) (eqRefl _) (eqSymm hn0) (sumSizeJ_nil (tbv 711)))
    (by
      refine impI (impI ?_)
      let Δ0 := [SumSizeJ (consT (.var 702) (.var 703)) (.succ (.var 711)) (.var 712),
        IncrWorm (consT (.var 702) (.var 703)) (.var 710),
        .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (incrWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (incrWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 11) ∨ z = 820 → z ∉ (SumSizeJ (.var 710) (.var 711) (.var 712)).freeVars := fun z hz =>
        sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 10 (hFr 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
        (incrWorm_elim_cons 10 (by decide) (tbv 702) (tbv 703) (tbv 710) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)) ?_
      refine exE_as 820 11 (sumSizeJ_elim_cons (tbv 702) (tbv 703) (termBelow_succ (tbv 711)) (tbv 712) (weakHead assumeHead))
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 820 (Or.inr rfl)))
        (hGNF 820 (Or.inr rfl))
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr 11 (Or.inl (by omega))))
        (hGNF 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      haveP h11 : Form.and (.eq (.var 712) (.add (.succ (.add (.var 702) (.succ (.var 711)))) (.var 11))) (SumSizeJ (.var 703) (.succ (.var 711)) (.var 11)) := by
        simpa only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (702 : Nat) ≠ 820 by decide, show (703 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide] using assumeHead
      have hBi : ∀ a b c d, AllBoundIn 800 906 (F a b c d) := fun _ _ _ _ =>
        allBoundIn_imp (incrWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (sumSizeJ_boundIn _ _ _))
      haveP hI1 := allE 710 (.var 10) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBi _ _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      simp only [F, Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, ↓reduceIte,
        incrWorm_subst _ _ 710 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 710 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE_self 711 _ hI1
      haveP hI3 := allE 712 (.var 11) _ (safe_of_boundIn_below (hBi _ _ _ _) (tbv 11)) hI2
      simp only [F, Form.subst, incrWorm_subst _ _ 712 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 712 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (703 : Nat) ≠ 712 by decide, show (10 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide] at hI3
      haveP hSub := impE (impE hI3 (andER (weakHead assumeHead))) (andER h11)
      haveP hCons := sumSizeJ_cons (termBelow_succ (tbv 702)) (tbv 10) (tbv 711) (tbv 11) hSub
      haveP hAddEq : Form.eq (.add (.succ (.var 702)) (.var 711)) (.add (.var 702) (.succ (.var 711))) :=
        eqTrans (succAdd (.var 702) (.var 711)) (eqSymm (addSucc (.var 702) (.var 711)))
      exact sumSizeJ_congr (to900 (termBelow_consT (termBelow_succ (tbv 702)) (tbv 10))) (to900v 711)
        (to900 (termBelow_add (termBelow_succ (termBelow_add (termBelow_succ (tbv 702)) (tbv 711))) (tbv 11)))
        (to900v 710) (to900v 711) (to900v 712)
        (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
        (eqTrans (congrAddL _ (congrSucc hAddEq)) (eqSymm (andEL h11))) hCons)
    hw hw' hj hn hW
  exact impE (impE hR hI) hS

theorem sumSize_to_sumSizeJ0 {Γ : List Form} {w s sz : Term}
    (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (hW : Prov Γ (IsWord w)) (hS : Prov Γ (SumSize w s sz)) :
    Prov Γ (SumSizeJ w .zero sz) := by
  let F (w_ s_ sz_ : Term) : Form := .imp (SumSize w_ s_ sz_) (SumSizeJ w_ .zero sz_)
  have hR := word_ind_fn2 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (sumSize_boundIn _ _ _) (sumSizeJ_boundIn _ _ _))
    (fun _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2
      · rcases sumSize_freeVars _ _ _ z h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases sumSizeJ_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · simp [Term.vars] at h
        · exact Or.inr (Or.inr h))
    (fun _ _ _ x hx _ => by have hx9 : x < 900 ∨ 906 ≤ x := (by omega); simp only [F, Form.subst, sumSize_subst _ _ _ x hx9, sumSizeJ_subst _ _ _ x hx9, Term.subst])
    (by
      refine impI ?_
      haveP h0 := andER (sumSize_elim_nil (tbv 710) (tbv 711) assumeHead)
      exact sumSizeJ_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900 tb0) (to900 tb0) (to900v 711)
        (eqRefl _) (eqRefl _) (eqSymm h0) (sumSizeJ_nil tb0))
    (by
      refine impI ?_
      have hFr : ∀ z, 10 ≤ z → z ≤ 11 → FreshInCtx z [SumSize (consT (.var 702) (.var 703)) (.var 710) (.var 711),
          .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun z _ _ =>
        freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))))))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
      refine exE2 10 11 (hFr 10 (by omega) (by omega)) (hFr 11 (by omega) (by omega))
        (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
        (sumSizeJ_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
        (sumSize_elim_cons 10 11 (by decide) (by decide) (by decide) (tbv 702) (tbv 703) (tbv 710) (tbv 711)
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
      haveP hI1 := allE 710 (.var 10) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSizeJ_boundIn _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) (weakHead (weakHead assumeHead))
      simp only [F, Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
        sumSize_subst _ _ _ 710 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 710 (Or.inl (by decide)), Term.subst, show (703 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE 711 (.var 11) _ (safe_of_boundIn_below (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSizeJ_boundIn _ _ _)) (tbv 11)) hI1
      simp only [Form.subst, sumSize_subst _ _ _ 711 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (703 : Nat) ≠ 711 by decide, show (10 : Nat) ≠ 711 by decide] at hI2
      haveP hSub := impE hI2 (andER assumeHead)
      haveP hCons := sumSizeJ_cons (tbv 702) (tbv 703) tb0 (tbv 11) hSub
      exact sumSizeJ_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0)
        (to900 (termBelow_add (termBelow_succ (termBelow_add (tbv 702) tb0)) (tbv 11)))
        (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900 tb0) (to900v 711)
        (eqRefl _) (eqRefl _) (eqTrans (congrAddL _ (congrSucc (addZero (.var 702)))) (eqSymm (andER (andEL assumeHead)))) hCons)
    hw hs hsz hW
  exact impE hR hS

theorem sumSizeJ_ge_succ_of_ne_nil {Γ : List Form} {w j n : Term}
    (hw : TermBelow 800 w) (hj : TermBelow 800 j) (hn : TermBelow 800 n)
    (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero))) (hS : Prov Γ (SumSizeJ w j n)) :
    Prov Γ (.le (.succ j) n) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711
      (.imp (IsWord (.var 700)) (.imp (.neg (.eq (.var 700) .zero)) (.imp (SumSizeJ (.var 700) (.var 710) (.var 711)) (.le (.succ (.var 710)) (.var 711)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    let Δ0 := [SumSizeJ (.var 700) (.var 710) (.var 711), .neg (.eq (.var 700) .zero), IsWord (.var 700)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ z = 820 → z ∉ (Form.le (.succ (.var 710)) (.var 711)).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars] at hm; omega
    refine isWord_cases 10 11 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (weakHead (weakHead assumeHead)) (botE (negE (weakHead (weakHead assumeHead)) assumeHead)) ?_
    haveP hSc := sumSizeJ_elim_cons (tbv 10) (tbv 11) (tbv 710) (tbv 711)
      (sumSizeJ_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_consT (tbv 10) (tbv 11))) (to900v 710) (to900v 711)
        (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
    refine exE_as 820 12 hSc (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars]))) (hFr 820 (Or.inr rfl)))
      (hGNF 820 (Or.inr rfl))
      (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars]))) (hFr 12 (Or.inl (by omega))))
      (hGNF 12 (Or.inl (by omega)))
      (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    haveP h12 : Form.and (.eq (.var 711) (.add (.succ (.add (.var 10) (.var 710))) (.var 12))) (SumSizeJ (.var 11) (.var 710) (.var 12)) := by
      simpa only [Form.and, Form.subst, sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide, show (710 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide] using assumeHead
    haveP h1 := leTransCtx (succLeSucc (rightLeAdd (.var 10) (.var 710))) (leftLeAdd (.succ (.add (.var 10) (.var 710))) (.var 12))
    exact leRwR _ (eqSymm (andEL h12)) h1
  have hI := inst_closed_fn3 (Γ := Γ) (fun w' j' n' => .imp (IsWord w') (.imp (.neg (.eq w' .zero)) (.imp (SumSizeJ w' j' n') (.le (.succ j') n'))))
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_le _ _ _ _))))
    (fun _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.le, Form.subst, isWord_subst _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst])
    hw hj hn hCl
  exact impE (impE (impE hI hW) hne) hS

/-! ## 2. `RawCanonWorm` Norm Identities, `PredSuccO`, `RepeatOmegaO`, and `wormNormJ_fund_le` -/

theorem normJ_zero {Γ : List Form} {w j n : Term}
    (hw : TermBelow 800 w) (hj : TermBelow 800 j) (hn : TermBelow 800 n)
    (hR : Prov Γ (RawCanonWorm zeroO w)) (hS : Prov Γ (SumSizeJ w j n)) :
    Prov Γ (.eq n .zero) := by
  haveP hw0 := rawCanonWorm_elim_zero hw hR
  exact sumSizeJ_elim_nil hj hn (sumSizeJ_congr (to900 hw) (to900 hj) (to900 hn) (to900 tb0) (to900 hj) (to900 hn) hw0 (eqRefl _) (eqRefl _) hS)

theorem normJ_cons0 {Γ : List Form} {t w wt j n nt : Term}
    (ht : TermBelow 800 t) (hw : TermBelow 800 w) (hwt : TermBelow 800 wt)
    (hj : TermBelow 800 j) (hn : TermBelow 800 n) (hnt : TermBelow 800 nt)
    (hRtRaw : Prov Γ (IsRawE0 t)) (hRc : Prov Γ (RawCanonWorm (consO zeroO t) w))
    (hRt : Prov Γ (RawCanonWorm t wt)) (hSt : Prov Γ (SumSizeJ wt j nt)) (hS : Prov Γ (SumSizeJ w j n)) :
    Prov Γ (.eq n (.add (.succ j) nt)) := by
  haveP hEqW := rawCanonWorm_unique (termBelow_consT tb0 ht) hw (termBelow_consT tb0 hwt)
    (isRawE0_cons tb0 ht isRawE0_zero hRtRaw) hRc (rawCanonWorm_cons0 ht hwt hRt)
  haveP hWwt := rawCanonWorm_isWord ht hwt hRtRaw hRt
  haveP hSc := sumSizeJ_congr (to900 (termBelow_consT tb0 hwt)) (to900 hj) (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 hj)) hnt))
    (to900 hw) (to900 hj) (to900 (termBelow_add (termBelow_succ hj) hnt))
    (eqSymm hEqW) (eqRefl _) (congrAddL _ (congrSucc (zeroAdd j))) (sumSizeJ_cons tb0 hwt hj hnt hSt)
  exact sumSizeJ_unique hw hj hn (termBelow_add (termBelow_succ hj) hnt)
    (isWord_congr (to900 (termBelow_consT tb0 hwt)) (to900 hw) (eqSymm hEqW) (isWord_cons tb0 hwt hWwt)) hS hSc

theorem normJ_omegaPow_pos {Γ : List Form} {e we w j ne n : Term}
    (he : TermBelow 800 e) (hwe : TermBelow 800 we) (hw : TermBelow 800 w)
    (hj : TermBelow 800 j) (hne : TermBelow 800 ne) (hn : TermBelow 800 n)
    (hReRaw : Prov Γ (IsRawE0 e)) (heNz : Prov Γ (.neg (.eq e zeroO)))
    (hRe : Prov Γ (RawCanonWorm e we)) (hRw : Prov Γ (RawCanonWorm (consO e zeroO) w))
    (hSe : Prov Γ (SumSizeJ we (.succ j) ne)) (hSw : Prov Γ (SumSizeJ w j n)) :
    Prov Γ (.eq n ne) := by
  have hCl : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (.imp (IsRawE0 (.var 700)) (.imp (.neg (.eq (.var 700) zeroO))
      (.imp (RawCanonWorm (.var 700) (.var 710)) (.imp (RawCanonWorm (consO (.var 700) zeroO) (.var 711))
      (.imp (SumSizeJ (.var 710) (.succ (.var 712)) (.var 713)) (.imp (SumSizeJ (.var 711) (.var 712) (.var 714))
        (.eq (.var 714) (.var 713)))))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI ?_)))))))))))
    let Δ0 := [SumSizeJ (.var 711) (.var 712) (.var 714), SumSizeJ (.var 710) (.succ (.var 712)) (.var 713),
      RawCanonWorm (consO (.var 700) zeroO) (.var 711), RawCanonWorm (.var 700) (.var 710),
      .neg (.eq (.var 700) zeroO), IsRawE0 (.var 700)]
    have hFr : ∀ z, z = 10 ∨ z = 820 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))
    have hGNF : ∀ z, z = 10 ∨ z = 820 → z ∉ (Form.eq (.var 714) (.var 713)).freeVars := fun z hz =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE_as 820 10 (rawCanonWorm_elim_omegaPow_pos (tbv 700) (tbv 711) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead)))
      (allBoundIn_and (rawCanonWorm_boundIn _ _) (incrWorm_boundIn _ _)) (by decide)
      (hFr 820 (Or.inr rfl)) (hGNF 820 (Or.inr rfl)) (hFr 10 (Or.inl rfl)) (hGNF 10 (Or.inl rfl))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    haveP h10 : Form.and (RawCanonWorm (.var 700) (.var 10)) (IncrWorm (.var 10) (.var 711)) := by
      simpa only [Form.and, Form.subst, rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 820 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 820 by decide, show (711 : Nat) ≠ 820 by decide] using assumeHead
    haveP hEqWe := rawCanonWorm_unique (tbv 700) (tbv 10) (tbv 710)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (andEL h10) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hWwe := rawCanonWorm_isWord (tbv 700) (tbv 710)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    haveP hInc := incrWorm_congr (to900v 10) (to900v 711) (to900v 710) (to900v 711) hEqWe (eqRefl _) (andER h10)
    haveP hSw2 := sumSizeJ_incr (tbv 710) (tbv 711) (tbv 712) (tbv 713) hWwe hInc (weakHead (weakHead assumeHead))
    exact sumSizeJ_unique (tbv 711) (tbv 712) (tbv 714) (tbv 713) (incrWorm_isWord (tbv 710) (tbv 711) hWwe hInc) (weakHead assumeHead) hSw2
  have hI := inst_closed_fn6 (Γ := Γ) (fun e' we' w' j' ne' n' =>
      .imp (IsRawE0 e') (.imp (.neg (.eq e' zeroO)) (.imp (RawCanonWorm e' we') (.imp (RawCanonWorm (consO e' zeroO) w')
      (.imp (SumSizeJ we' (.succ j') ne') (.imp (SumSizeJ w' j' n') (.eq n' ne')))))))
    (fun _ _ _ _ _ _ => allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
      (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))
    (fun _ _ _ _ _ _ v hv _ => by have hv9 : v < 900 ∨ 906 ≤ v := (by omega); simp only [Form.subst, isRawE0_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, consO_subst, Term.subst])
    he hwe hw hj hne hn hCl
  exact impE (impE (impE (impE (impE (impE hI hReRaw) heNz) hRe) hRw) hSe) hSw

theorem normJ_cons_pos_pos {Γ : List Form} {e t we wt w j ne nt n : Term}
    (he : TermBelow 800 e) (ht : TermBelow 800 t) (hwe : TermBelow 800 we) (hwt : TermBelow 800 wt) (hw : TermBelow 800 w)
    (hj : TermBelow 800 j) (hne : TermBelow 800 ne) (hnt : TermBelow 800 nt) (hn : TermBelow 800 n)
    (hReRaw : Prov Γ (IsRawE0 e)) (hRtRaw : Prov Γ (IsRawE0 t))
    (heNz : Prov Γ (.neg (.eq e zeroO))) (htNz : Prov Γ (.neg (.eq t zeroO)))
    (hRe : Prov Γ (RawCanonWorm e we)) (hRt : Prov Γ (RawCanonWorm t wt)) (hRw : Prov Γ (RawCanonWorm (consO e t) w))
    (hSe : Prov Γ (SumSizeJ we (.succ j) ne)) (hSt : Prov Γ (SumSizeJ wt j nt)) (hSw : Prov Γ (SumSizeJ w j n)) :
    Prov Γ (.eq n (.add ne (.add (.succ j) nt))) := by
  let body (e' t' we' wt' w' j' ne' nt' n' : Term) : Form :=
    .imp (IsRawE0 e') (.imp (IsRawE0 t') (.imp (.neg (.eq e' zeroO)) (.imp (.neg (.eq t' zeroO))
    (.imp (RawCanonWorm e' we') (.imp (RawCanonWorm t' wt') (.imp (RawCanonWorm (consO e' t') w')
    (.imp (SumSizeJ we' (.succ j') ne') (.imp (SumSizeJ wt' j' nt') (.imp (SumSizeJ w' j' n')
      (.eq n' (.add ne' (.add (.succ j') nt'))))))))))))
  have hBodyB : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8, AllBoundIn 800 906 (body t0 t1 t2 t3 t4 t5 t6 t7 t8) := fun _ _ _ _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _)
    (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))))))
  have hBodySub : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (body t0 t1 t2 t3 t4 t5 t6 t7 t8).subst v s =
        body (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) (t7.subst v s) (t8.subst v s) :=
    fun _ _ _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [body, Form.subst, isRawE0_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, consO_subst, Term.subst]
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707 (.all 708
      (body (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707) (.var 708))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (allI 707 (freshInCtx_nil _)
      (allI 708 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_))))))))))))))))))
    -- 700=e, 701=t, 702=we, 703=wt, 704=w, 705=j, 706=ne, 707=nt, 708=n
    let Δ0 := [SumSizeJ (.var 704) (.var 705) (.var 708), SumSizeJ (.var 703) (.var 705) (.var 707),
      SumSizeJ (.var 702) (.succ (.var 705)) (.var 706), RawCanonWorm (consO (.var 700) (.var 701)) (.var 704),
      RawCanonWorm (.var 701) (.var 703), RawCanonWorm (.var 700) (.var 702),
      .neg (.eq (.var 701) zeroO), .neg (.eq (.var 700) zeroO), IsRawE0 (.var 701), IsRawE0 (.var 700)]
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → z ∉ (Form.eq (.var 708) (.add (.var 706) (.add (.succ (.var 705)) (.var 707)))).freeVars := fun z hz hm => by
      simp [Form.freeVars, Term.vars] at hm; omega
    haveP hEx := rawCanonWorm_elim_cons_pos_pos (tbv 700) (tbv 701) (tbv 704)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead assumeHead)))
    refine exE3_820 10 11 12 hEx
      (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_and (incrWorm_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (app_boundIn _ _ _))))
      ⟨by omega, by omega, by omega⟩
      (hFr 820 (Or.inr (by omega))) (hFr 821 (Or.inr (by omega))) (hFr 822 (Or.inr (by omega)))
      (hGNF 820 (Or.inr (by omega))) (hGNF 821 (Or.inr (by omega))) (hGNF 822 (Or.inr (by omega)))
      (hFr 10 (Or.inl (by omega))) (hFr 11 (Or.inl (by omega))) (hFr 12 (Or.inl (by omega)))
      (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (incrWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))) ?_
    haveP hW : Form.and (RawCanonWorm (.var 700) (.var 10)) (.and (IncrWorm (.var 10) (.var 11)) (.and (RawCanonWorm (.var 701) (.var 12)) (App (.var 11) (consT .zero (.var 12)) (.var 704)))) := by
      simpa only [Form.and, Form.subst, consT_subst,
        rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), rawCanonWorm_subst _ _ 821 (Or.inl (by decide)), rawCanonWorm_subst _ _ 822 (Or.inl (by decide)),
        incrWorm_subst _ _ 820 (Or.inl (by decide)), incrWorm_subst _ _ 821 (Or.inl (by decide)), incrWorm_subst _ _ 822 (Or.inl (by decide)),
        app_subst _ _ _ 820 (Or.inl (by decide)), app_subst _ _ _ 821 (Or.inl (by decide)), app_subst _ _ _ 822 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 820 by decide, show (700 : Nat) ≠ 821 by decide, show (700 : Nat) ≠ 822 by decide,
        show (701 : Nat) ≠ 820 by decide, show (701 : Nat) ≠ 821 by decide, show (701 : Nat) ≠ 822 by decide,
        show (704 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 821 by decide, show (704 : Nat) ≠ 822 by decide,
        show (10 : Nat) ≠ 821 by decide, show (10 : Nat) ≠ 822 by decide, show (11 : Nat) ≠ 822 by decide,
        show (821 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 820 by decide, show (822 : Nat) ≠ 821 by decide] using assumeHead
    haveP hEqWe := rawCanonWorm_unique (tbv 700) (tbv 10) (tbv 702)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      (andEL hW) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    haveP hEqWt := rawCanonWorm_unique (tbv 701) (tbv 12) (tbv 703)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      (andEL (andER (andER hW))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    haveP hWwe := rawCanonWorm_isWord (tbv 700) (tbv 702)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    haveP hInc := incrWorm_congr (to900v 10) (to900v 11) (to900v 702) (to900v 11) hEqWe (eqRefl _) (andEL (andER hW))
    haveP hW11 := incrWorm_isWord (tbv 702) (tbv 11) hWwe hInc
    haveP hS11 := sumSizeJ_incr (tbv 702) (tbv 11) (tbv 705) (tbv 706) hWwe hInc (weakHead (weakHead (weakHead assumeHead)))
    haveP hS0wt := sumSizeJ_congr (to900 (termBelow_consT tb0 (tbv 703))) (to900v 705)
      (to900 (termBelow_add (termBelow_succ (termBelow_add tb0 (tbv 705))) (tbv 707)))
      (to900 (termBelow_consT tb0 (tbv 12))) (to900v 705) (to900 (termBelow_add (termBelow_succ (tbv 705)) (tbv 707)))
      (cons_congr (eqRefl _) (eqSymm hEqWt)) (eqRefl _) (congrAddL _ (congrSucc (zeroAdd (.var 705))))
      (sumSizeJ_cons tb0 (tbv 703) (tbv 705) (tbv 707) (weakHead (weakHead assumeHead)))
    haveP hSw2 := sumSizeJ_app (tbv 11) (termBelow_consT tb0 (tbv 12)) (tbv 704) (tbv 705) (tbv 706) (termBelow_add (termBelow_succ (tbv 705)) (tbv 707))
      hW11 (andER (andER (andER hW))) hS11 hS0wt
    haveP hWw := rawCanonWorm_isWord (termBelow_consT (tbv 700) (tbv 701)) (tbv 704)
      (isRawE0_cons (tbv 700) (tbv 701)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    exact sumSizeJ_unique (tbv 704) (tbv 705) (tbv 708) (termBelow_add (tbv 706) (termBelow_add (termBelow_succ (tbv 705)) (tbv 707))) hWw (weakHead assumeHead) hSw2
  -- Bounce 700..708 to 910..918 and instantiate!
  have hCl910 : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917 (.all 918
      (body (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917) (.var 918))))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _)
      (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) (allI 917 (freshInCtx_nil _) (allI 918 (freshInCtx_nil _) ?_))))))))
    have hO : ∀ {k v : Nat} {F : Form}, AllBoundIn 700 906 F → 906 ≤ v → Prov [] (.all k F) → Prov [] (F.subst k (.var v)) :=
      fun {_ v _} hB hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hB _ hy; omega) hA
    have hB7 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8, AllBoundIn 700 906 (body t0 t1 t2 t3 t4 t5 t6 t7 t8) :=
      fun _ _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)
    have h0 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _))))))))) (v := 910) (by omega) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, show (707 : Nat) ≠ 700 by decide,
      show (708 : Nat) ≠ 700 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at h0
    have h1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _)))))))) (v := 911) (by omega) h0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, show (707 : Nat) ≠ 701 by decide, show (708 : Nat) ≠ 701 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide] at h1
    have h2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _))))))) (v := 912) (by omega) h1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, show (707 : Nat) ≠ 702 by decide, show (708 : Nat) ≠ 702 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide] at h2
    have h3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _)))))) (v := 913) (by omega) h2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
      show (707 : Nat) ≠ 703 by decide, show (708 : Nat) ≠ 703 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide] at h3
    have h4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _))))) (v := 914) (by omega) h3
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (707 : Nat) ≠ 704 by decide,
      show (708 : Nat) ≠ 704 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide] at h4
    have h5 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _)))) (v := 915) (by omega) h4
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, show (707 : Nat) ≠ 705 by decide, show (708 : Nat) ≠ 705 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide] at h5
    have h6 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _))) (v := 916) (by omega) h5
    simp only [Form.subst, show (707 : Nat) ≠ 706 by decide, show (708 : Nat) ≠ 706 by decide,
      ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide, show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide, show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide] at h6
    have h7 := hO (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _ _)) (v := 917) (by omega) h6
    simp only [Form.subst, show (708 : Nat) ≠ 707 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 707 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 707 by decide, show (911 : Nat) ≠ 707 by decide, show (912 : Nat) ≠ 707 by decide, show (913 : Nat) ≠ 707 by decide, show (914 : Nat) ≠ 707 by decide, show (915 : Nat) ≠ 707 by decide, show (916 : Nat) ≠ 707 by decide] at h7
    have h8 := hO (hB7 _ _ _ _ _ _ _ _ _) (v := 918) (by omega) h7
    simpa only [hBodySub _ _ _ _ _ _ _ _ _ 708 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (910 : Nat) ≠ 708 by decide, show (911 : Nat) ≠ 708 by decide, show (912 : Nat) ≠ 708 by decide, show (913 : Nat) ≠ 708 by decide,
      show (914 : Nat) ≠ 708 by decide, show (915 : Nat) ≠ 708 by decide, show (916 : Nat) ≠ 708 by decide, show (917 : Nat) ≠ 708 by decide] using h8
  have hB9 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8, AllBoundIn 800 919 (body t0 t1 t2 t3 t4 t5 t6 t7 t8) :=
    fun _ _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)
  have e0 := allE_below (lo := 800) (hi := 919) 910 e _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))))))) he (ofDerives (Γ := Γ) hCl910)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide,
    show (918 : Nat) ≠ 910 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have e1 := allE_below (lo := 800) (hi := 919) 911 t _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))))))) ht e0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, show (918 : Nat) ≠ 911 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free e 911 _ (termBelow_not_mem he (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 919) 912 we _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))))) hwe e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, show (918 : Nat) ≠ 912 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 912 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 912 _ (termBelow_not_mem ht (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 919) 913 wt _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))))) hwt e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide,
    show (917 : Nat) ≠ 913 by decide, show (918 : Nat) ≠ 913 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 913 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 913 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 913 _ (termBelow_not_mem hwe (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 919) 914 w _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))))) hw e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide,
    show (918 : Nat) ≠ 914 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 914 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 914 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 914 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free wt 914 _ (termBelow_not_mem hwt (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 919) 915 j _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)))) hj e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, show (918 : Nat) ≠ 915 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 915 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 915 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 915 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free wt 915 _ (termBelow_not_mem hwt (by omega)),
    term_subst_of_not_free w 915 _ (termBelow_not_mem hw (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 919) 916 ne _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _))) hne e5
  simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, show (918 : Nat) ≠ 916 by decide,
    ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 916 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 916 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 916 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free wt 916 _ (termBelow_not_mem hwt (by omega)),
    term_subst_of_not_free w 916 _ (termBelow_not_mem hw (by omega)), term_subst_of_not_free j 916 _ (termBelow_not_mem hj (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 919) 917 nt _
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _ _)) hnt e6
  simp only [Form.subst, show (918 : Nat) ≠ 917 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free e 917 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 917 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 917 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free wt 917 _ (termBelow_not_mem hwt (by omega)),
    term_subst_of_not_free w 917 _ (termBelow_not_mem hw (by omega)), term_subst_of_not_free j 917 _ (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free ne 917 _ (termBelow_not_mem hne (by omega))] at e7
  have e8 := allE_below (lo := 800) (hi := 919) 918 n _ (hB9 _ _ _ _ _ _ _ _ _) hn e7
  simp only [hBodySub _ _ _ _ _ _ _ _ _ 918 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free e 918 _ (termBelow_not_mem he (by omega)), term_subst_of_not_free t 918 _ (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free we 918 _ (termBelow_not_mem hwe (by omega)), term_subst_of_not_free wt 918 _ (termBelow_not_mem hwt (by omega)),
    term_subst_of_not_free w 918 _ (termBelow_not_mem hw (by omega)), term_subst_of_not_free j 918 _ (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free ne 918 _ (termBelow_not_mem hne (by omega)), term_subst_of_not_free nt 918 _ (termBelow_not_mem hnt (by omega))] at e8
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE (impE e8 hReRaw) hRtRaw) heNz) htNz) hRe) hRt) hRw) hSe) hSt) hSw

/-! ## 2b. `inst_closed_fn7`, `inst_closed_fn8`, `normJ_predSucc`, `normJ_repeatOmegaO`, and `wormNormJ_fund_le` -/

theorem inst_closed_fn7 {Γ : List Form} (F : Term → Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e f g, AllBoundIn 800 906 (F a b c d e f g))
    (hSub : ∀ a b c d e f g v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F a b c d e f g).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (f.subst v s) (g.subst v s))
    {t0 t1 t2 t3 t4 t5 t6 : Term}
    (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2) (h3 : TermBelow 800 t3)
    (h4 : TermBelow 800 t4) (h5 : TermBelow 800 t5) (h6 : TermBelow 800 t6)
    (hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))))))) :
    Prov Γ (F t0 t1 t2 t3 t4 t5 t6) := by
  have hB7 : ∀ a b c d e f g, AllBoundIn 700 906 (F a b c d e f g) := fun _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)
  have hCl9 : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916
      (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _)
      (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) ?_))))))
    have hO : ∀ {k v : Nat} {G : Form}, AllBoundIn 700 906 G → 906 ≤ v → Prov [] (.all k G) → Prov [] (G.subst k (.var v)) :=
      fun {_ v _} hBG hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hBG _ hy; omega) hA
    have p0 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _))))))) (v := 910) (by omega) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at p0
    have p1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _)))))) (v := 911) (by omega) p0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide] at p1
    have p2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _))))) (v := 912) (by omega) p1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide] at p2
    have p3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _)))) (v := 913) (by omega) p2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide] at p3
    have p4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _))) (v := 914) (by omega) p3
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide] at p4
    have p5 := hO (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _)) (v := 915) (by omega) p4
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide] at p5
    have p6 := hO (hB7 _ _ _ _ _ _ _) (v := 916) (by omega) p5
    simpa only [hSub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide,
      show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide, show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide] using p6
  have hB9 : ∀ a b c d e f g, AllBoundIn 800 917 (F a b c d e f g) := fun _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)
  have e0 := allE_below (lo := 800) (hi := 917) 910 t0 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _))))))) h0 (ofDerives (Γ := Γ) hCl9)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have e1 := allE_below (lo := 800) (hi := 917) 911 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _)))))) h1 e0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 911 _ (termBelow_not_mem h0 (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 917) 912 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _))))) h2 e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 912 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 912 _ (termBelow_not_mem h1 (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 917) 913 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _)))) h3 e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 913 _ (termBelow_not_mem h0 (by omega)),
    term_subst_of_not_free t1 913 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 913 _ (termBelow_not_mem h2 (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 917) 914 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _))) h4 e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 914 _ (termBelow_not_mem h0 (by omega)),
    term_subst_of_not_free t1 914 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 914 _ (termBelow_not_mem h2 (by omega)),
    term_subst_of_not_free t3 914 _ (termBelow_not_mem h3 (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 917) 915 t5 _ (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _)) h5 e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 915 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 915 _ (termBelow_not_mem h1 (by omega)),
    term_subst_of_not_free t2 915 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 915 _ (termBelow_not_mem h3 (by omega)),
    term_subst_of_not_free t4 915 _ (termBelow_not_mem h4 (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 917) 916 t6 _ (hB9 _ _ _ _ _ _ _) h6 e5
  simpa only [hSub _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t0 916 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 916 _ (termBelow_not_mem h1 (by omega)),
    term_subst_of_not_free t2 916 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 916 _ (termBelow_not_mem h3 (by omega)),
    term_subst_of_not_free t4 916 _ (termBelow_not_mem h4 (by omega)), term_subst_of_not_free t5 916 _ (termBelow_not_mem h5 (by omega))] using e6

theorem inst_closed_fn8 {Γ : List Form} (F : Term → Term → Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e f g h, AllBoundIn 800 906 (F a b c d e f g h))
    (hSub : ∀ a b c d e f g h v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F a b c d e f g h).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (f.subst v s) (g.subst v s) (h.subst v s))
    {t0 t1 t2 t3 t4 t5 t6 t7 : Term}
    (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2) (h3 : TermBelow 800 t3)
    (h4 : TermBelow 800 t4) (h5 : TermBelow 800 t5) (h6 : TermBelow 800 t6) (h7 : TermBelow 800 t7)
    (hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))))) :
    Prov Γ (F t0 t1 t2 t3 t4 t5 t6 t7) := by
  have hB7 : ∀ a b c d e f g h, AllBoundIn 700 906 (F a b c d e f g h) := fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _ _)
  have hCl9 : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
      (F (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917)))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _)
      (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) (allI 917 (freshInCtx_nil _) ?_)))))))
    have hO : ∀ {k v : Nat} {G : Form}, AllBoundIn 700 906 G → 906 ≤ v → Prov [] (.all k G) → Prov [] (G.subst k (.var v)) :=
      fun {_ v _} hBG hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hBG _ hy; omega) hA
    have p0 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)))))))) (v := 910) (by omega) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, show (707 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at p0
    have p1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))))))) (v := 911) (by omega) p0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
      show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, show (707 : Nat) ≠ 701 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide] at p1
    have p2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)))))) (v := 912) (by omega) p1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
      show (706 : Nat) ≠ 702 by decide, show (707 : Nat) ≠ 702 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide] at p2
    have p3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))))) (v := 913) (by omega) p2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, show (707 : Nat) ≠ 703 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide] at p3
    have p4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)))) (v := 914) (by omega) p3
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (707 : Nat) ≠ 704 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide] at p4
    have p5 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))) (v := 915) (by omega) p4
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, show (707 : Nat) ≠ 705 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide] at p5
    have p6 := hO (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)) (v := 916) (by omega) p5
    simp only [Form.subst, show (707 : Nat) ≠ 706 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide, show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide,
      show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide] at p6
    have p7 := hO (hB7 _ _ _ _ _ _ _ _) (v := 917) (by omega) p6
    simpa only [hSub _ _ _ _ _ _ _ _ 707 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (910 : Nat) ≠ 707 by decide, show (911 : Nat) ≠ 707 by decide,
      show (912 : Nat) ≠ 707 by decide, show (913 : Nat) ≠ 707 by decide, show (914 : Nat) ≠ 707 by decide, show (915 : Nat) ≠ 707 by decide, show (916 : Nat) ≠ 707 by decide] using p7
  have hB9 : ∀ a b c d e f g h, AllBoundIn 800 918 (F a b c d e f g h) := fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _ _)
  have e0 := allE_below (lo := 800) (hi := 918) 910 t0 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))))))) h0 (ofDerives (Γ := Γ) hCl9)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
  have e1 := allE_below (lo := 800) (hi := 918) 911 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))))))) h1 e0
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 911 _ (termBelow_not_mem h0 (by omega))] at e1
  have e2 := allE_below (lo := 800) (hi := 918) 912 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))))) h2 e1
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 912 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 912 _ (termBelow_not_mem h1 (by omega))] at e2
  have e3 := allE_below (lo := 800) (hi := 918) 913 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))))) h3 e2
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide, show (917 : Nat) ≠ 913 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 913 _ (termBelow_not_mem h0 (by omega)),
    term_subst_of_not_free t1 913 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 913 _ (termBelow_not_mem h2 (by omega))] at e3
  have e4 := allE_below (lo := 800) (hi := 918) 914 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))) h4 e3
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide, ↓reduceIte,
    hSub _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 914 _ (termBelow_not_mem h0 (by omega)),
    term_subst_of_not_free t1 914 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 914 _ (termBelow_not_mem h2 (by omega)),
    term_subst_of_not_free t3 914 _ (termBelow_not_mem h3 (by omega))] at e4
  have e5 := allE_below (lo := 800) (hi := 918) 915 t5 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))) h5 e4
  simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 915 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 915 _ (termBelow_not_mem h1 (by omega)),
    term_subst_of_not_free t2 915 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 915 _ (termBelow_not_mem h3 (by omega)),
    term_subst_of_not_free t4 915 _ (termBelow_not_mem h4 (by omega))] at e5
  have e6 := allE_below (lo := 800) (hi := 918) 916 t6 _ (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)) h6 e5
  simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t0 916 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 916 _ (termBelow_not_mem h1 (by omega)),
    term_subst_of_not_free t2 916 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 916 _ (termBelow_not_mem h3 (by omega)),
    term_subst_of_not_free t4 916 _ (termBelow_not_mem h4 (by omega)), term_subst_of_not_free t5 916 _ (termBelow_not_mem h5 (by omega))] at e6
  have e7 := allE_below (lo := 800) (hi := 918) 917 t7 _ (hB9 _ _ _ _ _ _ _ _) h7 e6
  simpa only [hSub _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t0 917 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 917 _ (termBelow_not_mem h1 (by omega)),
    term_subst_of_not_free t2 917 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 917 _ (termBelow_not_mem h3 (by omega)),
    term_subst_of_not_free t4 917 _ (termBelow_not_mem h4 (by omega)), term_subst_of_not_free t5 917 _ (termBelow_not_mem h5 (by omega)),
    term_subst_of_not_free t6 917 _ (termBelow_not_mem h6 (by omega))] using e7

/-- `PredSuccO a p` drops the `j`-shifted norm by at least `j + 1`: `np + succ j ≤ na`. -/
theorem normJ_predSucc {Γ : List Form} {a p wa wp j na np : Term}
    (ha : TermBelow 800 a) (hp : TermBelow 800 p) (hwa : TermBelow 800 wa) (hwp : TermBelow 800 wp)
    (hj : TermBelow 800 j) (hna : TermBelow 800 na) (hnp : TermBelow 800 np)
    (hCa : Prov Γ (IsCNF a)) (hPS : Prov Γ (PredSuccO a p))
    (hRa : Prov Γ (RawCanonWorm a wa)) (hRp : Prov Γ (RawCanonWorm p wp))
    (hSa : Prov Γ (SumSizeJ wa j na)) (hSp : Prov Γ (SumSizeJ wp j np)) :
    Prov Γ (.le (.add np (.succ j)) na) := by
  let inner (a' p' wa' wp' j' na' np' : Term) : Form :=
    .imp (IsCNF a') (.imp (PredSuccO a' p') (.imp (RawCanonWorm a' wa') (.imp (RawCanonWorm p' wp')
    (.imp (SumSizeJ wa' j' na') (.imp (SumSizeJ wp' j' np') (.le (.add np' (.succ j')) na'))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6) := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (predSuccO_boundIn _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _)
      (allBoundIn_le _ _ _ _))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6).subst v s =
        inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) :=
    fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.le, Form.subst, isCNF_subst (x := v) hv9, predSuccO_subst (x := v) hv9,
        rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  let F : Form := .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
    (inner (.var 0) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (hIB _ _ _ _ _ _ _)))))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, inner, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | (h7 | h8), n6⟩, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases (pairT_vars _ _ u).mp (hornDerivable_freeVars predSuccBody_valid _ u h2) with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases rawCanonWorm_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases rawCanonWorm_freeVars _ _ u h4 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ u h5 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ u h6 with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at h7; omega
    · simp [Term.vars] at h8; omega
  have hFSub : ∀ s, F.subst 0 s = .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner s (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))) := fun s => by
    simp only [F, Form.subst, show (701 : Nat) ≠ 0 by decide, show (702 : Nat) ≠ 0 by decide, show (703 : Nat) ≠ 0 by decide,
      show (704 : Nat) ≠ 0 by decide, show (705 : Nat) ≠ 0 by decide, show (706 : Nat) ≠ 0 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst]
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB ?_
    refine allI 701 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 705 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 706 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI (impI ?_)))))))))))
    -- 0=a, 701=p, 702=wa, 703=wp, 704=j, 705=na, 706=np
    -- Δ0: 0=Sp, 1=Sa, 2=Rp, 3=Ra, 4=PS, 5=Ca, 6=IH
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [SumSizeJ (.var 703) (.var 704) (.var 706), SumSizeJ (.var 702) (.var 704) (.var 705),
      RawCanonWorm (.var 701) (.var 703), RawCanonWorm (.var 0) (.var 702),
      PredSuccO (.var 0) (.var 701), IsCNF (.var 0), ih]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (Form.le (.add (.var 706) (.succ (.var 704))) (.var 705)).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars] at hm; omega
    refine predSuccO_cases 10 11 12 13 (tbv 0) (tbv 701) ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by simp [Form.le, Form.freeVars, Term.vars] at hz; omega)
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega)), hFr0 13 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
    · -- Case 1: 0 = oneO ∧ 701 = zeroO
      haveP hNa := normJ_cons0 tb0 (tbv 702) tb0 (tbv 704) (tbv 705) tb0 isRawE0_zero
        (rawCanonWorm_congr (to900v 0) (to900v 702) (to900 (termBelow_consT tb0 tb0)) (to900v 702) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        rawCanonWorm_zero (sumSizeJ_nil (tbv 704)) (weakHead (weakHead assumeHead))
      haveP hNp := normJ_zero (tbv 703) (tbv 704) (tbv 706)
        (rawCanonWorm_congr (to900v 701) (to900v 703) (to900 tb0) (to900v 703) (andER assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
        (weakHead assumeHead)
      exact leRwR _ (eqSymm (eqTrans hNa (addZero _))) (leRwL _ (eqSymm (eqTrans (congrAddL _ hNp) (zeroAdd _))) (leRefl (.succ (.var 704))))
    · -- Case 2: 0 = consO 10 (consO 11 12) ∧ 701 = consO 10 13 ∧ PredSuccO (consO 11 12) 13
      let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
        (.and (.eq (.var 701) (consO (.var 10) (.var 13))) (PredSuccO (consO (.var 11) (.var 12)) (.var 13))) :: Δ0
      have hFr1 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hC0 := isCNF_cons_inv (tbv 10) (termBelow_consT (tbv 11) (tbv 12))
        (isCNF_congr (tbv 0) (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12))) (andEL assumeHead)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hC13 := andEL (predSuccO_props (termBelow_consT (tbv 11) (tbv 12)) (tbv 13) (andER hC0) (andER (andER assumeHead)))
      -- 14 = wt, 15 = nt, 16 = w13, 17 = n13
      refine exE_as 820 14 (rawCanonWorm_total (termBelow_consT (tbv 11) (tbv 12)) (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER hC0)))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr1 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
      haveP hR14 : RawCanonWorm (consO (.var 11) (.var 12)) (.var 14) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 820 by decide] using assumeHead
      let Δ2 := (RawCanonWorm (consO (.var 11) (.var 12)) (.var 820)).subst 820 (.var 14) :: Δ1
      have hFr2 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hW14 := rawCanonWorm_isWord (termBelow_consT (tbv 11) (tbv 12)) (tbv 14) (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead hC0))) hR14
      refine exE_as 820 15 (sumSizeJ_total (tbv 14) (tbv 704) hW14) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS15 : SumSizeJ (.var 14) (.var 704) (.var 15) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ3 := (SumSizeJ (.var 14) (.var 704) (.var 820)).subst 820 (.var 15) :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 16 (rawCanonWorm_total (tbv 13) (isCNF_to_raw (tbv 13) (weakHead (weakHead hC13))))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr3 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr3 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR16 : RawCanonWorm (.var 13) (.var 16) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide] using assumeHead
      let Δ4 := (RawCanonWorm (.var 13) (.var 820)).subst 820 (.var 16) :: Δ3
      have hFr4 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hW16 := rawCanonWorm_isWord (tbv 13) (tbv 16) (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead hC13)))) hR16
      refine exE_as 820 17 (sumSizeJ_total (tbv 16) (tbv 704) hW16) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr4 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS17 : SumSizeJ (.var 16) (.var 704) (.var 17) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ5 := (SumSizeJ (.var 16) (.var 704) (.var 820)).subst 820 (.var 17) :: Δ4
      have hFr5 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      -- IH on `consO 11 12 < 0` gives `17 + succ 704 ≤ 15`!
      haveP hIH0 := useIH1 hFB (allFreeBelow_of_only0 hF0)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
        (a := consO (.var 11) (.var 12)) (termBelow_consO (tbv7 11) (tbv7 12))
        (ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12))))
      rw [hFSub (consO (.var 11) (.var 12))] at hIH0
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hIH0
      simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
        show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 701 (Or.inl (by decide)),
        consO_subst, Term.subst, show (11 : Nat) ≠ 701 by decide, show (12 : Nat) ≠ 701 by decide] at hI1
      haveP hI2 := allE 702 (.var 14) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI1
      simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
        show (706 : Nat) ≠ 702 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 702 (Or.inl (by decide)), consO_subst, Term.subst,
        show (11 : Nat) ≠ 702 by decide, show (12 : Nat) ≠ 702 by decide, show (13 : Nat) ≠ 702 by decide] at hI2
      haveP hI3 := allE 703 (.var 16) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _))))) (fun z hz => by simp [Term.vars] at hz; omega)) hI2
      simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
        ↓reduceIte, hISub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), consO_subst, Term.subst,
        show (11 : Nat) ≠ 703 by decide, show (12 : Nat) ≠ 703 by decide, show (13 : Nat) ≠ 703 by decide, show (14 : Nat) ≠ 703 by decide] at hI3
      haveP hI4 := allE_self 704 _ hI3
      haveP hI5 := allE 705 (.var 15) _ (safe_of_boundIn_below (lo := 706) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _)))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI4
      simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ 705 (Or.inl (by decide)), consO_subst, Term.subst,
        show (11 : Nat) ≠ 705 by decide, show (12 : Nat) ≠ 705 by decide, show (13 : Nat) ≠ 705 by decide, show (14 : Nat) ≠ 705 by decide,
        show (16 : Nat) ≠ 705 by decide, show (704 : Nat) ≠ 705 by decide] at hI5
      haveP hI6 := allE 706 (.var 17) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _) (tbv 17)) hI5
      simp only [hISub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 706 by decide, show (12 : Nat) ≠ 706 by decide, show (13 : Nat) ≠ 706 by decide, show (14 : Nat) ≠ 706 by decide,
        show (15 : Nat) ≠ 706 by decide, show (16 : Nat) ≠ 706 by decide, show (704 : Nat) ≠ 706 by decide] at hI6
      haveP hTailLe : Form.le (.add (.var 17) (.succ (.var 704))) (.var 15) :=
        impE (impE (impE (impE (impE (impE hI6
          (andER (weakHead (weakHead (weakHead (weakHead hC0))))))
          (andER (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead hR14))))
          (weakHead hR16)) (weakHead (weakHead hS15))) hS17
      -- Split on `10 = zeroO` vs `10 ≠ zeroO`:
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · haveP hNa := normJ_cons0 (termBelow_consT (tbv 11) (tbv 12)) (tbv 702) (tbv 14) (tbv 704) (tbv 705) (tbv 15)
          (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))
          (rawCanonWorm_congr (to900v 0) (to900v 702) (to900 (termBelow_consT tb0 (termBelow_consT (tbv 11) (tbv 12)))) (to900v 702)
            (eqTrans (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead hR14)))) (weakHead (weakHead (weakHead hS15)))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        haveP hNp := normJ_cons0 (tbv 13) (tbv 703) (tbv 16) (tbv 704) (tbv 706) (tbv 17)
          (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead (weakHead (weakHead hC13))))))
          (rawCanonWorm_congr (to900v 701) (to900v 703) (to900 (termBelow_consT tb0 (tbv 13))) (to900v 703)
            (eqTrans (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (weakHead (weakHead hR16)) (weakHead hS17)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact leRwR _ (eqSymm hNa) (leRwL _ (eqSymm (eqTrans (congrAddL _ hNp) (addAssoc (.succ (.var 704)) (.var 17) (.succ (.var 704)))))
          (addLeAddL (.succ (.var 704)) (weakHead hTailLe)))
      · -- 10 ≠ zeroO: get we (18) and ne (19) at succ 704!
        let Δ6 := Form.neg (.eq (.var 10) zeroO) :: Δ5
        have hFr6 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr5 z hz)
        refine exE_as 820 18 (rawCanonWorm_total (tbv 10) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))
          (rawCanonWorm_boundIn _ _) (by decide) (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
          (hFr6 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hR18 : RawCanonWorm (.var 10) (.var 18) := by
          simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide] using assumeHead
        haveP hW18 := rawCanonWorm_isWord (tbv 10) (tbv 18) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))) hR18
        let Δ7 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 18) :: Δ6
        have hFr7 : ∀ z, (19 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ7 := fun z hz =>
          freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide]
                              exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr6 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine exE_as 820 19 (sumSizeJ_total (tbv 18) (termBelow_succ (tbv 704)) hW18) (sumSizeJ_boundIn _ _ _) (by decide)
          (hFr7 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr7 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
          (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hS19 : SumSizeJ (.var 18) (.succ (.var 704)) (.var 19) := by
          simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
        haveP hNa := normJ_cons_pos_pos (tbv 10) (termBelow_consT (tbv 11) (tbv 12)) (tbv 18) (tbv 14) (tbv 702) (tbv 704) (tbv 19) (tbv 15) (tbv 705)
          (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))))
          (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))))
          (weakHead (weakHead assumeHead)) (consO_ne_zero (.var 11) (.var 12))
          (weakHead hR18) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hR14))))))
          (rawCanonWorm_congr (to900v 0) (to900v 702) (to900 (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12)))) (to900v 702)
            (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          hS19 (weakHead (weakHead (weakHead (weakHead (weakHead hS15)))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        refine orE (em (.eq (.var 13) zeroO)) ?_ ?_
        · haveP hNp := normJ_omegaPow_pos (tbv 10) (tbv 18) (tbv 703) (tbv 704) (tbv 19) (tbv 706)
            (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))))
            (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hR18))
            (rawCanonWorm_congr (to900v 701) (to900v 703) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 703)
              (eqTrans (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (consO_congr (eqRefl _) assumeHead))
              (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
            (weakHead hS19) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          exact leRwR _ (eqSymm (weakHead hNa)) (leRwL _ (eqSymm (congrAddL _ hNp)) (addLeAddL (.var 19) (leftLeAdd (.succ (.var 704)) (.var 15))))
        · haveP hNp := normJ_cons_pos_pos (tbv 10) (tbv 13) (tbv 18) (tbv 16) (tbv 703) (tbv 704) (tbv 19) (tbv 17) (tbv 706)
            (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))))
            (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC13)))))))))
            (weakHead (weakHead (weakHead assumeHead))) assumeHead (weakHead (weakHead hR18))
            (weakHead (weakHead (weakHead (weakHead (weakHead hR16)))))
            (rawCanonWorm_congr (to900v 701) (to900v 703) (to900 (termBelow_consT (tbv 10) (tbv 13))) (to900v 703)
              (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
            (weakHead hS19) (weakHead (weakHead (weakHead (weakHead hS17))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          haveP hRw : Form.eq (.add (.add (.var 19) (.add (.succ (.var 704)) (.var 17))) (.succ (.var 704)))
              (.add (.var 19) (.add (.succ (.var 704)) (.add (.var 17) (.succ (.var 704))))) :=
            eqTrans (addAssoc (.var 19) (.add (.succ (.var 704)) (.var 17)) (.succ (.var 704)))
              (congrAddR (.var 19) (addAssoc (.succ (.var 704)) (.var 17) (.succ (.var 704))))
          exact leRwR _ (eqSymm (weakHead hNa)) (leRwL _ (eqSymm (eqTrans (congrAddL _ hNp) hRw))
            (addLeAddL (.var 19) (addLeAddL (.succ (.var 704)) (weakHead (weakHead (weakHead (weakHead hTailLe)))))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) ?_))))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 701 :: 702 :: 703 :: 704 :: 705 :: 706 :: boundVars (inner (.var 0) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := hIB _ _ _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    rw [hFSub (.var 700)] at h0
    exact allE_self 706 _ (allE_self 705 _ (allE_self 704 _ (allE_self 703 _ (allE_self 702 _ (allE_self 701 _ h0)))))
  have hI := inst_closed_fn7 (Γ := Γ) inner hIB hISub ha hp hwa hwp hj hna hnp hCl
  exact impE (impE (impE (impE (impE (impE hI hCa) hPS) hRa) hRp) hSa) hSp

/-- `RepeatOmegaO zeroO k g → N_j(g) = k * succ j`. -/
theorem normJ_repeatOmegaO_zero {Γ : List Form} {k g wg j ng : Term}
    (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hwg : TermBelow 800 wg) (hj : TermBelow 800 j) (hng : TermBelow 800 ng)
    (hRep : Prov Γ (RepeatOmegaO zeroO k g)) (hRg : Prov Γ (RawCanonWorm g wg)) (hSg : Prov Γ (SumSizeJ wg j ng)) :
    Prov Γ (.eq ng (.mul k (.succ j))) := by
  let inner (k' g' wg' j' ng' : Term) : Form :=
    .imp (RepeatOmegaO zeroO k' g') (.imp (RawCanonWorm g' wg') (.imp (SumSizeJ wg' j' ng') (.eq ng' (.mul k' (.succ j')))))
  have hIB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4) := fun _ _ _ _ _ =>
    allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _) (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))
  have hISub : ∀ t0 t1 t2 t3 t4 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4).subst v s = inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, repeatOmegaO_subst (x := v) hv9, rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  let F : Form := .all 710 (.all 711 (.all 712 (.all 713 (inner (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFSub : ∀ s, F.subst 700 s = .all 710 (.all 711 (.all 712 (.all 713 (inner s (.var 710) (.var 711) (.var 712) (.var 713))))) := fun s => by
    simp only [F, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
      show (713 : Nat) ≠ 700 by decide, ↓reduceIte, hISub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hCl0 : Prov [] (.all 700 F) := by
    refine indOn 700 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub .zero]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI (impI ?_))))))
      haveP hg0 := repeatOmegaO_unique tb0 tb0 (tbv 710) tb0 (weakHead (weakHead assumeHead)) (repeatOmegaO_zero tb0)
      haveP hng0 := normJ_zero (tbv 711) (tbv 712) (tbv 713)
        (rawCanonWorm_congr (to900v 710) (to900v 711) (to900 tb0) (to900v 711) hg0 (eqRefl _) (weakHead assumeHead)) assumeHead
      exact eqTrans hng0 (eqSymm (zeroMul (.succ (.var 712))))
    · rw [hFSub (.succ (.var 700))]
      have hFrA : ∀ z, 710 ≤ z → z ≤ 713 → FreshInCtx z [F] := fun z h1 h2 =>
        freshInCtx_cons (by
          by_cases c0 : z = 710; exact not_mem_freeVars_all (Or.inl c0)
          by_cases c1 : z = 711; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c1)))
          by_cases c2 : z = 712; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c2)))))
          have c3 : z = 713 := by omega
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c3)))))))) (freshInCtx_nil _)
      refine allI 710 (hFrA 710 (by omega) (by omega)) (allI 711 (hFrA 711 (by omega) (by omega))
        (allI 712 (hFrA 712 (by omega) (by omega)) (allI 713 (hFrA 713 (by omega) (by omega)) (impI (impI (impI ?_))))))
      let Δ0 := [SumSizeJ (.var 711) (.var 712) (.var 713), RawCanonWorm (.var 710) (.var 711), RepeatOmegaO zeroO (.succ (.var 700)) (.var 710), F]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (not_mem_freeVars_imp (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)))))))))))) (freshInCtx_nil _))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → z ∉ (Form.eq (.var 713) (.mul (.succ (.var 700)) (.succ (.var 712)))).freeVars := fun z hz hm => by
        simp [Form.freeVars, Term.vars] at hm; omega
      refine repeatOmegaO_cases 10 11 12 tb0 (termBelow_succ (tbv 700)) (tbv 710) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
        ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead assumeHead))
        (botE (negE (succNeZero (.var 700)) (andEL assumeHead))) ?_
      haveP hkEq := succInj (andEL assumeHead)
      haveP hRep12 := repeatOmegaO_congr tb0 (tbv 11) (tbv 12) tb0 (tbv 700) (tbv 12) (eqRefl _) (eqSymm hkEq) (eqRefl _) (andER (andER assumeHead))
      haveP hC12 := repeatOmegaO_isCNF tb0 (tbv 700) (tbv 12) isCNF_zero hRep12
      let Δ1 := Form.and (.eq (.succ (.var 700)) (.succ (.var 11))) (.and (.eq (.var 710) (consO zeroO (.var 12))) (RepeatOmegaO zeroO (.var 11) (.var 12))) :: Δ0
      have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 13 (rawCanonWorm_total (tbv 12) (isCNF_to_raw (tbv 12) hC12)) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR13 : RawCanonWorm (.var 12) (.var 13) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW13 := rawCanonWorm_isWord (tbv 12) (tbv 13) (isCNF_to_raw (tbv 12) (weakHead hC12)) hR13
      let Δ2 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 15) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 14 (sumSizeJ_total (tbv 13) (tbv 712) hW13) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS14 : SumSizeJ (.var 13) (.var 712) (.var 14) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide, show (712 : Nat) ≠ 820 by decide] using assumeHead
      haveP hI1 := allE 710 (.var 12) _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide, ↓reduceIte,
        hISub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 710 by decide] at hI1
      haveP hI2 := allE 711 (.var 13) _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI1
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, ↓reduceIte, hISub _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 711 by decide, show (12 : Nat) ≠ 711 by decide] at hI2
      haveP hI3 := allE_self 712 _ hI2
      haveP hI4 := allE 713 (.var 14) _ (safe_of_boundIn_below (hIB _ _ _ _ _) (tbv 14)) hI3
      simp only [hISub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 713 by decide, show (12 : Nat) ≠ 713 by decide,
        show (13 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide] at hI4
      haveP hEq14 := impE (impE (impE hI4 (weakHead (weakHead hRep12))) (weakHead hR13)) hS14
      haveP hNg := normJ_cons0 (tbv 12) (tbv 711) (tbv 13) (tbv 712) (tbv 713) (tbv 14)
        (isCNF_to_raw (tbv 12) (weakHead (weakHead hC12)))
        (rawCanonWorm_congr (to900v 710) (to900v 711) (to900 (termBelow_consT tb0 (tbv 12))) (to900v 711)
          (andEL (andER (weakHead (weakHead assumeHead)))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead hR13) hS14 (weakHead (weakHead (weakHead assumeHead)))
      exact eqTrans hNg (eqTrans (congrAddR (.succ (.var 712)) hEq14) (eqTrans (addComm _ _) (eqSymm (succMul (.var 700) (.succ (.var 712))))))
  have hI := inst_closed_fn5 (Γ := Γ) inner hIB hISub hk hg hwg hj hng hCl0
  exact impE (impE (impE hI hRep) hRg) hSg

/-- `e ≠ 0 → RepeatOmegaO e (succ k) g → N_j(g) + succ j = succ k * (N_{j+1}(e) + succ j)`. -/
theorem normJ_repeatOmegaO_pos {Γ : List Form} {k e we g wg j ne ng : Term}
    (hk : TermBelow 800 k) (he : TermBelow 800 e) (hwe : TermBelow 800 we) (hg : TermBelow 800 g)
    (hwg : TermBelow 800 wg) (hj : TermBelow 800 j) (hne : TermBelow 800 ne) (hng : TermBelow 800 ng)
    (hCe : Prov Γ (IsCNF e)) (heNz : Prov Γ (.neg (.eq e zeroO)))
    (hRep : Prov Γ (RepeatOmegaO e (.succ k) g)) (hRe : Prov Γ (RawCanonWorm e we))
    (hSe : Prov Γ (SumSizeJ we (.succ j) ne)) (hRg : Prov Γ (RawCanonWorm g wg)) (hSg : Prov Γ (SumSizeJ wg j ng)) :
    Prov Γ (.eq (.add ng (.succ j)) (.mul (.succ k) (.add ne (.succ j)))) := by
  let inner (k' e' we' g' wg' j' ne' ng' : Term) : Form :=
    .imp (IsCNF e') (.imp (.neg (.eq e' zeroO)) (.imp (RepeatOmegaO e' (.succ k') g')
    (.imp (RawCanonWorm e' we') (.imp (SumSizeJ we' (.succ j') ne')
    (.imp (RawCanonWorm g' wg') (.imp (SumSizeJ wg' j' ng')
      (.eq (.add ng' (.succ j')) (.mul (.succ k') (.add ne' (.succ j'))))))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6 t7) := fun _ _ _ _ _ _ _ _ =>
    allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 t7 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6 t7).subst v s =
        inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) (t7.subst v s) :=
    fun _ _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, isCNF_subst (x := v) hv9, repeatOmegaO_subst (x := v) hv9,
        rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  let F : Form := .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
    (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))
  have hFSub : ∀ s, F.subst 700 s = .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (inner s (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))) := fun s => by
    simp only [F, Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide,
      show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, show (707 : Nat) ≠ 700 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hCl0 : Prov [] (.all 700 F) := by
    refine indOn 700 F (freshInCtx_nil _) ?_ ?_
    · rw [hFSub .zero]
      refine allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _)
        (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (allI 707 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
      -- RepeatOmegaO 701 (succ 0) 703 -> 703 = consO 701 zeroO
      haveP hgEq := repeatOmegaO_unique (tbv 701) (termBelow_succ tb0) (tbv 703) (termBelow_consT (tbv 701) tb0)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (repeatOmegaO_succ (tbv 701) tb0 tb0 (repeatOmegaO_zero (tbv 701)))
      haveP hNg := normJ_omegaPow_pos (tbv 701) (tbv 702) (tbv 704) (tbv 705) (tbv 706) (tbv 707)
        (isCNF_to_raw (tbv 701) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead assumeHead)))
        (rawCanonWorm_congr (to900v 703) (to900v 704) (to900 (termBelow_consT (tbv 701) tb0)) (to900v 704) hgEq (eqRefl _) (weakHead assumeHead))
        (weakHead (weakHead assumeHead)) assumeHead
      exact eqTrans (congrAddL _ hNg) (eqSymm (eqTrans (succMul .zero _) (eqTrans (congrAddL _ (zeroMul _)) (zeroAdd _))))
    · rw [hFSub (.succ (.var 700))]
      have hFrA : ∀ z, 701 ≤ z → z ≤ 707 → FreshInCtx z [F] := fun z h1 h2 =>
        freshInCtx_cons (by
          by_cases c1 : z = 701; exact not_mem_freeVars_all (Or.inl c1)
          by_cases c2 : z = 702; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c2)))
          by_cases c3 : z = 703; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c3)))))
          by_cases c4 : z = 704; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c4)))))))
          by_cases c5 : z = 705; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c5)))))))))
          by_cases c6 : z = 706; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c6)))))))))))
          have c7 : z = 707 := by omega
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c7)))))))))))))) (freshInCtx_nil _)
      refine allI 701 (hFrA 701 (by omega) (by omega)) (allI 702 (hFrA 702 (by omega) (by omega))
        (allI 703 (hFrA 703 (by omega) (by omega)) (allI 704 (hFrA 704 (by omega) (by omega))
        (allI 705 (hFrA 705 (by omega) (by omega)) (allI 706 (hFrA 706 (by omega) (by omega))
        (allI 707 (hFrA 707 (by omega) (by omega)) (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
      -- 700=k, 701=e, 702=we, 703=g, 704=wg, 705=j, 706=ne, 707=ng
      let Δ0 := [SumSizeJ (.var 704) (.var 705) (.var 707), RawCanonWorm (.var 703) (.var 704),
        SumSizeJ (.var 702) (.succ (.var 705)) (.var 706), RawCanonWorm (.var 701) (.var 702),
        RepeatOmegaO (.var 701) (.succ (.succ (.var 700))) (.var 703), .neg (.eq (.var 701) zeroO), IsCNF (.var 701), F]
      have hFr : ∀ z, (10 ≤ z ∧ z ≤ 18) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
        freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
          (not_mem_freeVars_imp (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_imp (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (not_mem_freeVars_imp (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_imp (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)))))))))))))))))))))) (freshInCtx_nil _))))))))
      have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 18) ∨ 800 ≤ z → z ∉ (Form.eq (.add (.var 707) (.succ (.var 705))) (.mul (.succ (.succ (.var 700))) (.add (.var 706) (.succ (.var 705))))).freeVars := fun z hz hm => by
        simp [Form.freeVars, Term.vars] at hm; omega
      refine repeatOmegaO_cases 10 11 12 (tbv 701) (termBelow_succ (termBelow_succ (tbv 700))) (tbv 703) ⟨by omega, by omega, by omega⟩
        (fun y hy => hFr y (Or.inr hy)) (fun z hz => by simp [Form.freeVars, Term.vars] at hz; omega)
        ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
        ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (botE (negE (succNeZero (.succ (.var 700))) (andEL assumeHead))) ?_
      haveP hkEq := succInj (andEL assumeHead)
      haveP hRep12 := repeatOmegaO_congr (tbv 701) (tbv 11) (tbv 12) (tbv 701) (termBelow_succ (tbv 700)) (tbv 12) (eqRefl _) (eqSymm hkEq) (eqRefl _) (andER (andER assumeHead))
      haveP hC12 := repeatOmegaO_isCNF (tbv 701) (termBelow_succ (tbv 700)) (tbv 12)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hRep12
      let Δ1 := Form.and (.eq (.succ (.succ (.var 700))) (.succ (.var 11))) (.and (.eq (.var 703) (consO (.var 701) (.var 12))) (RepeatOmegaO (.var 701) (.var 11) (.var 12))) :: Δ0
      have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 18) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
          (hFr z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      -- Show `12 ≠ zeroO` via `repeatOmegaO_cases` on `hRep12`:
      haveP h12Nz : Form.neg (.eq (.var 12) zeroO) := negI (by
        refine repeatOmegaO_cases 15 16 17 (tbv 701) (termBelow_succ (tbv 700)) (tbv 12) ⟨by omega, by omega, by omega⟩
          (fun y hy => freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr1 y (Or.inr hy)))
          (fun _ hm => by simp [Form.bot, Form.freeVars, Term.vars] at hm)
          ⟨freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hFr1 15 (Or.inl (by omega))),
           freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hFr1 16 (Or.inl (by omega))),
           freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (hFr1 17 (Or.inl (by omega)))⟩
          ⟨(by intro hm; simp [Form.bot, Form.freeVars, Term.vars] at hm), (by intro hm; simp [Form.bot, Form.freeVars, Term.vars] at hm), (by intro hm; simp [Form.bot, Form.freeVars, Term.vars] at hm)⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead hRep12)
          (negE (succNeZero (.var 700)) (andEL assumeHead))
          (negE (consO_ne_zero (.var 701) (.var 17)) (eqTrans (eqSymm (andEL (andER assumeHead))) (weakHead assumeHead))))
      -- 13 = wg', 14 = ng'
      refine exE_as 820 13 (rawCanonWorm_total (tbv 12) (isCNF_to_raw (tbv 12) hC12)) (rawCanonWorm_boundIn _ _) (by decide)
        (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
        (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR13 : RawCanonWorm (.var 12) (.var 13) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW13 := rawCanonWorm_isWord (tbv 12) (tbv 13) (isCNF_to_raw (tbv 12) (weakHead hC12)) hR13
      let Δ2 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 13) :: Δ1
      have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 18) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 14 (sumSizeJ_total (tbv 13) (tbv 705) hW13) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS14 : SumSizeJ (.var 13) (.var 705) (.var 14) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide, show (705 : Nat) ≠ 820 by decide] using assumeHead
      haveP hI1 := allE_self 701 _ (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      haveP hI2 := allE_self 702 _ hI1
      haveP hI3 := allE 703 (.var 12) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _ _))))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI2
      simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, show (707 : Nat) ≠ 703 by decide,
        ↓reduceIte, hISub _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 703 by decide, show (701 : Nat) ≠ 703 by decide, show (702 : Nat) ≠ 703 by decide] at hI3
      haveP hI4 := allE 704 (.var 13) _ (safe_of_boundIn_below (lo := 705) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _ _)))))
        (fun z hz => by simp [Term.vars] at hz; omega)) hI3
      simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (707 : Nat) ≠ 704 by decide,
        ↓reduceIte, hISub _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 704 by decide, show (701 : Nat) ≠ 704 by decide, show (702 : Nat) ≠ 704 by decide, show (12 : Nat) ≠ 704 by decide] at hI4
      haveP hI5 := allE_self 705 _ hI4
      haveP hI6 := allE_self 706 _ hI5
      haveP hI7 := allE 707 (.var 14) _ (safe_of_boundIn_below (hIB _ _ _ _ _ _ _ _) (tbv 14)) hI6
      simp only [hISub _ _ _ _ _ _ _ _ 707 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 707 by decide, show (701 : Nat) ≠ 707 by decide, show (702 : Nat) ≠ 707 by decide, show (12 : Nat) ≠ 707 by decide,
        show (13 : Nat) ≠ 707 by decide, show (705 : Nat) ≠ 707 by decide, show (706 : Nat) ≠ 707 by decide] at hI7
      haveP hIH := impE (impE (impE (impE (impE (impE (impE hI7
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (weakHead (weakHead hRep12)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (weakHead hR13)) hS14
      haveP hNg := normJ_cons_pos_pos (tbv 701) (tbv 12) (tbv 702) (tbv 13) (tbv 704) (tbv 705) (tbv 706) (tbv 14) (tbv 707)
        (isCNF_to_raw (tbv 701) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        (isCNF_to_raw (tbv 12) (weakHead (weakHead hC12)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead h12Nz))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (weakHead hR13)
        (rawCanonWorm_congr (to900v 703) (to900v 704) (to900 (termBelow_consT (tbv 701) (tbv 12))) (to900v 704)
          (andEL (andER (weakHead (weakHead assumeHead)))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hS14 (weakHead (weakHead (weakHead assumeHead)))
      -- (ne + (succ j + ng')) + succ j = (ng' + succ j) + (ne + succ j) = succ k * (ne + succ j) + (ne + succ j) = succ (succ k) * (ne + succ j)
      haveP hRw : Form.eq (.add (.add (.var 706) (.add (.succ (.var 705)) (.var 14))) (.succ (.var 705)))
          (.add (.add (.var 14) (.succ (.var 705))) (.add (.var 706) (.succ (.var 705)))) :=
        eqTrans (addAssoc (.var 706) (.add (.succ (.var 705)) (.var 14)) (.succ (.var 705)))
          (eqTrans (congrAddR (.var 706) (eqTrans (congrAddL (.succ (.var 705)) (addComm (.succ (.var 705)) (.var 14)))
              (addComm (.add (.var 14) (.succ (.var 705))) (.succ (.var 705)))))
            (eqTrans (eqSymm (addAssoc (.var 706) (.succ (.var 705)) (.add (.var 14) (.succ (.var 705)))))
              (addComm (.add (.var 706) (.succ (.var 705))) (.add (.var 14) (.succ (.var 705))))))
      exact eqTrans (congrAddL _ hNg) (eqTrans hRw (eqTrans (congrAddL _ hIH) (eqSymm (succMul (.succ (.var 700)) (.add (.var 706) (.succ (.var 705)))))))
  have hI := inst_closed_fn8 (Γ := Γ) inner hIB hISub hk he hwe hg hwg hj hne hng hCl0
  exact impE (impE (impE (impE (impE (impE (impE hI hCe) heNz) hRep) hRe) hSe) hRg) hSg

/-- Fundamental-sequence worm norm bound: `FundO a x b → N_j(b) ≤ (x + 1) * N_j(a)`. -/
theorem wormNormJ_fund_le {Γ : List Form} {a x b wa j na wb nb : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b)
    (hwa : TermBelow 800 wa) (hj : TermBelow 800 j) (hna : TermBelow 800 na)
    (hwb : TermBelow 800 wb) (hnb : TermBelow 800 nb)
    (hCa : Prov Γ (IsCNF a)) (hF : Prov Γ (FundO a x b))
    (hRa : Prov Γ (RawCanonWorm a wa)) (hSa : Prov Γ (SumSizeJ wa j na))
    (hRb : Prov Γ (RawCanonWorm b wb)) (hSb : Prov Γ (SumSizeJ wb j nb)) :
    Prov Γ (.le nb (.mul (.succ x) na)) := by
  let inner (a' x' b' wa' j' na' wb' nb' : Term) : Form :=
    .imp (IsCNF a') (.imp (FundO a' x' b') (.imp (RawCanonWorm a' wa') (.imp (SumSizeJ wa' j' na')
    (.imp (RawCanonWorm b' wb') (.imp (SumSizeJ wb' j' nb') (.le nb' (.mul (.succ x') na')))))))
  have hIB : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 800 906 (inner t0 t1 t2 t3 t4 t5 t6 t7) := fun _ _ _ _ _ _ _ _ =>
    allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (fundO_boundIn _ _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_imp (rawCanonWorm_boundIn _ _)
    (allBoundIn_imp (sumSizeJ_boundIn _ _ _) (allBoundIn_le _ _ _ _))))))
  have hISub : ∀ t0 t1 t2 t3 t4 t5 t6 t7 v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (inner t0 t1 t2 t3 t4 t5 t6 t7).subst v s =
        inner (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) (t7.subst v s) :=
    fun _ _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.le, Form.subst, isCNF_subst (x := v) hv9, fundO_subst (x := v) hv9,
        rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, Term.subst]
  let F : Form := .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
    (inner (.var 0) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))
  have hFB : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn (hIB _ _ _ _ _ _ _ _))))))))
  have hF0 : ∀ u ∈ F.freeVars, u = 0 := fun u hu => by
    simp only [F, inner, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hu
    rcases hu with ⟨⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | (h7 | h8), n7⟩, n6⟩, n5⟩, n4⟩, n3⟩, n2⟩, n1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ u h1; simp [Term.vars] at this; exact this
    · rcases (pair3T_vars _ _ _ u).mp (hornDerivable_freeVars fundBody_valid _ u h2) with h | h | h <;> simp [Term.vars] at h; exact h; omega; omega
    · rcases rawCanonWorm_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h; exact h; omega
    · rcases sumSizeJ_freeVars _ _ _ u h4 with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases rawCanonWorm_freeVars _ _ u h5 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases sumSizeJ_freeVars _ _ _ u h6 with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at h7; omega
    · simp [Term.vars] at h8; omega
  have hFSub : ∀ s, F.subst 0 s = .all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (inner s (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))) := fun s => by
    simp only [F, Form.subst, show (701 : Nat) ≠ 0 by decide, show (702 : Nat) ≠ 0 by decide, show (703 : Nat) ≠ 0 by decide,
      show (704 : Nat) ≠ 0 by decide, show (705 : Nat) ≠ 0 by decide, show (706 : Nat) ≠ 0 by decide, show (707 : Nat) ≠ 0 by decide,
      ↓reduceIte, hISub _ _ _ _ _ _ _ _ 0 (Or.inl (by decide)), Term.subst]
  -- Helper to instantiate an IH `F.subst 0 a'` (`TermBelow 700 a'`) at any `TermBelow 800` args `x', b', wa', j', na', wb', nb'`:
  have hIHInst : ∀ {Δ : List Form} {a' x' b' wa' j' na' wb' nb' : Term},
      TermBelow 700 a' → TermBelow 800 x' → TermBelow 800 b' → TermBelow 800 wa' → TermBelow 800 j' →
      TermBelow 800 na' → TermBelow 800 wb' → TermBelow 800 nb' →
      Prov Δ (F.subst 0 a') → Prov Δ (inner a' x' b' wa' j' na' wb' nb') := by
    intro Δ a' x' b' wa' j' na' wb' nb' ha' hx' hb' hwa' hj' hna' hwb' hnb' hAll
    rw [hFSub a'] at hAll
    have hRen : Prov [] (.all 910 (.imp (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
        (inner (.var 910) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))))
        (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
          (inner (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917))))))))))) := by
      have hFrR : ∀ v, 911 ≤ v → v ≤ 917 → FreshInCtx v
          [.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
            (inner (.var 910) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))] := fun v _ _ =>
        freshInCtx_cons (by intro hm
                            have := hF0 v (by rw [← hFSub (.var 910)] at hm
                                              rcases form_freeVars_subst_sub F 0 (.var 910) hm with ⟨h1, _⟩ | h2
                                              · exact h1
                                              · simp [Term.vars] at h2; omega)
                            omega) (freshInCtx_nil _)
      refine allI 910 (freshInCtx_nil _) (impI (allI 911 (hFrR 911 (by omega) (by omega)) (allI 912 (hFrR 912 (by omega) (by omega))
        (allI 913 (hFrR 913 (by omega) (by omega)) (allI 914 (hFrR 914 (by omega) (by omega)) (allI 915 (hFrR 915 (by omega) (by omega))
        (allI 916 (hFrR 916 (by omega) (by omega)) (allI 917 (hFrR 917 (by omega) (by omega)) ?_))))))))
      have hO : ∀ {k v : Nat} {G : Form}, AllBoundIn 700 906 G → 906 ≤ v →
          Prov [.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
            (inner (.var 910) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))] (.all k G) →
          Prov [.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
            (inner (.var 910) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))] (G.subst k (.var v)) :=
        fun {_ v _} hBG hv hA => allE _ (.var v) _ (safe_of_not_bound fun y hy hm => by simp only [Term.vars, List.mem_singleton] at hm; cases hm; have := hBG _ hy; omega) hA
      have hB7 : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 700 906 (inner t0 t1 t2 t3 t4 t5 t6 t7) := fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _ _)
      have p1 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))))))) (v := 911) (by omega) assumeHead
      simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide,
        show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, show (707 : Nat) ≠ 701 by decide, ↓reduceIte,
        hISub _ _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 701 by decide] at p1
      have p2 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)))))) (v := 912) (by omega) p1
      simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide,
        show (706 : Nat) ≠ 702 by decide, show (707 : Nat) ≠ 702 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst,
        show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide] at p2
      have p3 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))))) (v := 913) (by omega) p2
      simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, show (707 : Nat) ≠ 703 by decide, ↓reduceIte,
        hISub _ _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 703 by decide, show (911 : Nat) ≠ 703 by decide, show (912 : Nat) ≠ 703 by decide] at p3
      have p4 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)))) (v := 914) (by omega) p3
      simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, show (707 : Nat) ≠ 704 by decide, ↓reduceIte,
        hISub _ _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 704 by decide, show (911 : Nat) ≠ 704 by decide, show (912 : Nat) ≠ 704 by decide, show (913 : Nat) ≠ 704 by decide] at p4
      have p5 := hO (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _))) (v := 915) (by omega) p4
      simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, show (707 : Nat) ≠ 705 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst,
        show (910 : Nat) ≠ 705 by decide, show (911 : Nat) ≠ 705 by decide, show (912 : Nat) ≠ 705 by decide, show (913 : Nat) ≠ 705 by decide, show (914 : Nat) ≠ 705 by decide] at p5
      have p6 := hO (allBoundIn_all (by omega) (by omega) (hB7 _ _ _ _ _ _ _ _)) (v := 916) (by omega) p5
      simp only [Form.subst, show (707 : Nat) ≠ 706 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst,
        show (910 : Nat) ≠ 706 by decide, show (911 : Nat) ≠ 706 by decide, show (912 : Nat) ≠ 706 by decide, show (913 : Nat) ≠ 706 by decide,
        show (914 : Nat) ≠ 706 by decide, show (915 : Nat) ≠ 706 by decide] at p6
      have p7 := hO (hB7 _ _ _ _ _ _ _ _) (v := 917) (by omega) p6
      simpa only [hISub _ _ _ _ _ _ _ _ 707 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (910 : Nat) ≠ 707 by decide, show (911 : Nat) ≠ 707 by decide,
        show (912 : Nat) ≠ 707 by decide, show (913 : Nat) ≠ 707 by decide, show (914 : Nat) ≠ 707 by decide, show (915 : Nat) ≠ 707 by decide, show (916 : Nat) ≠ 707 by decide] using p7
    have hB9 : ∀ t0 t1 t2 t3 t4 t5 t6 t7, AllBoundIn 800 918 (inner t0 t1 t2 t3 t4 t5 t6 t7) := fun _ _ _ _ _ _ _ _ => allBoundIn_mono (by omega) (by omega) (hIB _ _ _ _ _ _ _ _)
    have hB700 : AllBoundIn 700 918 (.imp (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
        (inner (.var 910) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))))
        (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 (.all 916 (.all 917
          (inner (.var 910) (.var 911) (.var 912) (.var 913) (.var 914) (.var 915) (.var 916) (.var 917)))))))))) :=
      allBoundIn_imp
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))))))))
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))))))))
    have e0 := allE_below (lo := 700) (hi := 918) 910 a' _ hB700 ha' (ofDerives (Γ := Δ) hRen)
    simp only [Form.subst, show (701 : Nat) ≠ 910 by decide, show (702 : Nat) ≠ 910 by decide, show (703 : Nat) ≠ 910 by decide,
      show (704 : Nat) ≠ 910 by decide, show (705 : Nat) ≠ 910 by decide, show (706 : Nat) ≠ 910 by decide, show (707 : Nat) ≠ 910 by decide,
      show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
      show (915 : Nat) ≠ 910 by decide, show (916 : Nat) ≠ 910 by decide, show (917 : Nat) ≠ 910 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at e0
    have ha8 : TermBelow 800 a' := fun z hz => by have := ha' z hz; omega
    have e1 := allE_below (lo := 800) (hi := 918) 911 x' _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))))))) hx' (impE e0 hAll)
    simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
      show (915 : Nat) ≠ 911 by decide, show (916 : Nat) ≠ 911 by decide, show (917 : Nat) ≠ 911 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst, term_subst_of_not_free a' 911 _ (termBelow_not_mem ha8 (by omega))] at e1
    have e2 := allE_below (lo := 800) (hi := 918) 912 b' _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))))) hb' e1
    simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
      show (916 : Nat) ≠ 912 by decide, show (917 : Nat) ≠ 912 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free a' 912 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free x' 912 _ (termBelow_not_mem hx' (by omega))] at e2
    have e3 := allE_below (lo := 800) (hi := 918) 913 wa' _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))))) hwa' e2
    simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (916 : Nat) ≠ 913 by decide, show (917 : Nat) ≠ 913 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst, term_subst_of_not_free a' 913 _ (termBelow_not_mem ha8 (by omega)),
      term_subst_of_not_free x' 913 _ (termBelow_not_mem hx' (by omega)), term_subst_of_not_free b' 913 _ (termBelow_not_mem hb' (by omega))] at e3
    have e4 := allE_below (lo := 800) (hi := 918) 914 j' _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)))) hj' e3
    simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide, show (917 : Nat) ≠ 914 by decide, ↓reduceIte,
      hISub _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst, term_subst_of_not_free a' 914 _ (termBelow_not_mem ha8 (by omega)),
      term_subst_of_not_free x' 914 _ (termBelow_not_mem hx' (by omega)), term_subst_of_not_free b' 914 _ (termBelow_not_mem hb' (by omega)),
      term_subst_of_not_free wa' 914 _ (termBelow_not_mem hwa' (by omega))] at e4
    have e5 := allE_below (lo := 800) (hi := 918) 915 na' _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _))) hna' e4
    simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free a' 915 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free x' 915 _ (termBelow_not_mem hx' (by omega)),
      term_subst_of_not_free b' 915 _ (termBelow_not_mem hb' (by omega)), term_subst_of_not_free wa' 915 _ (termBelow_not_mem hwa' (by omega)),
      term_subst_of_not_free j' 915 _ (termBelow_not_mem hj' (by omega))] at e5
    have e6 := allE_below (lo := 800) (hi := 918) 916 wb' _ (allBoundIn_all (by omega) (by omega) (hB9 _ _ _ _ _ _ _ _)) hwb' e5
    simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, ↓reduceIte, hISub _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst,
      term_subst_of_not_free a' 916 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free x' 916 _ (termBelow_not_mem hx' (by omega)),
      term_subst_of_not_free b' 916 _ (termBelow_not_mem hb' (by omega)), term_subst_of_not_free wa' 916 _ (termBelow_not_mem hwa' (by omega)),
      term_subst_of_not_free j' 916 _ (termBelow_not_mem hj' (by omega)), term_subst_of_not_free na' 916 _ (termBelow_not_mem hna' (by omega))] at e6
    have e7 := allE_below (lo := 800) (hi := 918) 917 nb' _ (hB9 _ _ _ _ _ _ _ _) hnb' e6
    simpa only [hISub _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a' 917 _ (termBelow_not_mem ha8 (by omega)), term_subst_of_not_free x' 917 _ (termBelow_not_mem hx' (by omega)),
      term_subst_of_not_free b' 917 _ (termBelow_not_mem hb' (by omega)), term_subst_of_not_free wa' 917 _ (termBelow_not_mem hwa' (by omega)),
      term_subst_of_not_free j' 917 _ (termBelow_not_mem hj' (by omega)), term_subst_of_not_free na' 917 _ (termBelow_not_mem hna' (by omega)),
      term_subst_of_not_free wb' 917 _ (termBelow_not_mem hwb' (by omega))] using e7
  have hCl0 : Derives (.all 0 F) := by
    refine strongInd1 hFB ?_
    refine allI 701 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 705 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 706 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
      (allI 707 (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by decide)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI (impI ?_))))))))))))
    -- 0=a, 701=x, 702=b, 703=wa, 704=j, 705=na, 706=wb, 707=nb
    -- Δ0: 0=Sb, 1=Rb, 2=Sa, 3=Ra, 4=F, 5=Ca, 6=IH
    let ih := Form.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))
    let Δ0 := [SumSizeJ (.var 706) (.var 704) (.var 707), RawCanonWorm (.var 702) (.var 706),
      SumSizeJ (.var 703) (.var 704) (.var 705), RawCanonWorm (.var 0) (.var 703),
      FundO (.var 0) (.var 701) (.var 702), IsCNF (.var 0), ih]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (fresh_ih1_of_only0 hF0 (by omega)) (freshInCtx_nil _)))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → z ∉ (Form.le (.var 707) (.mul (.succ (.var 701)) (.var 705))).freeVars := fun z hz hm => by
      simp [Form.le, Form.freeVars, Term.vars] at hm; omega
    refine fundO_cases 10 11 12 13 (tbv 0) (tbv 701) (tbv 702) ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      (fun y hy => hFr0 y (Or.inr hy))
      (fun z hz => by simp [Form.le, Form.freeVars, Term.vars] at hz; omega)
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega)), hFr0 13 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega)), hGNF 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_ ?_ ?_ ?_
    · -- Clause 1: 0 = 0 ∧ 702 = 0
      haveP hNb := normJ_zero (tbv 706) (tbv 704) (tbv 707)
        (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 tb0) (to900v 706) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))) (weakHead assumeHead)
      exact leRwL _ (eqSymm hNb) (zeroLe _)
    · -- Clause 2: 0 = 1 ∧ 702 = 0
      haveP hNb := normJ_zero (tbv 706) (tbv 704) (tbv 707)
        (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 tb0) (to900v 706) (andER assumeHead) (eqRefl _) (weakHead (weakHead assumeHead))) (weakHead assumeHead)
      exact leRwL _ (eqSymm hNb) (zeroLe _)
    · -- Clause 3: 0 = ω^(consO 10 11) ∧ PredSuccO (consO 10 11) 12 ∧ RepeatOmegaO 12 (succ 701) 702
      let Δ1 := Form.and (.eq (.var 0) (omegaPowO (consO (.var 10) (.var 11))))
        (.and (PredSuccO (consO (.var 10) (.var 11)) (.var 12)) (RepeatOmegaO (.var 12) (.succ (.var 701)) (.var 702))) :: Δ0
      have hFr1 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, consO_vars, Term.vars]; omega))
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hCe := andEL (isCNF_cons_inv (termBelow_consT (tbv 10) (tbv 11)) tb0
        (isCNF_congr (tbv 0) (termBelow_consT (termBelow_consT (tbv 10) (tbv 11)) tb0) (andEL assumeHead)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      haveP hC12 := andEL (predSuccO_props (termBelow_consT (tbv 10) (tbv 11)) (tbv 12) hCe (andEL (andER assumeHead)))
      -- 14 = we, 15 = ne at succ 704
      refine exE_as 820 14 (rawCanonWorm_total (termBelow_consT (tbv 10) (tbv 11)) (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) hCe))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr1 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
      haveP hR14 : RawCanonWorm (consO (.var 10) (.var 11)) (.var 14) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW14 := rawCanonWorm_isWord (termBelow_consT (tbv 10) (tbv 11)) (tbv 14) (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) (weakHead hCe)) hR14
      let Δ2 := (RawCanonWorm (consO (.var 10) (.var 11)) (.var 820)).subst 820 (.var 14) :: Δ1
      have hFr2 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 15 (sumSizeJ_total (tbv 14) (termBelow_succ (tbv 704)) hW14) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS15 : SumSizeJ (.var 14) (.succ (.var 704)) (.var 15) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ3 := (SumSizeJ (.var 14) (.succ (.var 704)) (.var 820)).subst 820 (.var 15) :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hNa := normJ_omegaPow_pos (termBelow_consT (tbv 10) (tbv 11)) (tbv 14) (tbv 703) (tbv 704) (tbv 15) (tbv 705)
        (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) (weakHead (weakHead hCe))) (consO_ne_zero (.var 10) (.var 11))
        (weakHead hR14)
        (rawCanonWorm_congr (to900v 0) (to900v 703) (to900 (termBelow_consT (termBelow_consT (tbv 10) (tbv 11)) tb0)) (to900v 703)
          (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        hS15 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      refine orE (em (.eq (.var 12) zeroO)) ?_ ?_
      · haveP hNb := normJ_repeatOmegaO_zero (termBelow_succ (tbv 701)) (tbv 702) (tbv 706) (tbv 704) (tbv 707)
          (repeatOmegaO_congr (tbv 12) (termBelow_succ (tbv 701)) (tbv 702) tb0 (termBelow_succ (tbv 701)) (tbv 702) assumeHead (eqRefl _) (eqRefl _)
            (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hPS := normJ_predSucc (termBelow_consT (tbv 10) (tbv 11)) tb0 (tbv 14) tb0 (termBelow_succ (tbv 704)) (tbv 15) tb0
          (weakHead (weakHead (weakHead hCe)))
          (predSuccO_congr (termBelow_consT (tbv 10) (tbv 11)) (tbv 12) (termBelow_consT (tbv 10) (tbv 11)) tb0 (eqRefl _) assumeHead
            (andEL (andER (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead hR14)) rawCanonWorm_zero (weakHead hS15) (sumSizeJ_nil (termBelow_succ (tbv 704)))
        haveP hLe1 := leTransCtx (leOfLt (leRefl (.succ (.var 704)))) (leRwL _ (zeroAdd _) hPS)
        exact leRwR _ (congrMulR _ (eqSymm (weakHead hNa))) (leRwL _ (eqSymm hNb) (mulLeMulL (.succ (.var 701)) hLe1))
      · let Δ4 := Form.neg (.eq (.var 12) zeroO) :: Δ3
        have hFr4 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr3 z hz)
        refine exE_as 820 16 (rawCanonWorm_total (tbv 12) (isCNF_to_raw (tbv 12) (weakHead (weakHead (weakHead hC12)))))
          (rawCanonWorm_boundIn _ _) (by decide) (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
          (hFr4 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hR16 : RawCanonWorm (.var 12) (.var 16) := by
          simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
        haveP hW16 := rawCanonWorm_isWord (tbv 12) (tbv 16) (isCNF_to_raw (tbv 12) (weakHead (weakHead (weakHead (weakHead hC12))))) hR16
        let Δ5 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 16) :: Δ4
        have hFr5 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
          freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]
                              exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine exE_as 820 17 (sumSizeJ_total (tbv 16) (termBelow_succ (tbv 704)) hW16) (sumSizeJ_boundIn _ _ _) (by decide)
          (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
          (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hS17 : SumSizeJ (.var 16) (.succ (.var 704)) (.var 17) := by
          simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
        haveP hRepEq := normJ_repeatOmegaO_pos (tbv 701) (tbv 12) (tbv 16) (tbv 702) (tbv 706) (tbv 704) (tbv 17) (tbv 707)
          (weakHead (weakHead (weakHead (weakHead (weakHead hC12))))) (weakHead (weakHead assumeHead))
          (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (weakHead hR16) hS17
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hPS := normJ_predSucc (termBelow_consT (tbv 10) (tbv 11)) (tbv 12) (tbv 14) (tbv 16) (termBelow_succ (tbv 704)) (tbv 15) (tbv 17)
          (weakHead (weakHead (weakHead (weakHead (weakHead hCe)))))
          (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead (weakHead hR14)))) (weakHead hR16) (weakHead (weakHead (weakHead hS15))) hS17
        haveP hLe1 := leTransCtx (addLeAddL (.var 17) (leOfLt (leRefl (.succ (.var 704))))) hPS
        exact leTransCtx (leftLeAdd (.var 707) (.succ (.var 704)))
          (leRwL _ (eqSymm hRepEq) (leRwR _ (congrMulR _ (eqSymm (weakHead (weakHead (weakHead hNa))))) (mulLeMulL (.succ (.var 701)) hLe1)))
    · -- Clause 4: 0 = ω^(consO 10 11) ∧ ¬ IsSuccO (consO 10 11) ∧ 702 = ω^12 ∧ FundO (consO 10 11) 701 12
      let Δ1 := Form.and (.eq (.var 0) (omegaPowO (consO (.var 10) (.var 11))))
        (.and (.neg (IsSuccO (consO (.var 10) (.var 11))))
        (.and (.eq (.var 702) (omegaPowO (.var 12))) (FundO (consO (.var 10) (.var 11)) (.var 701) (.var 12)))) :: Δ0
      have hFr1 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (not_mem_freeVars_neg (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega)))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, omegaPowO, consO_vars, Term.vars] at hm; omega)
              (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hCe := andEL (isCNF_cons_inv (termBelow_consT (tbv 10) (tbv 11)) tb0
        (isCNF_congr (tbv 0) (termBelow_consT (termBelow_consT (tbv 10) (tbv 11)) tb0) (andEL assumeHead)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      haveP hC12 := fundO_isCNF (termBelow_consT (tbv 10) (tbv 11)) (tbv 701) (tbv 12) hCe (andER (andER (andER assumeHead)))
      refine exE_as 820 14 (rawCanonWorm_total (termBelow_consT (tbv 10) (tbv 11)) (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) hCe))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr1 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
      haveP hR14 : RawCanonWorm (consO (.var 10) (.var 11)) (.var 14) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW14 := rawCanonWorm_isWord (termBelow_consT (tbv 10) (tbv 11)) (tbv 14) (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) (weakHead hCe)) hR14
      let Δ2 := (RawCanonWorm (consO (.var 10) (.var 11)) (.var 820)).subst 820 (.var 14) :: Δ1
      have hFr2 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide, show (11 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 15 (sumSizeJ_total (tbv 14) (termBelow_succ (tbv 704)) hW14) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS15 : SumSizeJ (.var 14) (.succ (.var 704)) (.var 15) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ3 := (SumSizeJ (.var 14) (.succ (.var 704)) (.var 820)).subst 820 (.var 15) :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hNa := normJ_omegaPow_pos (termBelow_consT (tbv 10) (tbv 11)) (tbv 14) (tbv 703) (tbv 704) (tbv 15) (tbv 705)
        (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) (weakHead (weakHead hCe))) (consO_ne_zero (.var 10) (.var 11))
        (weakHead hR14)
        (rawCanonWorm_congr (to900v 0) (to900v 703) (to900 (termBelow_consT (termBelow_consT (tbv 10) (tbv 11)) tb0)) (to900v 703)
          (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        hS15 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      refine orE (em (.eq (.var 12) zeroO)) ?_ ?_
      · haveP hNb := normJ_cons0 tb0 (tbv 706) tb0 (tbv 704) (tbv 707) tb0 isRawE0_zero
          (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 (termBelow_consT tb0 tb0)) (to900v 706)
            (eqTrans (andEL (andER (andER (weakHead (weakHead (weakHead assumeHead)))))) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          rawCanonWorm_zero (sumSizeJ_nil (tbv 704)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hNe14 := rawCanonWorm_ne_zero (termBelow_consT (tbv 10) (tbv 11)) (tbv 14)
          (isCNF_to_raw (termBelow_consT (tbv 10) (tbv 11)) (weakHead (weakHead (weakHead hCe)))) (consO_ne_zero (.var 10) (.var 11)) (weakHead (weakHead hR14))
        haveP hGe := sumSizeJ_ge_succ_of_ne_nil (tbv 14) (termBelow_succ (tbv 704)) (tbv 15) (weakHead (weakHead hW14)) hNe14 (weakHead hS15)
        haveP hLeNa := leTransCtx (leOfLt (leRefl (.succ (.var 704)))) (leRwR _ (eqSymm (weakHead hNa)) hGe)
        exact leTransCtx (leRwL _ (eqSymm (eqTrans hNb (addZero _))) hLeNa) (le_mul_succ (.var 701) (.var 705))
      · let Δ4 := Form.neg (.eq (.var 12) zeroO) :: Δ3
        have hFr4 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr3 z hz)
        refine exE_as 820 16 (rawCanonWorm_total (tbv 12) (isCNF_to_raw (tbv 12) (weakHead (weakHead (weakHead hC12)))))
          (rawCanonWorm_boundIn _ _) (by decide) (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
          (hFr4 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hR16 : RawCanonWorm (.var 12) (.var 16) := by
          simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide] using assumeHead
        haveP hW16 := rawCanonWorm_isWord (tbv 12) (tbv 16) (isCNF_to_raw (tbv 12) (weakHead (weakHead (weakHead (weakHead hC12))))) hR16
        let Δ5 := (RawCanonWorm (.var 12) (.var 820)).subst 820 (.var 16) :: Δ4
        have hFr5 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
          freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (12 : Nat) ≠ 820 by decide]
                              exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine exE_as 820 17 (sumSizeJ_total (tbv 16) (termBelow_succ (tbv 704)) hW16) (sumSizeJ_boundIn _ _ _) (by decide)
          (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
          (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hS17 : SumSizeJ (.var 16) (.succ (.var 704)) (.var 17) := by
          simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
        haveP hNb := normJ_omegaPow_pos (tbv 12) (tbv 16) (tbv 706) (tbv 704) (tbv 17) (tbv 707)
          (isCNF_to_raw (tbv 12) (weakHead (weakHead (weakHead (weakHead (weakHead hC12)))))) (weakHead (weakHead assumeHead))
          (weakHead hR16)
          (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 (termBelow_consT (tbv 12) tb0)) (to900v 706)
            (andEL (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          hS17 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        haveP hIH0 := useIH1 hFB (allFreeBelow_of_only0 hF0)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (a := consO (.var 10) (.var 11)) (termBelow_consO (tbv7 10) (tbv7 11))
          (ltRwR (consO (.var 10) (.var 11)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (consO_head_lt (consO (.var 10) (.var 11)) zeroO))
        haveP hIH := hIHInst (termBelow_consO (tbv7 10) (tbv7 11)) (tbv 701) (tbv 12) (tbv 14) (termBelow_succ (tbv 704)) (tbv 15) (tbv 16) (tbv 17) hIH0
        haveP hLe := impE (impE (impE (impE (impE (impE hIH
          (weakHead (weakHead (weakHead (weakHead (weakHead hCe))))))
          (andER (andER (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (weakHead (weakHead (weakHead (weakHead hR14))))) (weakHead (weakHead (weakHead hS15))))
          (weakHead hR16)) hS17
        exact leRwR _ (congrMulR _ (eqSymm (weakHead (weakHead (weakHead hNa))))) (leRwL _ (eqSymm hNb) hLe)
    · -- Clause 5: 0 = consO 10 (consO 11 12) ∧ 702 = consO 10 13 ∧ FundO (consO 11 12) 701 13
      let Δ1 := Form.and (.eq (.var 0) (consO (.var 10) (consO (.var 11) (.var 12))))
        (.and (.eq (.var 702) (consO (.var 10) (.var 13))) (FundO (consO (.var 11) (.var 12)) (.var 701) (.var 13))) :: Δ0
      have hFr1 : ∀ z, (14 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
        freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, consO_vars, Term.vars] at hm; omega)
            (hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
          (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hC0 := isCNF_cons_inv (tbv 10) (termBelow_consT (tbv 11) (tbv 12))
        (isCNF_congr (tbv 0) (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12))) (andEL assumeHead)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      haveP hC13 := fundO_isCNF (termBelow_consT (tbv 11) (tbv 12)) (tbv 701) (tbv 13) (andER hC0) (andER (andER assumeHead))
      -- 14 = wt, 15 = nt, 16 = w13, 17 = n13
      refine exE_as 820 14 (rawCanonWorm_total (termBelow_consT (tbv 11) (tbv 12)) (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER hC0)))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr1 14 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) ?_
      haveP hR14 : RawCanonWorm (consO (.var 11) (.var 12)) (.var 14) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW14 := rawCanonWorm_isWord (termBelow_consT (tbv 11) (tbv 12)) (tbv 14) (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead hC0))) hR14
      let Δ2 := (RawCanonWorm (consO (.var 11) (.var 12)) (.var 820)).subst 820 (.var 14) :: Δ1
      have hFr2 : ∀ z, (15 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), consO_subst, Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide, show (12 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 15 (sumSizeJ_total (tbv 14) (tbv 704) hW14) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS15 : SumSizeJ (.var 14) (.var 704) (.var 15) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ3 := (SumSizeJ (.var 14) (.var 704) (.var 820)).subst 820 (.var 15) :: Δ2
      have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (14 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 16 (rawCanonWorm_total (tbv 13) (isCNF_to_raw (tbv 13) (weakHead (weakHead hC13))))
        (rawCanonWorm_boundIn _ _) (by decide) (hFr3 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
        (hFr3 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hR16 : RawCanonWorm (.var 13) (.var 16) := by
        simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide] using assumeHead
      haveP hW16 := rawCanonWorm_isWord (tbv 13) (tbv 16) (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead hC13)))) hR16
      let Δ4 := (RawCanonWorm (.var 13) (.var 820)).subst 820 (.var 16) :: Δ3
      have hFr4 : ∀ z, (17 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
        freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (13 : Nat) ≠ 820 by decide]
                            exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      refine exE_as 820 17 (sumSizeJ_total (tbv 16) (tbv 704) hW16) (sumSizeJ_boundIn _ _ _) (by decide)
        (hFr4 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr4 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
        (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
      haveP hS17 : SumSizeJ (.var 16) (.var 704) (.var 17) := by
        simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
      let Δ5 := (SumSizeJ (.var 16) (.var 704) (.var 820)).subst 820 (.var 17) :: Δ4
      have hFr5 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
        freshInCtx_cons (by simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (16 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide]
                            exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
      haveP hIH0 := useIH1 hFB (allFreeBelow_of_only0 hF0)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
        (a := consO (.var 11) (.var 12)) (termBelow_consO (tbv7 11) (tbv7 12))
        (ltRwR (consO (.var 11) (.var 12)) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_tail_lt (.var 10) (consO (.var 11) (.var 12))))
      haveP hIH := hIHInst (termBelow_consO (tbv7 11) (tbv7 12)) (tbv 701) (tbv 13) (tbv 14) (tbv 704) (tbv 15) (tbv 16) (tbv 17) hIH0
      haveP hTailLe : Form.le (.var 17) (.mul (.succ (.var 701)) (.var 15)) :=
        impE (impE (impE (impE (impE (impE hIH
          (andER (weakHead (weakHead (weakHead (weakHead hC0))))))
          (andER (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead hR14)))) (weakHead (weakHead hS15))) (weakHead hR16)) hS17
      refine orE (em (.eq (.var 10) zeroO)) ?_ ?_
      · haveP hNa := normJ_cons0 (termBelow_consT (tbv 11) (tbv 12)) (tbv 703) (tbv 14) (tbv 704) (tbv 705) (tbv 15)
          (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))
          (rawCanonWorm_congr (to900v 0) (to900v 703) (to900 (termBelow_consT tb0 (termBelow_consT (tbv 11) (tbv 12)))) (to900v 703)
            (eqTrans (andEL (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead hR14)))) (weakHead (weakHead (weakHead hS15)))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        haveP hNb := normJ_cons0 (tbv 13) (tbv 706) (tbv 16) (tbv 704) (tbv 707) (tbv 17)
          (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead (weakHead (weakHead hC13))))))
          (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 (termBelow_consT tb0 (tbv 13))) (to900v 706)
            (eqTrans (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (consO_congr assumeHead (eqRefl _))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead hR16)) (weakHead hS17)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact leRwR _ (congrMulR _ (eqSymm hNa)) (leRwL _ (eqSymm hNb) (mul_succ_le_of_le (a := .succ (.var 704)) (weakHead hTailLe)))
      · let Δ6 := Form.neg (.eq (.var 10) zeroO) :: Δ5
        have hFr6 : ∀ z, (18 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (hFr5 z hz)
        refine exE_as 820 18 (rawCanonWorm_total (tbv 10) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))
          (rawCanonWorm_boundIn _ _) (by decide) (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega)))
          (hFr6 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega))) (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hR18 : RawCanonWorm (.var 10) (.var 18) := by
          simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide] using assumeHead
        haveP hW18 := rawCanonWorm_isWord (tbv 10) (tbv 18) (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))) hR18
        let Δ7 := (RawCanonWorm (.var 10) (.var 820)).subst 820 (.var 18) :: Δ6
        have hFr7 : ∀ z, (19 ≤ z ∧ z ≤ 22) ∨ 800 ≤ z → FreshInCtx z Δ7 := fun z hz =>
          freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide]
                              exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr6 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
        refine exE_as 820 19 (sumSizeJ_total (tbv 18) (termBelow_succ (tbv 704)) hW18) (sumSizeJ_boundIn _ _ _) (by decide)
          (hFr7 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr7 19 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega)))
          (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hS19 : SumSizeJ (.var 18) (.succ (.var 704)) (.var 19) := by
          simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide, show (704 : Nat) ≠ 820 by decide] using assumeHead
        haveP hNa := normJ_cons_pos_pos (tbv 10) (termBelow_consT (tbv 11) (tbv 12)) (tbv 18) (tbv 14) (tbv 703) (tbv 704) (tbv 19) (tbv 15) (tbv 705)
          (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))))
          (isCNF_to_raw (termBelow_consT (tbv 11) (tbv 12)) (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0)))))))))
          (weakHead (weakHead assumeHead)) (consO_ne_zero (.var 11) (.var 12))
          (weakHead hR18) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hR14))))))
          (rawCanonWorm_congr (to900v 0) (to900v 703) (to900 (termBelow_consT (tbv 10) (termBelow_consT (tbv 11) (tbv 12)))) (to900v 703)
            (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) (eqRefl _)
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          hS19 (weakHead (weakHead (weakHead (weakHead (weakHead hS15)))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        refine orE (em (.eq (.var 13) zeroO)) ?_ ?_
        · haveP hNb := normJ_omegaPow_pos (tbv 10) (tbv 18) (tbv 706) (tbv 704) (tbv 19) (tbv 707)
            (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))))
            (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hR18))
            (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 (termBelow_consT (tbv 10) tb0)) (to900v 706)
              (eqTrans (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (consO_congr (eqRefl _) assumeHead))
              (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            (weakHead hS19) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          exact leTransCtx (leRwR _ (eqSymm (weakHead hNa)) (leRwL _ (eqSymm hNb) (leftLeAdd (.var 19) (.add (.succ (.var 704)) (.var 15)))))
            (le_mul_succ (.var 701) (.var 705))
        · haveP hNb := normJ_cons_pos_pos (tbv 10) (tbv 13) (tbv 18) (tbv 16) (tbv 706) (tbv 704) (tbv 19) (tbv 17) (tbv 707)
            (isCNF_to_raw (tbv 10) (andEL (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC0))))))))))
            (isCNF_to_raw (tbv 13) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hC13)))))))))
            (weakHead (weakHead (weakHead assumeHead))) assumeHead (weakHead (weakHead hR18))
            (weakHead (weakHead (weakHead (weakHead (weakHead hR16)))))
            (rawCanonWorm_congr (to900v 702) (to900v 706) (to900 (termBelow_consT (tbv 10) (tbv 13))) (to900v 706)
              (andEL (andER (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            (weakHead hS19) (weakHead (weakHead (weakHead (weakHead hS17))))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          haveP hLe := mul_succ_le_of_le (a := .add (.var 19) (.succ (.var 704))) (weakHead (weakHead (weakHead (weakHead hTailLe))))
          exact leRwR _ (congrMulR _ (eqTrans (addAssoc _ _ _) (eqSymm (weakHead hNa))))
            (leRwL _ (eqTrans (addAssoc _ _ _) (eqSymm hNb)) hLe)
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (allI 707 (freshInCtx_nil _) ?_)))))))
    have h0 := allE 0 (.var 700) F (safe_of_not_bound fun y hy hm => by
      simp only [Term.vars, List.mem_singleton] at hm; cases hm
      change 700 ∈ 701 :: 702 :: 703 :: 704 :: 705 :: 706 :: 707 :: boundVars (inner (.var 0) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)) at hy
      simp only [List.mem_cons] at hy; rcases hy with h | h | h | h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := hIB _ _ _ _ _ _ _ _ 700 h; omega) (ofDerives (Γ := []) hCl0)
    rw [hFSub (.var 700)] at h0
    exact allE_self 707 _ (allE_self 706 _ (allE_self 705 _ (allE_self 704 _ (allE_self 703 _ (allE_self 702 _ (allE_self 701 _ h0))))))
  have hI := inst_closed_fn8 (Γ := Γ) inner hIB hISub ha hx hb hwa hj hna hwb hnb hCl
  exact impE (impE (impE (impE (impE (impE hI hCa) hF) hRa) hSa) hRb) hSb

end Stair28ToHardy.WormMarkerPA

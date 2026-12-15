import PAKit.CNFPeel

/-!
# Exponential Bounds (`Pow2O`, `IterPow2O`), `haltsIn_mono`, and `peel_omega3`

Completes the Hardy-machine descent & peeling engine inside `BeeperPA.Spec.PA`:
1. `Pow2O n p` (`p = 2^n`) and `IterPow2O k x y` (`k`-fold `u ↦ 2^(u+1)` starting from `x`),
   including `pow2O_add_mul`, `pow2O_ge_quad`, and `iterPow2O_ge_double_exp` (`2^(2^(4*x)) ≤ IterPow2O k x b` for `x ≥ 2, k ≥ 3`).
2. `haltsIn_mono`: monotonic Hardy halting downward along `γ ≤ α` when `NormLeO γ x`.
3. `AppendO` + `HardyStepO` bridge lemmas (`appendO_zero_right`, `appendO_assoc`, `appendO_isSuccO`, `appendO_fundO`, `repeatOmegaO_succ_right`).
4. The 3-level peeling tower (`peel_one`, `peel_nat`, `peel_omega`, `peel_omega_rep`, `peel_omega2`, `peel_omega2_rep`, `peel_omega3`).
-/
namespace PAKit.Peel

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel

set_option autoImplicit false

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

private theorem valid_term_add {bound : List Nat} {a b : Term}
    (ha : ∀ z ∈ a.vars, z = hornV ∨ z ∈ bound) (hb : ∀ z ∈ b.vars, z = hornV ∨ z ∈ bound) :
    ∀ z ∈ (Term.add a b).vars, z = hornV ∨ z ∈ bound := fun z hz => by
  simp only [Term.vars, List.mem_append] at hz
  rcases hz with h | h; exact ha z h; exact hb z h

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

/-! ## 1. `Pow2O` and `IterPow2O` -/

/-- `Pow2O n p`: `p = 2^n`. -/
def pow2Body : HornBody :=
  .or (.pure (.eq (.var hornV) (pairT .zero (.succ .zero))))
      (.ex hv0 (.ex hv1
        (.and (.pure (.eq (.var hornV) (pairT (.succ (.var hv0)) (.add (.var hv1) (.var hv1)))))
              (.req (pairT (.var hv0) (.var hv1))))))

theorem pow2Body_valid : pow2Body.Valid [] := by
  refine ⟨valid_pure_eq (valid_term_var (Or.inl rfl)) (valid_term_pair valid_term_zero (valid_term_succ valid_term_zero)), ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair (valid_term_succ (valid_term_var (Or.inr (by simp))))
        (valid_term_add (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))),
    valid_term_pair (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def Pow2O (n p : Term) : Form := hornDerivable pow2Body (pairT n p)

theorem pow2O_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (n p s : Term) :
    (Pow2O n p).subst x s = Pow2O (n.subst x s) (p.subst x s) := by
  rw [Pow2O, hornDerivable_subst pow2Body_valid _ hx s, Code.pairT_subst]; rfl

theorem pow2O_boundIn (n p : Term) : AllBoundIn 800 906 (Pow2O n p) :=
  hornDerivable_boundIn pow2Body_valid _

theorem pow2_eval_subst (t : Term) :
    (pow2Body.eval (hornDerivable pow2Body)).subst hornV t =
      .or (.eq t (pairT .zero (.succ .zero)))
          (.ex hv0 (.ex hv1
            (.and (.eq t (pairT (.succ (.var hv0)) (.add (.var hv1) (.var hv1))))
                  (Pow2O (.var hv0) (.var hv1))))) := by
  simp only [pow2Body, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    Form.subst, Code.pairT_subst, Term.subst, ↓reduceIte,
    show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega]
  rfl

theorem pow2O_congr {Γ : List Form} {n1 p1 n2 p2 : Term}
    (hn1 : TermBelow 800 n1) (hp1 : TermBelow 800 p1) (hn2 : TermBelow 800 n2) (hp2 : TermBelow 800 p2)
    (hn : Prov Γ (.eq n1 n2)) (hp : Prov Γ (.eq p1 p2)) (h : Prov Γ (Pow2O n1 p1)) :
    Prov Γ (Pow2O n2 p2) :=
  hornDerivable_congr pow2Body_valid (termBelow_pairT hn1 hp1) (termBelow_pairT hn2 hp2) (pair_congr hn hp) h

theorem pow2O_zero {Γ : List Form} : Prov Γ (Pow2O .zero (.succ .zero)) := by
  refine horn_intro pow2Body_valid (termBelow_pairT (termBelow_zero 800) (termBelow_succ (termBelow_zero 800))) ?_
  rw [pow2_eval_subst]; exact orIL (eqRefl _)

theorem pow2O_succ {Γ : List Form} {n p : Term} (hn : TermBelow 800 n) (hp : TermBelow 800 p)
    (h : Prov Γ (Pow2O n p)) : Prov Γ (Pow2O (.succ n) (.add p p)) := by
  refine horn_intro pow2Body_valid (termBelow_pairT (termBelow_succ hn) (termBelow_add hp hp)) ?_
  rw [pow2_eval_subst]; refine orIR ?_
  have hB : ∀ a b, AllBoundIn 800 906 (.and (.eq (pairT (.succ n) (.add p p)) (pairT (.succ a) (.add b b))) (Pow2O a b)) :=
    fun _ _ => allBoundIn_and (allBoundIn_eq _ _ _ _) (pow2O_boundIn _ _)
  refine exI hv0 n _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB _ _)) hn) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, Form.subst, Code.pairT_subst,
    pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
    term_subst_of_not_free n hv0 _ (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free p hv0 _ (termBelow_not_mem hp (by omega))]
  refine exI hv1 p _ (safe_of_boundIn_below (hB _ _) hp) ?_
  simp only [form_subst_and, Form.subst, Code.pairT_subst, pow2O_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    term_subst_of_not_free n hv1 _ (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free p hv1 _ (termBelow_not_mem hp (by omega))]
  exact andI (eqRefl _) h

theorem pow2O_cases {Γ : List Form} {n p : Term} {q : Form} (v1 v2 : Nat)
    (hn : TermBelow 800 n) (hp : TermBelow 800 p) (hv1Lt : v1 < 800) (hv2Lt : v2 < 800) (hvne : v1 ≠ v2)
    (hΓLow : ∀ y, 800 ≤ y → FreshInCtx y Γ) (hqLow : AllFreeBelow 800 q)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars)
    (hv1n : v1 ∉ n.vars) (hv2n : v2 ∉ n.vars) (hv1p : v1 ∉ p.vars) (hv2p : v2 ∉ p.vars)
    (h : Prov Γ (Pow2O n p))
    (hZero : Prov (.and (.eq n .zero) (.eq p (.succ .zero)) :: Γ) q)
    (hSucc : Prov (.and (.eq n (.succ (.var v1))) (.and (.eq p (.add (.var v2) (.var v2))) (Pow2O (.var v1) (.var v2))) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim pow2Body_valid (termBelow_pairT hn hp) h
  rw [pow2_eval_subst] at he
  refine orE he ?_ ?_
  · exact cut (pair_inj assumeHead) (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hZero)
  · have hPnf : ∀ v, v < 800 → v ∉ n.vars → v ∉ p.vars →
        v ∉ (Form.and (.eq (pairT n p) (pairT (.succ (.var hv0)) (.add (.var hv1) (.var hv1)))) (Pow2O (.var hv0) (.var hv1))).freeVars :=
      fun v hv hn' hp' => not_mem_freeVars_and
        (by simp [Form.freeVars, pairT_vars, Term.vars]; exact ⟨⟨hn', hp'⟩, by omega, by omega⟩)
        (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
    refine exE2_as hv0 hv1 v1 v2 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (pow2O_boundIn _ _)) hv1Lt hv2Lt hvne
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hΓLow hv0 (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hΓLow hv1 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v1 hv1Lt hv1n hv1p))))) hv1Γ)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hPnf v2 hv2Lt hv2n hv2p))))) hv2Γ)
      hv1q hv2q (hPnf v1 hv1Lt hv1n hv1p) (hPnf v2 hv2Lt hv2n hv2p) ?_
    simp only [form_subst_and, Form.subst, Code.pairT_subst,
      pow2O_subst (x := hv0) (Or.inl (by omega)), pow2O_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free n hv0 _ (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free n hv1 _ (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free p hv0 _ (termBelow_not_mem hp (by omega)),
      term_subst_of_not_free p hv1 _ (termBelow_not_mem hp (by omega))]
    haveP hpj := pair_inj (andEL assumeHead)
    exact cut (andI (andEL hpj) (andI (andER hpj) (andER assumeHead)))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hSucc)

theorem pow2O_total_closed : Derives (.all 0 (.ex hv0 (Pow2O (.var 0) (.var hv0)))) := by
  let P := Form.ex hv0 (Pow2O (.var 0) (.var hv0))
  refine indOn 0 P (freshInCtx_nil _) ?_ ?_
  · simp only [P, form_subst_ex_ne (show hv0 ≠ 0 by omega), pow2O_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega]
    refine exI hv0 (.succ .zero) _ (safe_of_boundIn_below (pow2O_boundIn _ _) (termBelow_succ (termBelow_zero 800))) ?_
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte]
    exact pow2O_zero
  · simp only [P, form_subst_ex_ne (show hv0 ≠ 0 by omega), pow2O_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega]
    have hQnf : ∀ v, 1 ≤ v → v ≠ hv0 → v ∉ (Form.ex hv0 (Pow2O (.succ (.var 0)) (.var hv0))).freeVars := fun v hv hne =>
      not_mem_freeVars_ex (Or.inr (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)))
    refine exE_as hv0 10 assumeHead (pow2O_boundIn _ _) (by omega)
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_nil _)) (not_mem_freeVars_ex_self _ _)
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])))) (freshInCtx_nil _))
      (hQnf 10 (by omega) (by omega))
      (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])) ?_
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    refine exI hv0 (.add (.var 10) (.var 10)) _
      (safe_of_boundIn_below (pow2O_boundIn _ _) (termBelow_add (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 10) (by omega)))) ?_
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
    exact pow2O_succ (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) assumeHead

theorem pow2O_total {Γ : List Form} {n : Term} (hn : TermBelow 800 n) :
    Prov Γ (.ex hv0 (Pow2O n (.var hv0))) := by
  have hi := inst0 (Γ := Γ) pow2O_total_closed (allBoundIn_ex (by omega) (by omega) (pow2O_boundIn _ _)) hn
  simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), pow2O_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ 0 by omega] at hi
  exact hi

theorem pow2O_unique_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (Pow2O (.var 0) (.var 1)) (.imp (Pow2O (.var 0) (.var 2)) (.eq (.var 1) (.var 2))))))) := by
  let P := Form.all 700 (.all 701 (.imp (Pow2O (.var 0) (.var 700)) (.imp (Pow2O (.var 0) (.var 701)) (.eq (.var 700) (.var 701)))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [Pow2O .zero (.var 701), Pow2O .zero (.var 700)], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he; exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by simp [Form.freeVars, Term.vars]; omega
      refine pow2O_cases 10 11 (termBelow_zero 800) (termBelow_var (x := 700) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) ?_ (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
      have hCtx2 : ∀ f ∈ [Form.and (.eq .zero .zero) (.eq (.var 700) (.succ .zero)), Pow2O .zero (.var 701), Pow2O .zero (.var 700)],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]; omega)
        · exact hCtx f h1 v hv
      refine pow2O_cases 12 13 (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow (fun f hf => hCtx2 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx2 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead)
        (eqTrans (andER (weakHead assumeHead)) (eqSymm (andER assumeHead)))
        (botE (negE (succNeZero (.var 12)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _)) (impI (impI ?_)))
      have hCtx : ∀ f ∈ [Pow2O (.succ (.var 0)) (.var 701), Pow2O (.succ (.var 0)) (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
              (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
              (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                (by simp [Form.freeVars, Term.vars]; omega))))))
      have hQlow : AllFreeBelow 800 (.eq (.var 700) (.var 701)) := allFreeBelow_eq (termBelow_var (by omega)) (termBelow_var (by omega))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.eq (.var 700) (.var 701)).freeVars := fun v hv => by simp [Form.freeVars, Term.vars]; omega
      refine pow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 700) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      have hCtx2 : ∀ f ∈ [Form.and (.eq (.succ (.var 0)) (.succ (.var 10))) (.and (.eq (.var 700) (.add (.var 11) (.var 11))) (Pow2O (.var 10) (.var 11))),
          Pow2O (.succ (.var 0)) (.var 701), Pow2O (.succ (.var 0)) (.var 700), P],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
              (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine pow2O_cases 12 13 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 701) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow (fun f hf => hCtx2 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx2 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hP11 := pow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
        (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hP13 := pow2O_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 13) (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hI1 := allE 700 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
        (termBelow_var (x := 11) (by omega))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hI1
      haveP hI2 := allE 701 (.var 13) _ (safe_of_boundIn_below
        (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_eq _ _ _ _)))
        (termBelow_var (x := 13) (by omega))) hI1
      simp only [Form.subst, pow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega] at hI2
      haveP hEq := impE (impE hI2 hP11) hP13
      exact eqTrans (andEL (andER (weakHead assumeHead))) (eqTrans (congrAdd hEq hEq) (eqSymm (andEL (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_eq _ _ _ _)))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, pow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem pow2O_unique {Γ : List Form} {n p1 p2 : Term}
    (hn : TermBelow 800 n) (hp1 : TermBelow 800 p1) (hp2 : TermBelow 800 p2)
    (h1 : Prov Γ (Pow2O n p1)) (h2 : Prov Γ (Pow2O n p2)) : Prov Γ (.eq p1 p2) := by
  have hi := inst012 (Γ := Γ) pow2O_unique_closed
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_eq _ _ _ _))) hn hp1 hp2
  simp only [Form.subst,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)), pow2O_subst (x := 2) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)), pow2O_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free n 907 _ (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 908 _ (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free p1 908 _ (termBelow_not_mem hp1 (by omega))] at hi
  exact impE (impE hi h1) h2

theorem pow2O_pos_gt_closed :
    Derives (.all 0 (.all 1 (.imp (Pow2O (.var 0) (.var 1)) (.and (.le (.succ .zero) (.var 1)) (.lt (.var 0) (.var 1)))))) := by
  let P := Form.all 700 (.imp (Pow2O (.var 0) (.var 700)) (.and (.le (.succ .zero) (.var 700)) (.lt (.var 0) (.var 700))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, form_subst_and, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      haveP hEq := pow2O_unique (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)) (termBelow_var (x := 700) (by omega)) pow2O_zero assumeHead
      exact andI (leRwR (.succ .zero) hEq (leRefl _)) (ltRwR .zero hEq (zeroLtSucc .zero))
    · simp only [P, Form.subst, form_subst_and, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ f ∈ [Pow2O (.succ (.var 0)) (.var 700), P], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
            (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega) (by simp [Form.freeVars, Term.vars]; omega))))
      have hQlow : AllFreeBelow 800 (.and (.le (.succ .zero) (.var 700)) (.lt (.succ (.var 0)) (.var 700))) :=
        allFreeBelow_and (allFreeBelow_lt (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_var (by omega))))
          (allFreeBelow_lt (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.and (.le (.succ .zero) (.var 700)) (.lt (.succ (.var 0)) (.var 700))).freeVars :=
        fun v hv => not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega) (by simp [Form.freeVars, Term.vars]; omega)
      refine pow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 700) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hP11 := pow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := allE 700 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
        (termBelow_var (x := 11) (by omega))) (weakHead (weakHead assumeHead))
      simp only [Form.subst, form_subst_and, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 700 by omega] at hIH
      haveP hSub := impE hIH hP11
      haveP hPos : .le (.succ .zero) (.add (.var 11) (.var 11)) :=
        leTransCtx (andEL hSub) (leftLeAdd (.var 11) (.var 11))
      haveP hLt1 : .lt (.succ (.var 0)) (.add (.var 11) (.var 11)) := by
        haveP hS : .le (.succ (.var 0)) (.var 11) := succLeOfLt (andER hSub)
        haveP hAdd1 : .lt (.var 11) (.add (.var 11) (.var 11)) :=
          ltLeTransCtx
            (ltRwR (.var 11) (eqSymm (addSucc (.var 11) .zero))
              (ltRwR (.var 11) (congrSucc (eqSymm (addZero (.var 11)))) (ltSuccSelf (.var 11))))
            (addLeAddL (.var 11) (andEL hSub))
        exact leLtTransCtx hS hAdd1
      exact andI (leRwR (.succ .zero) (eqSymm (andEL (andER assumeHead))) hPos)
        (ltRwR (.succ (.var 0)) (eqSymm (andEL (andER assumeHead))) hLt1)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_and, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem pow2O_pos {Γ : List Form} {n p : Term} (hn : TermBelow 800 n) (hp : TermBelow 800 p)
    (h : Prov Γ (Pow2O n p)) : Prov Γ (.le (.succ .zero) p) := by
  have hi := inst01 (Γ := Γ) pow2O_pos_gt_closed
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) hn hp
  simp only [Form.subst, form_subst_and, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free n 907 _ (termBelow_not_mem hn (by omega))] at hi
  exact andEL (impE hi h)

theorem pow2O_gt {Γ : List Form} {n p : Term} (hn : TermBelow 800 n) (hp : TermBelow 800 p)
    (h : Prov Γ (Pow2O n p)) : Prov Γ (.lt n p) := by
  have hi := inst01 (Γ := Γ) pow2O_pos_gt_closed
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) hn hp
  simp only [Form.subst, form_subst_and, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free n 907 _ (termBelow_not_mem hn (by omega))] at hi
  exact andER (impE hi h)

theorem pow2O_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.le (.var 1) (.var 0)) (.imp (Pow2O (.var 1) (.var 2))
      (.imp (Pow2O (.var 0) (.var 3)) (.le (.var 2) (.var 3))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.imp (.le (.var 700) (.var 0))
    (.imp (Pow2O (.var 700) (.var 701)) (.imp (Pow2O (.var 0) (.var 702)) (.le (.var 701) (.var 702)))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI (impI ?_)))))
      haveP h0 := leAntisym (weakHead (weakHead assumeHead)) (zeroLe (.var 700))
      haveP hEq := pow2O_unique (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
        (pow2O_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
          (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) h0 (eqRefl _) (weakHead assumeHead)) assumeHead
      exact leOfEq hEq
    · simp only [P, Form.subst, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_nil _))
          (impI (impI (impI ?_)))))
      refine leOrGt (.var 700) (.var 0) ?_ ?_
      · -- 700 ≤ 0: unpack Pow2O (S 0) 702 -> 702 = 11 + 11 with Pow2O 0 11, IH gives 701 ≤ 11 ≤ 11 + 11
        have hCtx : ∀ f ∈ [Form.le (.var 700) (.var 0), Pow2O (.succ (.var 0)) (.var 702),
            Pow2O (.var 700) (.var 701), .le (.var 700) (.succ (.var 0)), P],
            ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.le, Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
              · rcases List.mem_cons.mp h3 with rfl | h4
                · simp [Form.le, Form.freeVars, Term.vars]; omega
                · have he := List.mem_singleton.mp h4; subst he
                  exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
                    (not_mem_freeVars_imp (by simp [Form.le, Form.freeVars, Term.vars]; omega)
                      (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                        (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                          (by simp [Form.le, Form.freeVars, Term.vars]; omega)))))))))
        have hQlow : AllFreeBelow 800 (.le (.var 701) (.var 702)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
        have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.var 701) (.var 702)).freeVars := fun v hv => by simp [Form.le, Form.freeVars, Term.vars]; omega
        refine pow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 702) (by omega)) (by omega) (by omega) (by omega)
          (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
          (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
        haveP hP11 := pow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
          (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
        haveP hIH := allE 702 (.var 11) _ (safe_of_boundIn_below
          (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))
          (termBelow_var (x := 11) (by omega))) (allE_self 701 _ (allE_self 700 _ (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        simp only [Form.subst, pow2O_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (0 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hIH
        haveP hLe11 := impE (impE (impE hIH (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hP11
        exact leRwR (.var 701) (eqSymm (andEL (andER assumeHead))) (leTransCtx hLe11 (leftLeAdd (.var 11) (.var 11)))
      · -- 0 < 700 ≤ S 0 -> 700 = S 0
        haveP hEqN := leAntisym (weakHead (weakHead (weakHead assumeHead))) (succLeOfLt assumeHead)
        exact leOfEq (pow2O_unique (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
          (pow2O_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
            (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 701) (by omega))
            hEqN (eqRefl _) (weakHead (weakHead assumeHead))) (weakHead assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, pow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, pow2O_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem pow2O_mono {Γ : List Form} {n1 n2 p1 p2 : Term}
    (hn1 : TermBelow 800 n1) (hn2 : TermBelow 800 n2) (hp1 : TermBelow 800 p1) (hp2 : TermBelow 800 p2)
    (hle : Prov Γ (.le n1 n2)) (h1 : Prov Γ (Pow2O n1 p1)) (h2 : Prov Γ (Pow2O n2 p2)) :
    Prov Γ (.le p1 p2) := by
  have hi := inst0123 (Γ := Γ) pow2O_mono_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))
    hn2 hn1 hp1 hp2
  simp only [Form.subst, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 2) (Or.inl (by omega)), pow2O_subst (x := 3) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    pow2O_subst (x := 908) (Or.inr (by omega)), pow2O_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free n2 907 _ (termBelow_not_mem hn2 (by omega)),
    term_subst_of_not_free n2 908 _ (termBelow_not_mem hn2 (by omega)),
    term_subst_of_not_free n2 909 _ (termBelow_not_mem hn2 (by omega)),
    term_subst_of_not_free n1 908 _ (termBelow_not_mem hn1 (by omega)),
    term_subst_of_not_free n1 909 _ (termBelow_not_mem hn1 (by omega)),
    term_subst_of_not_free p1 909 _ (termBelow_not_mem hp1 (by omega))] at hi
  exact impE (impE (impE hi hle) h1) h2

theorem pow2O_add_mul_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (Pow2O (.var 1) (.var 2)) (.imp (Pow2O (.var 0) (.var 3))
      (Pow2O (.add (.var 1) (.var 0)) (.mul (.var 2) (.var 3))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.imp (Pow2O (.var 700) (.var 701))
    (.imp (Pow2O (.var 0) (.var 702)) (Pow2O (.add (.var 700) (.var 0)) (.mul (.var 701) (.var 702)))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI ?_))))
      haveP hEq := pow2O_unique (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)) (termBelow_var (x := 702) (by omega)) pow2O_zero assumeHead
      haveP hMul1 : .eq (.mul (.var 701) (.var 702)) (.var 701) :=
        eqTrans (congrMulR (.var 701) (eqSymm hEq)) (eqTrans (mulSucc (.var 701) .zero) (eqTrans (congrAddL (.var 701) (mulZero (.var 701))) (zeroAdd (.var 701))))
      exact pow2O_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
        (termBelow_add (termBelow_var (x := 700) (by omega)) (termBelow_zero 800))
        (termBelow_mul (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)))
        (eqSymm (addZero (.var 700))) (eqSymm hMul1) (weakHead assumeHead)
    · simp only [P, Form.subst, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_nil _))
          (impI (impI ?_))))
      have hCtx : ∀ f ∈ [Pow2O (.succ (.var 0)) (.var 702), Pow2O (.var 700) (.var 701), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
              (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                  (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)))))))))
      have hQlow : AllFreeBelow 800 (Pow2O (.add (.var 700) (.succ (.var 0))) (.mul (.var 701) (.var 702))) :=
        allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_add (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
          (termBelow_mul (termBelow_var (by omega)) (termBelow_var (by omega))))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Pow2O (.add (.var 700) (.succ (.var 0))) (.mul (.var 701) (.var 702))).freeVars :=
        fun v hv => hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
      refine pow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 702) (by omega)) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hP11 := pow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := allE 702 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (pow2O_boundIn _ _)))
        (termBelow_var (x := 11) (by omega))) (allE_self 701 _ (allE_self 700 _ (weakHead (weakHead (weakHead assumeHead)))))
      simp only [Form.subst, pow2O_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hIH
      haveP hPrev := impE (impE hIH (weakHead (weakHead assumeHead))) hP11
      haveP hEqMul : .eq (.add (.mul (.var 701) (.var 11)) (.mul (.var 701) (.var 11))) (.mul (.var 701) (.var 702)) :=
        eqTrans (eqSymm (mulAddL (.var 701) (.var 11) (.var 11))) (congrMulR (.var 701) (eqSymm (andEL (andER assumeHead))))
      exact pow2O_congr (termBelow_succ (termBelow_add (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega))))
        (termBelow_add (termBelow_mul (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 11) (by omega)))
          (termBelow_mul (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 11) (by omega))))
        (termBelow_add (termBelow_var (x := 700) (by omega)) (termBelow_succ (termBelow_var (x := 0) (by omega))))
        (termBelow_mul (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)))
        (eqSymm (addSucc (.var 700) (.var 0))) hEqMul
        (pow2O_succ (termBelow_add (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega)))
          (termBelow_mul (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 11) (by omega))) hPrev)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (pow2O_boundIn _ _))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (pow2O_boundIn _ _)))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, pow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (pow2O_boundIn _ _)))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, pow2O_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem pow2O_add_mul {Γ : List Form} {a b pa pb : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hpa : TermBelow 800 pa) (hpb : TermBelow 800 pb)
    (h1 : Prov Γ (Pow2O a pa)) (h2 : Prov Γ (Pow2O b pb)) :
    Prov Γ (Pow2O (.add a b) (.mul pa pb)) := by
  have hi := inst0123 (Γ := Γ) pow2O_add_mul_closed
    (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (pow2O_boundIn _ _)))
    hb ha hpa hpb
  simp only [Form.subst,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 2) (Or.inl (by omega)), pow2O_subst (x := 3) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    pow2O_subst (x := 908) (Or.inr (by omega)), pow2O_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free b 907 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free pa 909 _ (termBelow_not_mem hpa (by omega))] at hi
  exact impE (impE hi h1) h2

/-- `2 ≤ x → Pow2O (S x) p → 4 * x ≤ p`. -/
theorem pow2O_ge_quad_closed :
    Derives (.all 0 (.all 1 (.imp (.le (.succ (.succ .zero)) (.var 0)) (.imp (Pow2O (.succ (.var 0)) (.var 1))
      (.le (.mul (.succ (.succ (.succ (.succ .zero)))) (.var 0)) (.var 1)))))) := by
  let fourT : Term := .succ (.succ (.succ (.succ .zero)))
  let P := Form.all 700 (.imp (.le (.succ (.succ .zero)) (.var 0)) (.imp (Pow2O (.succ (.var 0)) (.var 700))
    (.le (.mul fourT (.var 0)) (.var 700))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (impI (impI ?_))
      exact botE (negE (ltZeroCtx .zero) (ltTransCtx (zeroLtSucc .zero) (ltOfSuccLe (weakHead assumeHead))))
    · simp only [P, Form.subst, subst_le, pow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI (impI ?_))
      refine leOrGt (.succ (.succ .zero)) (.var 0) ?_ ?_
      · -- 2 ≤ var 0: unpack Pow2O (S (S 0)) 700 -> 700 = 11 + 11 with Pow2O (S 0) 11
        have hCtx : ∀ f ∈ [Form.le (.succ (.succ .zero)) (.var 0), Pow2O (.succ (.succ (.var 0))) (.var 700),
            .le (.succ (.succ .zero)) (.succ (.var 0)), P],
            ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.le, Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · simp [Form.le, Form.freeVars, Term.vars]; omega
              · have he := List.mem_singleton.mp h3; subst he
                exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (by simp [Form.le, Form.freeVars, Term.vars]; omega)
                  (not_mem_freeVars_imp (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
                    (by simp [Form.le, Form.freeVars, Term.vars, fourT]; omega))))
        have hQlow : AllFreeBelow 800 (.le (.mul fourT (.succ (.var 0))) (.var 700)) :=
          allFreeBelow_lt (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 800)))))
            (termBelow_succ (termBelow_var (by omega)))) (termBelow_succ (termBelow_var (by omega)))
        have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.mul fourT (.succ (.var 0))) (.var 700)).freeVars :=
          fun v hv => by simp [Form.le, Form.freeVars, Term.vars, fourT]; omega
        refine pow2O_cases 10 11 (termBelow_succ (termBelow_succ (termBelow_var (x := 0) (by omega))))
          (termBelow_var (x := 700) (by omega)) (by omega) (by omega) (by omega)
          (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
          (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega))) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          (weakHead assumeHead) (botE (negE (succNeZero (.succ (.var 0))) (andEL assumeHead))) ?_
        haveP hP11 := pow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
          (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 11) (by omega))
          (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
        haveP hIH := allE 700 (.var 11) _ (safe_of_boundIn_below
          (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
          (termBelow_var (x := 11) (by omega))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
        simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
          show (0 : Nat) ≠ 700 by omega] at hIH
        haveP hLe11 := impE (impE hIH (weakHead assumeHead)) hP11
        haveP hFourLe : .le fourT (.mul fourT (.var 0)) :=
          leRwL (.mul fourT (.var 0))
            (eqTrans (mulSucc fourT .zero) (eqTrans (congrAddL fourT (mulZero fourT)) (zeroAdd fourT)))
            (mulLeMulL fourT (leTransCtx (leOfLt (ltSuccSelf (.succ .zero))) (weakHead assumeHead)))
        haveP hStep : .le (.add (.mul fourT (.var 0)) fourT) (.add (.var 11) (.var 11)) :=
          leTransCtx (addLeAddL (.mul fourT (.var 0)) (leTransCtx hFourLe hLe11)) (addLeAddR (.var 11) hLe11)
        exact leRwR (.mul fourT (.succ (.var 0))) (eqSymm (andEL (andER assumeHead)))
          (leRwL (.add (.var 11) (.var 11)) (eqSymm (mulSucc fourT (.var 0))) hStep)
      · -- var 0 < 2 and 2 ≤ S (var 0) -> var 0 = 1, S (var 0) = 2, 4 * 2 = 8 = 2^3
        haveP hLe1 : .le (.var 0) (.succ .zero) := assumeHead
        haveP hGe1 : .le (.succ .zero) (.var 0) := succLtCancel (weakHead (weakHead assumeHead))
        haveP hEq1 : .eq (.var 0) (.succ .zero) := leAntisym hLe1 hGe1
        haveP hPow3 : Pow2O (.succ (.succ (.succ .zero))) (.add (.add (.add (.succ .zero) (.succ .zero)) (.add (.succ .zero) (.succ .zero)))
            (.add (.add (.succ .zero) (.succ .zero)) (.add (.succ .zero) (.succ .zero)))) :=
          pow2O_succ (termBelow_succ (termBelow_succ (termBelow_zero 800)))
            (termBelow_add (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800)))
              (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800))))
            (pow2O_succ (termBelow_succ (termBelow_zero 800))
              (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800)))
              (pow2O_succ (termBelow_zero 800) (termBelow_succ (termBelow_zero 800)) pow2O_zero))
        haveP h700 := pow2O_unique (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 800))))
          (termBelow_add (termBelow_add (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800)))
            (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800))))
            (termBelow_add (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800)))
              (termBelow_add (termBelow_succ (termBelow_zero 800)) (termBelow_succ (termBelow_zero 800)))))
          (termBelow_var (x := 700) (by omega)) hPow3
          (pow2O_congr (termBelow_succ (termBelow_succ (termBelow_var (x := 0) (by omega)))) (termBelow_var (x := 700) (by omega))
            (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 800)))) (termBelow_var (x := 700) (by omega))
            (congrSucc (congrSucc hEq1)) (eqRefl _) (weakHead assumeHead))
        haveP hTwo : .eq (.add (.succ .zero) (.succ .zero)) (.succ (.succ .zero)) :=
          eqTrans (addSucc (.succ .zero) .zero) (congrSucc (addZero (.succ .zero)))
        haveP hFour : .eq (.add (.add (.succ .zero) (.succ .zero)) (.add (.succ .zero) (.succ .zero))) fourT :=
          eqTrans (congrAdd hTwo hTwo)
            (eqTrans (addSucc (.succ (.succ .zero)) (.succ .zero))
              (congrSucc (eqTrans (addSucc (.succ (.succ .zero)) .zero) (congrSucc (addZero (.succ (.succ .zero)))))))
        haveP hMul2 : .eq (.mul fourT (.succ (.var 0))) (.add fourT fourT) :=
          eqTrans (congrMulR fourT (congrSucc hEq1))
            (eqTrans (mulSucc fourT (.succ .zero))
              (congrAddL fourT (eqTrans (mulSucc fourT .zero) (eqTrans (congrAddL fourT (mulZero fourT)) (zeroAdd fourT)))))
        exact leOfEq (eqTrans hMul2 (eqTrans (eqSymm (congrAdd hFour hFour)) h700))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, pow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem pow2O_ge_quad {Γ : List Form} {x p : Term} (hx : TermBelow 800 x) (hp : TermBelow 800 p)
    (h2x : Prov Γ (.le (.succ (.succ .zero)) x)) (hp2 : Prov Γ (Pow2O (.succ x) p)) :
    Prov Γ (.le (.mul (.succ (.succ (.succ (.succ .zero)))) x) p) := by
  have hi := inst01 (Γ := Γ) pow2O_ge_quad_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) hx hp
  simp only [Form.subst, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free x 907 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE hi h2x) hp2

/-- `IterPow2O k x y`: `k`-fold iteration of `u ↦ 2^(u+1)` starting from `x`. -/
def iterPow2Body : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (pair3T .zero (.var hv0) (.var hv0)))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (pair3T (.succ (.var hv0)) (.var hv1) (.var hv2))))
        (.and (.pure (Pow2O (.succ (.var hv1)) (.var hv3)))
              (.req (pair3T (.var hv0) (.var hv3) (.var hv2)))))))))

theorem iterPow2Body_valid : iterPow2Body.Valid [] := by
  refine ⟨⟨by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 valid_term_zero (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))))⟩, ?_⟩
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp, by omega, by omega, by simp,
    valid_pure_eq (valid_term_var (Or.inl rfl))
      (valid_term_pair3 (valid_term_succ (valid_term_var (Or.inr (by simp))))
        (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))),
    valid_pure_horn pow2Body_valid
      (valid_term_pair (valid_term_succ (valid_term_var (Or.inr (by simp)))) (valid_term_var (Or.inr (by simp)))),
    valid_term_pair3 (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp))) (valid_term_var (Or.inr (by simp)))⟩

def IterPow2O (k x y : Term) : Form := hornDerivable iterPow2Body (pair3T k x y)

theorem iterPow2O_subst {x : Nat} (hx : x < 900 ∨ 906 ≤ x) (k a b s : Term) :
    (IterPow2O k a b).subst x s = IterPow2O (k.subst x s) (a.subst x s) (b.subst x s) := by
  rw [IterPow2O, hornDerivable_subst iterPow2Body_valid _ hx s, pair3T_subst]; rfl

theorem iterPow2O_boundIn (k a b : Term) : AllBoundIn 800 906 (IterPow2O k a b) :=
  hornDerivable_boundIn iterPow2Body_valid _

theorem iterPow2_eval_subst (t : Term) :
    (iterPow2Body.eval (hornDerivable iterPow2Body)).subst hornV t =
      .or (.ex hv0 (.eq t (pair3T .zero (.var hv0) (.var hv0))))
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.eq t (pair3T (.succ (.var hv0)) (.var hv1) (.var hv2)))
            (.and (Pow2O (.succ (.var hv1)) (.var hv3))
                  (IterPow2O (.var hv0) (.var hv3) (.var hv2)))))))) := by
  simp only [iterPow2Body, HornBody.eval, form_subst_or, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ hornV by omega), form_subst_ex_ne (show hv1 ≠ hornV by omega),
    form_subst_ex_ne (show hv2 ≠ hornV by omega), form_subst_ex_ne (show hv3 ≠ hornV by omega),
    Form.subst, pair3T_subst, pow2O_subst (x := hornV) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv0 ≠ hornV by omega, show hv1 ≠ hornV by omega,
    show hv2 ≠ hornV by omega, show hv3 ≠ hornV by omega]
  rfl

theorem iterPow2O_congr {Γ : List Form} {k1 x1 y1 k2 x2 y2 : Term}
    (hk1 : TermBelow 800 k1) (hx1 : TermBelow 800 x1) (hy1 : TermBelow 800 y1)
    (hk2 : TermBelow 800 k2) (hx2 : TermBelow 800 x2) (hy2 : TermBelow 800 y2)
    (hk : Prov Γ (.eq k1 k2)) (hx : Prov Γ (.eq x1 x2)) (hy : Prov Γ (.eq y1 y2))
    (h : Prov Γ (IterPow2O k1 x1 y1)) : Prov Γ (IterPow2O k2 x2 y2) :=
  hornDerivable_congr iterPow2Body_valid (termBelow_pair3T hk1 hx1 hy1) (termBelow_pair3T hk2 hx2 hy2) (pair3_congr hk hx hy) h

theorem iterPow2O_zero {Γ : List Form} {x : Term} (hx : TermBelow 800 x) :
    Prov Γ (IterPow2O .zero x x) := by
  refine horn_intro iterPow2Body_valid (termBelow_pair3T (termBelow_zero 800) hx hx) ?_
  rw [iterPow2_eval_subst]; refine orIL (exI hv0 x _ trivial ?_)
  simp only [Form.subst, pair3T_subst, Term.subst, ↓reduceIte, term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega))]
  exact eqRefl _

theorem iterPow2O_succ {Γ : List Form} {k x u y : Term}
    (hk : TermBelow 800 k) (hx : TermBelow 800 x) (hu : TermBelow 800 u) (hy : TermBelow 800 y)
    (hp : Prov Γ (Pow2O (.succ x) u)) (hi : Prov Γ (IterPow2O k u y)) :
    Prov Γ (IterPow2O (.succ k) x y) := by
  refine horn_intro iterPow2Body_valid (termBelow_pair3T (termBelow_succ hk) hx hy) ?_
  rw [iterPow2_eval_subst]; refine orIR ?_
  have hB : ∀ a b c d, AllBoundIn 800 906 (.and (.eq (pair3T (.succ k) x y) (pair3T (.succ a) b c))
      (.and (Pow2O (.succ b) d) (IterPow2O a d c))) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (iterPow2O_boundIn _ _ _))
  refine exI hv0 k _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)))) hk) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
    form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, pair3T_subst,
    pow2O_subst (x := hv0) (Or.inl (by omega)), iterPow2O_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
    term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv0 _ (termBelow_not_mem hy (by omega))]
  refine exI hv1 x _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _))) hx) ?_
  simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega),
    form_subst_and, Form.subst, pair3T_subst, pow2O_subst (x := hv1) (Or.inl (by omega)), iterPow2O_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega,
    term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv1 _ (termBelow_not_mem hy (by omega))]
  refine exI hv2 y _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)) hy) ?_
  simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, pair3T_subst,
    pow2O_subst (x := hv2) (Or.inl (by omega)), iterPow2O_subst (x := hv2) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show hv3 ≠ hv2 by omega,
    term_subst_of_not_free k hv2 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv2 _ (termBelow_not_mem hy (by omega))]
  refine exI hv3 u _ (safe_of_boundIn_below (hB _ _ _ _) hu) ?_
  simp only [form_subst_and, Form.subst, pair3T_subst, pow2O_subst (x := hv3) (Or.inl (by omega)), iterPow2O_subst (x := hv3) (Or.inl (by omega)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free k hv3 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv3 _ (termBelow_not_mem hy (by omega))]
  exact andI (eqRefl _) (andI hp hi)

theorem iterPow2O_cases {Γ : List Form} {k x y : Term} {q : Form} (v1 v2 : Nat)
    (hk : TermBelow 800 k) (hx : TermBelow 800 x) (hy : TermBelow 800 y)
    (hv1Lt : v1 < 800) (hv2Lt : v2 < 800) (hvne : v1 ≠ v2)
    (hΓLow : ∀ z, 800 ≤ z → FreshInCtx z Γ) (hqLow : AllFreeBelow 800 q)
    (hv1Γ : FreshInCtx v1 Γ) (hv2Γ : FreshInCtx v2 Γ)
    (hv1q : v1 ∉ q.freeVars) (hv2q : v2 ∉ q.freeVars)
    (hv1k : v1 ∉ k.vars) (hv2k : v2 ∉ k.vars) (hv1x : v1 ∉ x.vars) (hv2x : v2 ∉ x.vars) (hv1y : v1 ∉ y.vars) (hv2y : v2 ∉ y.vars)
    (h : Prov Γ (IterPow2O k x y))
    (hZero : Prov (.and (.eq k .zero) (.eq y x) :: Γ) q)
    (hSucc : Prov (.and (.eq k (.succ (.var v1))) (.and (Pow2O (.succ x) (.var v2)) (IterPow2O (.var v1) (.var v2) y)) :: Γ) q) :
    Prov Γ q := by
  have he := horn_elim iterPow2Body_valid (termBelow_pair3T hk hx hy) h
  rw [iterPow2_eval_subst] at he
  refine orE he ?_ ?_
  · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hΓLow hv0 (by omega)))
      (allFreeBelow_not_mem hqLow (by omega)) assumeHead ?_
    haveP hp := pair3_inj assumeHead
    exact cut (andI (andEL (andEL hp)) (eqTrans (andER hp) (eqSymm (andER (andEL hp)))))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hZero)
  · have hPnf : ∀ v, v < 800 → v ∉ k.vars → v ∉ x.vars → v ∉ y.vars →
        v ∉ (Form.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pair3T k x y) (pair3T (.succ (.var hv0)) (.var hv1) (.var hv2)))
          (.and (Pow2O (.succ (.var hv1)) (.var hv3)) (IterPow2O (.var hv0) (.var hv3) (.var hv2))))))).freeVars :=
      fun v hv hk' hx' hy' => not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, Term.vars]; exact ⟨⟨hk', hx', hy'⟩, by omega, by omega, by omega⟩)
          (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))))))))
    refine exE_as hv0 v1 assumeHead (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (iterPow2O_boundIn _ _ _)))))) hv1Lt
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (hΓLow hv0 (by omega))) (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf v1 hv1Lt hv1k hv1x hv1y))) hv1Γ) hv1q (hPnf v1 hv1Lt hv1k hv1x hv1y) ?_
    simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
      form_subst_ex_ne (show hv3 ≠ hv0 by omega), form_subst_and, Form.subst, pair3T_subst,
      pow2O_subst (x := hv0) (Or.inl (by omega)), iterPow2O_subst (x := hv0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega, show hv3 ≠ hv0 by omega,
      term_subst_of_not_free k hv0 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free x hv0 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free y hv0 _ (termBelow_not_mem hy (by omega))]
    have hPnf1 : ∀ v, (v < 800 ∨ 906 ≤ v) → v ≠ v1 → v ∉ k.vars → v ∉ x.vars → v ∉ y.vars →
        v ∉ (Form.ex hv2 (.ex hv3 (.and (.eq (pair3T k x y) (pair3T (.succ (.var v1)) (.var hv1) (.var hv2)))
          (.and (Pow2O (.succ (.var hv1)) (.var hv3)) (IterPow2O (.var v1) (.var hv3) (.var hv2)))))).freeVars :=
      fun v hv hnv1 hk' hx' hy' => not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, Term.vars]; exact ⟨⟨hk', hx', hy'⟩, hnv1, by omega, by omega⟩)
          (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; exact ⟨hnv1, by omega, by omega⟩)))))))
    have hPnf2 : ∀ v, (v < 800 ∨ 906 ≤ v) → v ≠ v1 → v ≠ 906 → v ∉ k.vars → v ∉ x.vars → v ∉ y.vars →
        v ∉ (Form.ex hv3 (.and (.eq (pair3T k x y) (pair3T (.succ (.var v1)) (.var 906) (.var hv2)))
          (.and (Pow2O (.succ (.var 906)) (.var hv3)) (IterPow2O (.var v1) (.var hv3) (.var hv2))))).freeVars :=
      fun v hv hnv1 hn906 hk' hx' hy' => not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, Term.vars]; exact ⟨⟨hk', hx', hy'⟩, hnv1, hn906, by omega⟩)
          (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; exact ⟨hn906, by omega⟩))
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; exact ⟨hnv1, by omega, by omega⟩)))))
    have hPnf3 : ∀ v, (v < 800 ∨ 906 ≤ v) → v ≠ v1 → v ≠ 906 → v ≠ 907 → v ∉ k.vars → v ∉ x.vars → v ∉ y.vars →
        v ∉ (Form.and (.eq (pair3T k x y) (pair3T (.succ (.var v1)) (.var 906) (.var 907)))
          (.and (Pow2O (.succ (.var 906)) (.var hv3)) (IterPow2O (.var v1) (.var hv3) (.var 907)))).freeVars :=
      fun v hv hnv1 hn906 hn907 hk' hx' hy' =>
        not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, Term.vars]; exact ⟨⟨hk', hx', hy'⟩, hnv1, hn906, hn907⟩)
          (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; exact ⟨hn906, by omega⟩))
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; exact ⟨hnv1, by omega, hn907⟩)))
    have hPnf0 : ∀ v, (v < 800 ∨ 906 ≤ v) → v ∉ k.vars → v ∉ x.vars → v ∉ y.vars →
        v ∉ (Form.ex hv1 (.ex hv2 (.ex hv3 (.and (.eq (pair3T k x y) (pair3T (.succ (.var hv0)) (.var hv1) (.var hv2)))
          (.and (Pow2O (.succ (.var hv1)) (.var hv3)) (IterPow2O (.var hv0) (.var hv3) (.var hv2))))))).freeVars :=
      fun v hv hk' hx' hy' => not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (by simp [Form.freeVars, pair3T_vars, Term.vars]; exact ⟨⟨hk', hx', hy'⟩, by omega, by omega, by omega⟩)
          (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))))))))
    refine exE_as_out hv1 906 assumeHead (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (iterPow2O_boundIn _ _ _))))) (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))) (hΓLow hv1 (by omega))))
      (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf1 906 (Or.inr (by omega)) (by omega) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf0 906 (Or.inr (by omega)) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega))))) (hΓLow 906 (by omega))))
      (allFreeBelow_not_mem hqLow (by omega))
      (hPnf1 906 (Or.inr (by omega)) (by omega) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega))) ?_
    simp only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_ex_ne (show hv3 ≠ hv1 by omega), form_subst_and, Form.subst, pair3T_subst,
      pow2O_subst (x := hv1) (Or.inl (by omega)), iterPow2O_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv2 ≠ hv1 by omega, show hv3 ≠ hv1 by omega, show v1 ≠ hv1 by omega,
      term_subst_of_not_free k hv1 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free x hv1 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free y hv1 _ (termBelow_not_mem hy (by omega))]
    refine exE_as_out hv2 907 assumeHead (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (iterPow2O_boundIn _ _ _)))) (Or.inr (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))) (hΓLow hv2 (by omega)))))
      (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf2 907 (Or.inr (by omega)) (by omega) (by omega) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega)))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf1 907 (Or.inr (by omega)) (by omega) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega)))))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf0 907 (Or.inr (by omega)) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega))))) (hΓLow 907 (by omega)))))
      (allFreeBelow_not_mem hqLow (by omega))
      (hPnf2 907 (Or.inr (by omega)) (by omega) (by omega) (termBelow_not_mem hk (by omega)) (termBelow_not_mem hx (by omega)) (termBelow_not_mem hy (by omega))) ?_
    simp only [form_subst_ex_ne (show hv3 ≠ hv2 by omega), form_subst_and, Form.subst, pair3T_subst,
      pow2O_subst (x := hv2) (Or.inl (by omega)), iterPow2O_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show hv3 ≠ hv2 by omega, show v1 ≠ hv2 by omega, show (906 : Nat) ≠ hv2 by omega,
      term_subst_of_not_free k hv2 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free x hv2 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free y hv2 _ (termBelow_not_mem hy (by omega))]
    refine exE_as hv3 v2 assumeHead (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (iterPow2O_boundIn _ _ _))) hv2Lt
      (freshInCtx_cons (not_mem_freeVars_ex_self _ _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _)))))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))))))) (hΓLow hv3 (by omega))))))
      (allFreeBelow_not_mem hqLow (by omega))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf3 v2 (Or.inl hv2Lt) hvne.symm (by omega) (by omega) hv2k hv2x hv2y)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf2 v2 (Or.inl hv2Lt) hvne.symm (by omega) hv2k hv2x hv2y)))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf1 v2 (Or.inl hv2Lt) hvne.symm hv2k hv2x hv2y)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hPnf0 v2 (Or.inl hv2Lt) hv2k hv2x hv2y))) hv2Γ))))
      hv2q (hPnf3 v2 (Or.inl hv2Lt) hvne.symm (by omega) (by omega) hv2k hv2x hv2y) ?_
    simp only [form_subst_and, Form.subst, pair3T_subst,
      pow2O_subst (x := hv3) (Or.inl (by omega)), iterPow2O_subst (x := hv3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (906 : Nat) ≠ hv3 by omega, show (907 : Nat) ≠ hv3 by omega, show v1 ≠ hv3 by omega,
      term_subst_of_not_free k hv3 _ (termBelow_not_mem hk (by omega)),
      term_subst_of_not_free x hv3 _ (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free y hv3 _ (termBelow_not_mem hy (by omega))]
    haveP hp := pair3_inj (andEL assumeHead)
    haveP hPow := hornDerivable_congr_out pow2Body_valid
      (fun z hz => by simp [pairT_vars, Term.vars] at hz; rcases hz with h | h <;> omega)
      (fun z hz => by simp [pairT_vars, Term.vars] at hz; rcases hz with h | h; exact Or.inl (hx z h); omega)
      (pair_congr (congrSucc (eqSymm (andER (andEL hp)))) (eqRefl _)) (andEL (andER assumeHead))
    haveP hIt := hornDerivable_congr_out iterPow2Body_valid
      (fun z hz => by simp [pair3T_vars, Term.vars] at hz; rcases hz with h | h | h <;> omega)
      (fun z hz => by simp [pair3T_vars, Term.vars] at hz; rcases hz with h | h | h; omega; omega; exact Or.inl (hy z h))
      (pair3_congr (eqRefl _) (eqRefl _) (eqSymm (andER hp))) (andER (andER assumeHead))
    exact cut (andI (andEL (andEL hp)) (andI hPow hIt))
      (weakSub (fun f hf => by rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))) hSucc)

theorem iterPow2O_total_closed : Derives (.all 0 (.all 1 (.ex hv0 (IterPow2O (.var 0) (.var 1) (.var hv0))))) := by
  let P := Form.all 700 (.ex hv0 (IterPow2O (.var 0) (.var 700) (.var hv0)))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), iterPow2O_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) ?_
      refine exI hv0 (.var 700) _ (safe_of_boundIn_below (iterPow2O_boundIn _ _ _) (termBelow_var (x := 700) (by omega))) ?_
      simp only [iterPow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega]
      exact iterPow2O_zero (termBelow_var (x := 700) (by omega))
    · simp only [P, Form.subst, form_subst_ex_ne (show hv0 ≠ 0 by omega), iterPow2O_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) ?_
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (IterPow2O (.succ (.var 0)) (.var 700) (.var hv0))).freeVars := by
        intro v hv; by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
        exact not_mem_freeVars_ex (Or.inr (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))
      have hPnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv =>
        not_mem_freeVars_all (Or.inr (by
          by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
          exact not_mem_freeVars_ex (Or.inr (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))))
      haveP hPowEx := pow2O_total (termBelow_succ (termBelow_var (x := 700) (by omega)))
      refine exE_as hv0 10 hPowEx (pow2O_boundIn _ _) (by omega)
        (freshInCtx_cons (hPnf hv0 (Or.inr (by omega))) (freshInCtx_nil _)) (hQnf hv0 (Or.inr (by omega)))
        (freshInCtx_cons (hPnf 10 (Or.inl (by omega))) (freshInCtx_nil _)) (hQnf 10 (Or.inl (by omega)))
        (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])) ?_
      simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega]
      haveP hItEx := allE 700 (.var 10) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (iterPow2O_boundIn _ _ _))
        (termBelow_var (x := 10) (by omega))) (weakHead assumeHead)
      simp only [form_subst_ex_ne (show hv0 ≠ 700 by omega), iterPow2O_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at hItEx
      refine exE_as hv0 11 hItEx (iterPow2O_boundIn _ _ _) (by omega)
        (freshInCtx_cons (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_cons (hPnf hv0 (Or.inr (by omega))) (freshInCtx_nil _)))
        (hQnf hv0 (Or.inr (by omega)))
        (freshInCtx_cons (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])) (freshInCtx_cons (hPnf 11 (Or.inl (by omega))) (freshInCtx_nil _)))
        (hQnf 11 (Or.inl (by omega)))
        (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars])) ?_
      simp only [iterPow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega]
      refine exI hv0 (.var 11) _ (safe_of_boundIn_below (iterPow2O_boundIn _ _ _) (termBelow_var (x := 11) (by omega))) ?_
      simp only [iterPow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega]
      exact iterPow2O_succ (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega))
        (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (weakHead assumeHead) assumeHead
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (iterPow2O_boundIn _ _ _))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [form_subst_ex_ne (show hv0 ≠ 700 by omega), iterPow2O_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at h1
  exact h1

theorem iterPow2O_total {Γ : List Form} {k x : Term} (hk : TermBelow 800 k) (hx : TermBelow 800 x) :
    Prov Γ (.ex hv0 (IterPow2O k x (.var hv0))) := by
  have hi := inst01 (Γ := Γ) iterPow2O_total_closed (allBoundIn_ex (by omega) (by omega) (iterPow2O_boundIn _ _ _)) hk hx
  simp only [form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega))] at hi
  exact hi

theorem iterPow2O_ge_self_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IterPow2O (.var 0) (.var 1) (.var 2)) (.le (.var 1) (.var 2)))))) := by
  let P := Form.all 700 (.all 701 (.imp (IterPow2O (.var 0) (.var 700) (.var 701)) (.le (.var 700) (.var 701))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, subst_le, iterPow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI ?_))
      have hCtx : ∀ f ∈ [IterPow2O .zero (.var 700) (.var 701)], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; have he := List.mem_singleton.mp hf; subst he; exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
      have hQlow : AllFreeBelow 800 (.le (.var 700) (.var 701)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.var 700) (.var 701)).freeVars := fun v hv => by simp [Form.le, Form.freeVars, Term.vars]; omega
      refine iterPow2O_cases 10 11 (termBelow_zero 800) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (leOfEq (eqSymm (andER assumeHead))) (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, subst_le, iterPow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _)) (impI ?_))
      have hCtx : ∀ f ∈ [IterPow2O (.succ (.var 0)) (.var 700) (.var 701), P], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
            (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega))
            (by simp [Form.le, Form.freeVars, Term.vars]; omega)))))
      have hQlow : AllFreeBelow 800 (.le (.var 700) (.var 701)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.var 700) (.var 701)).freeVars := fun v hv => by simp [Form.le, Form.freeVars, Term.vars]; omega
      refine iterPow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hIt := iterPow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 701) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 701) (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := allE 700 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))
        (termBelow_var (x := 11) (by omega))) (weakHead (weakHead assumeHead))
      simp only [Form.subst, iterPow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hIH
      haveP hLe11 := impE (allE_self 701 _ hIH) hIt
      haveP hLe700 : .le (.var 700) (.var 11) :=
        leTransCtx (leOfLt (ltSuccSelf (.var 700))) (leOfLt (pow2O_gt (termBelow_succ (termBelow_var (x := 700) (by omega))) (termBelow_var (x := 11) (by omega)) (andEL (andER assumeHead))))
      exact leTransCtx hLe700 hLe11
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, iterPow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)) (termBelow_var (by omega))) h1
  simp only [Form.subst, iterPow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem iterPow2O_ge_self {Γ : List Form} {k x y : Term}
    (hk : TermBelow 800 k) (hx : TermBelow 800 x) (hy : TermBelow 800 y)
    (h : Prov Γ (IterPow2O k x y)) : Prov Γ (.le x y) := by
  have hi := inst012 (Γ := Γ) iterPow2O_ge_self_closed
    (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)) hk hx hy
  simp only [Form.subst, subst_le,
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)), iterPow2O_subst (x := 2) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)), iterPow2O_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE hi h

theorem iterPow2O_mono_x_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (.le (.var 1) (.var 2)) (.imp (IterPow2O (.var 0) (.var 1) (.var 3))
      (.imp (IterPow2O (.var 0) (.var 2) (.var 4)) (.le (.var 3) (.var 4)))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.all 703
    (.imp (.le (.var 700) (.var 701)) (.imp (IterPow2O (.var 0) (.var 700) (.var 702))
    (.imp (IterPow2O (.var 0) (.var 701) (.var 703)) (.le (.var 702) (.var 703))))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, subst_le, iterPow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega, show (703 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _) (impI (impI (impI ?_))))))
      have hCtx : ∀ f ∈ [IterPow2O .zero (.var 701) (.var 703), IterPow2O .zero (.var 700) (.var 702), .le (.var 700) (.var 701)],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he; simp [Form.le, Form.freeVars, Term.vars]; omega
      have hQlow : AllFreeBelow 800 (.le (.var 702) (.var 703)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.var 702) (.var 703)).freeVars := fun v hv => by simp [Form.le, Form.freeVars, Term.vars]; omega
      refine iterPow2O_cases 10 11 (termBelow_zero 800) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) ?_ (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
      have hCtx2 : ∀ f ∈ [Form.and (.eq .zero .zero) (.eq (.var 702) (.var 700)),
          IterPow2O .zero (.var 701) (.var 703), IterPow2O .zero (.var 700) (.var 702), .le (.var 700) (.var 701)],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (by simp [Form.freeVars, Term.vars]; omega)
        · exact hCtx f h1 v (by omega)
      refine iterPow2O_cases 12 13 (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 703) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx2 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx2 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead)
        (leRwL (.var 703) (eqSymm (andER (weakHead assumeHead))) (leRwR (.var 700) (eqSymm (andER assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (botE (negE (succNeZero (.var 12)) (eqSymm (andEL assumeHead))))
    · simp only [P, Form.subst, subst_le, iterPow2O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega, show (703 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_nil _))
        (allI 703 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))))) (freshInCtx_nil _))
          (impI (impI (impI ?_))))))
      have hCtx : ∀ f ∈ [IterPow2O (.succ (.var 0)) (.var 701) (.var 703), IterPow2O (.succ (.var 0)) (.var 700) (.var 702),
          .le (.var 700) (.var 701), P], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · simp [Form.le, Form.freeVars, Term.vars]; omega
            · have he := List.mem_singleton.mp h3; subst he
              exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
                (not_mem_freeVars_imp (by simp [Form.le, Form.freeVars, Term.vars]; omega)
                  (not_mem_freeVars_imp (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega))
                    (not_mem_freeVars_imp (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega))
                      (by simp [Form.le, Form.freeVars, Term.vars]; omega)))))))))))
      have hQlow : AllFreeBelow 800 (.le (.var 702) (.var 703)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.var 702) (.var 703)).freeVars := fun v hv => by simp [Form.le, Form.freeVars, Term.vars]; omega
      refine iterPow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      have hCtx2 : ∀ f ∈ [Form.and (.eq (.succ (.var 0)) (.succ (.var 10))) (.and (Pow2O (.succ (.var 700)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 702))),
          IterPow2O (.succ (.var 0)) (.var 701) (.var 703), IterPow2O (.succ (.var 0)) (.var 700) (.var 702), .le (.var 700) (.var 701), P],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
              (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine iterPow2O_cases 12 13 (termBelow_succ (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 703) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx2 f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx2 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx2 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hLe11_13 := pow2O_mono (termBelow_succ (termBelow_var (x := 700) (by omega))) (termBelow_succ (termBelow_var (x := 701) (by omega)))
        (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 13) (by omega))
        (succLtSucc (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (andEL (andER (weakHead assumeHead))) (andEL (andER assumeHead))
      haveP hIt1 := iterPow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 702) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 702) (by omega))
        (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (eqRefl _) (andER (andER (weakHead assumeHead)))
      haveP hIt2 := iterPow2O_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 703) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 703) (by omega))
        (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hI0 := allE 700 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
            (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))))))) (termBelow_var (x := 11) (by omega)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      simp only [Form.subst, iterPow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hI0
      haveP hI1 := allE 701 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
            (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))))) (termBelow_var (x := 13) (by omega))) hI0
      simp only [Form.subst, iterPow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (11 : Nat) ≠ 701 by omega] at hI1
      exact impE (impE (impE (allE_self 703 _ (allE_self 702 _ hI1)) hLe11_13) hIt1) hIt2
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) ?_))))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
        (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, iterPow2O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
        (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, iterPow2O_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
      (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))))) (termBelow_var (by omega))) h2
  simp only [Form.subst, iterPow2O_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (703 : Nat) ≠ 702 by omega, show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (safe_of_boundIn_below
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
      (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))) (termBelow_var (by omega))) h3
  simp only [Form.subst, iterPow2O_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  exact h4

theorem iterPow2O_mono_x {Γ : List Form} {k x1 x2 y1 y2 : Term}
    (hk : TermBelow 800 k) (hx1 : TermBelow 800 x1) (hx2 : TermBelow 800 x2) (hy1 : TermBelow 800 y1) (hy2 : TermBelow 800 y2)
    (hle : Prov Γ (.le x1 x2)) (h1 : Prov Γ (IterPow2O k x1 y1)) (h2 : Prov Γ (IterPow2O k x2 y2)) :
    Prov Γ (.le y1 y2) := by
  have hi := inst01234 (Γ := Γ) iterPow2O_mono_x_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _)
      (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))) hk hx1 hx2 hy1 hy2
  simp only [Form.subst, subst_le,
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)),
    iterPow2O_subst (x := 2) (Or.inl (by omega)), iterPow2O_subst (x := 3) (Or.inl (by omega)), iterPow2O_subst (x := 4) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)),
    iterPow2O_subst (x := 908) (Or.inr (by omega)), iterPow2O_subst (x := 909) (Or.inr (by omega)), iterPow2O_subst (x := 910) (Or.inr (by omega)),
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
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free x1 908 _ (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free x1 909 _ (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free x1 910 _ (termBelow_not_mem hx1 (by omega)),
    term_subst_of_not_free x2 909 _ (termBelow_not_mem hx2 (by omega)),
    term_subst_of_not_free x2 910 _ (termBelow_not_mem hx2 (by omega)),
    term_subst_of_not_free y1 910 _ (termBelow_not_mem hy1 (by omega))] at hi
  exact impE (impE (impE hi hle) h1) h2

/-- Key growth corollary: for `x ≥ 2` and `k ≥ 3`, `IterPow2O k x b` dominates `2^(2^(4 * x))`. -/
theorem iterPow2O_ge_double_exp_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (.le (.succ (.succ .zero)) (.var 0)) (.imp (.le (.succ (.succ (.succ .zero))) (.var 1))
      (.imp (Pow2O (.mul (.succ (.succ (.succ (.succ .zero)))) (.var 0)) (.var 2))
      (.imp (Pow2O (.var 2) (.var 3)) (.imp (IterPow2O (.var 1) (.var 0) (.var 4))
        (.le (.var 3) (.var 4)))))))))))) := by
  let fourT : Term := .succ (.succ (.succ (.succ .zero)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI (impI (impI ?_)))))))))
  have hCtx : ∀ f ∈ [IterPow2O (.var 1) (.var 0) (.var 4), Pow2O (.var 2) (.var 3), Pow2O (.mul fourT (.var 0)) (.var 2),
      .le (.succ (.succ (.succ .zero))) (.var 1), .le (.succ (.succ .zero)) (.var 0)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn iterPow2Body_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn pow2Body_valid (termBelow_pairT
            (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 5))))) (termBelow_var (by omega)))
            (termBelow_var (by omega)))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_lt (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 5)))) (termBelow_succ (termBelow_var (by omega)))
          · have he := List.mem_singleton.mp h4; subst he
            exact allFreeBelow_lt (termBelow_succ (termBelow_succ (termBelow_zero 5))) (termBelow_succ (termBelow_var (by omega)))
  have hQ : AllFreeBelow 5 (.le (.var 3) (.var 4)) := allFreeBelow_lt (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
  -- Unpack step 1: 1 = S 10, Pow2O (S 0) 11, IterPow2O 10 11 4
  refine iterPow2O_cases 10 11 (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 4) (by omega))
    (by omega) (by omega) (by omega) (fun y hy => freshInCtx_of_below (N := 5) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 5) hCtx (by omega)) (freshInCtx_of_below (N := 5) hCtx (by omega))
    (allFreeBelow_not_mem (N := 5) hQ (by omega)) (allFreeBelow_not_mem (N := 5) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
    assumeHead (botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL assumeHead) (ltTransCtx (zeroLtSucc (.succ .zero)) (ltOfSuccLe (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) ?_
  haveP hGe2_10 : .le (.succ (.succ .zero)) (.var 10) :=
    succLtCancel (leRwR (.succ (.succ (.succ .zero))) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
  have hCtx12 : ∀ f ∈ [Form.and (.eq (.var 1) (.succ (.var 10))) (.and (Pow2O (.succ (.var 0)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 4))),
      IterPow2O (.var 1) (.var 0) (.var 4), Pow2O (.var 2) (.var 3), Pow2O (.mul fourT (.var 0)) (.var 2),
      .le (.succ (.succ (.succ .zero))) (.var 1), .le (.succ (.succ .zero)) (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))))
          (allFreeBelow_horn iterPow2Body_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))))
    · exact allFreeBelow_mono (by omega) (hCtx f h1)
  -- Unpack step 2: 10 = S 12, Pow2O (S 11) 13, IterPow2O 12 13 4
  refine iterPow2O_cases 12 13 (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 4) (by omega))
    (by omega) (by omega) (by omega) (fun y hy => freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (freshInCtx_of_below (N := 12) hCtx12 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ (by omega)) (allFreeBelow_not_mem (N := 5) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
    (andER (andER assumeHead))
    (botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL assumeHead) (ltTransCtx (zeroLtSucc .zero) (ltOfSuccLe (weakHead hGe2_10)))))) ?_
  haveP hGe1_12 : .le (.succ .zero) (.var 12) := succLtCancel (leRwR (.succ (.succ .zero)) (andEL assumeHead) (weakHead hGe2_10))
  have hCtx14 : ∀ f ∈ [Form.and (.eq (.var 10) (.succ (.var 12))) (.and (Pow2O (.succ (.var 11)) (.var 13)) (IterPow2O (.var 12) (.var 13) (.var 4))),
      Form.and (.eq (.var 1) (.succ (.var 10))) (.and (Pow2O (.succ (.var 0)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 4))),
      IterPow2O (.var 1) (.var 0) (.var 4), Pow2O (.var 2) (.var 3), Pow2O (.mul fourT (.var 0)) (.var 2),
      .le (.succ (.succ (.succ .zero))) (.var 1), .le (.succ (.succ .zero)) (.var 0)], AllFreeBelow 14 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))))
          (allFreeBelow_horn iterPow2Body_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))))
    · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
  -- Unpack step 3: 12 = S 14, Pow2O (S 13) 15, IterPow2O 14 15 4
  refine iterPow2O_cases 14 15 (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 4) (by omega))
    (by omega) (by omega) (by omega) (fun y hy => freshInCtx_of_below (N := 14) hCtx14 (by omega)) (allFreeBelow_mono (by omega) hQ)
    (freshInCtx_of_below (N := 14) hCtx14 (by omega)) (freshInCtx_of_below (N := 14) hCtx14 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ (by omega)) (allFreeBelow_not_mem (N := 5) hQ (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
    (andER (andER assumeHead))
    (botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL assumeHead) (ltOfSuccLe (weakHead hGe1_12))))) ?_
  haveP hLe11 : .le (.mul fourT (.var 0)) (.succ (.var 11)) :=
    leTransCtx (pow2O_ge_quad (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (andEL (andER (weakHead (weakHead assumeHead))))) (leOfLt (ltSuccSelf (.var 11)))
  haveP hLe13 : .le (.var 2) (.succ (.var 13)) :=
    leTransCtx (pow2O_mono (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_zero 800))))) (termBelow_var (x := 0) (by omega)))
      (termBelow_succ (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 13) (by omega))
      hLe11 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (weakHead assumeHead))))
      (leOfLt (ltSuccSelf (.var 13)))
  haveP hLe15 : .le (.var 3) (.var 15) :=
    pow2O_mono (termBelow_var (x := 2) (by omega)) (termBelow_succ (termBelow_var (x := 13) (by omega)))
      (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 15) (by omega))
      hLe13 (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andEL (andER assumeHead))
  exact leTransCtx hLe15 (iterPow2O_ge_self (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 15) (by omega)) (termBelow_var (x := 4) (by omega)) (andER (andER assumeHead)))

theorem iterPow2O_ge_double_exp {Γ : List Form} {x k p q b : Term}
    (hx : TermBelow 800 x) (hk : TermBelow 800 k) (hp : TermBelow 800 p) (hq : TermBelow 800 q) (hb : TermBelow 800 b)
    (h2x : Prov Γ (.le (.succ (.succ .zero)) x)) (h3k : Prov Γ (.le (.succ (.succ (.succ .zero))) k))
    (hp1 : Prov Γ (Pow2O (.mul (.succ (.succ (.succ (.succ .zero)))) x) p))
    (hp2 : Prov Γ (Pow2O p q)) (hit : Prov Γ (IterPow2O k x b)) : Prov Γ (.le q b) := by
  have hi := inst01234 (Γ := Γ) iterPow2O_ge_double_exp_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _)
        (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))))) hx hk hp hq hb
  simp only [Form.subst, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 2) (Or.inl (by omega)), pow2O_subst (x := 3) (Or.inl (by omega)), pow2O_subst (x := 4) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    pow2O_subst (x := 908) (Or.inr (by omega)), pow2O_subst (x := 909) (Or.inr (by omega)), pow2O_subst (x := 910) (Or.inr (by omega)),
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)),
    iterPow2O_subst (x := 2) (Or.inl (by omega)), iterPow2O_subst (x := 3) (Or.inl (by omega)), iterPow2O_subst (x := 4) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)),
    iterPow2O_subst (x := 908) (Or.inr (by omega)), iterPow2O_subst (x := 909) (Or.inr (by omega)), iterPow2O_subst (x := 910) (Or.inr (by omega)),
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
    term_subst_of_not_free x 907 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free p 909 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free p 910 _ (termBelow_not_mem hp (by omega)),
    term_subst_of_not_free q 910 _ (termBelow_not_mem hq (by omega))] at hi
  exact impE (impE (impE (impE (impE hi h2x) h3k) hp1) hp2) hit

/-! ## 2. Monotonic Hardy Halting (`haltsIn_mono`) -/

/-- Downward Hardy monotonicity: if `α` halts from `x` in `T` steps, `γ ≤ α`, and `NormLeO γ x`,
    then `γ` halts from some `x' ≥ x` in `T' ≤ T` steps! Zero `leastNum`, zero `beta_slice`. -/
theorem haltsIn_mono_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (IsCNF (.var 1)) (.imp (IsCNF (.var 2)) (.imp (LeO (.var 2) (.var 1))
      (.imp (NormLeO (.var 2) (.var 3)) (.imp (HaltsIn (.var 1) (.var 3) (.var 0))
        (.ex hv0 (.ex hv1 (.and (.le (.var hv0) (.var 0)) (.and (.le (.var 3) (.var hv1))
          (HaltsIn (.var 2) (.var hv1) (.var hv0))))))))))))))) := by
  let Q (g x T : Term) : Form :=
    .ex hv0 (.ex hv1 (.and (.le (.var hv0) T) (.and (.le x (.var hv1)) (HaltsIn g (.var hv1) (.var hv0)))))
  have hQ_bound : ∀ g x T, AllBoundIn 800 906 (Q g x T) := fun _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))
  let F := Form.all 700 (.all 701 (.all 702
    (.imp (IsCNF (.var 700)) (.imp (IsCNF (.var 701)) (.imp (LeO (.var 701) (.var 700))
    (.imp (NormLeO (.var 701) (.var 702)) (.imp (HaltsIn (.var 700) (.var 702) (.var 0))
      (Q (.var 701) (.var 702) (.var 0)))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _)))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | h6)))), hne2⟩, hne1⟩
    · have := hornDerivable_freeVars isCNFBody_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars isCNFBody_valid _ z h2; simp [Term.vars] at this; omega
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z = 702 ∨ z < 1; · omega
      exact absurd h3 (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (by simp [Form.freeVars, Term.vars]; omega))
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars normLeBody_valid _ z h4); simp [Term.vars] at this; omega
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z = 702 ∨ z < 1; · omega
      exact absurd h5 (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z = 702 ∨ z < 1; · omega
      exact absurd h6 (not_mem_freeVars_ex (by
        by_cases h0 : z = hv0; · exact Or.inl h0
        exact Or.inr (not_mem_freeVars_ex (by
          by_cases h1 : z = hv1; · exact Or.inl h1
          exact Or.inr (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
              (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI (impI (impI ?_)))))))
    have hCtx : ∀ f ∈ [HaltsIn (.var 700) (.var 702) (.var 0), NormLeO (.var 701) (.var 702),
        LeO (.var 701) (.var 700), IsCNF (.var 701), IsCNF (.var 700),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (by simp [Form.freeVars, Term.vars]; omega)
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
            · rcases List.mem_cons.mp h4 with rfl | h5
              · exact hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)
              · have he := List.mem_singleton.mp h5; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Q (.var 701) (.var 702) (.var 0)).freeVars := by
      intro v hv
      by_cases h0 : v = hv0; · subst h0; exact not_mem_freeVars_ex_self _ _
      by_cases h1 : v = hv1; · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self _ _))
      exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (by simp [Form.le, Form.freeVars, Term.vars]; omega)
        (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
    -- Split LeO γ α: γ = α is immediate!
    refine orE (weakHead (weakHead assumeHead)) ?_ ?_
    · -- LtO γ α: split T = 0 vs T = S 10
      refine casesNat 10 (.var 0) (by simp [Term.vars])
        (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]))
          (fun f hf => hCtx f hf 10 (Or.inl (by omega))))
        (hQnf 10 (Or.inl (by omega))) ?_ ?_
      · -- T = 0 -> α = 0, contradicting γ < α!
        haveP hA0 := haltsIn_zero_val (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
          (haltsIn_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 0) (by omega))
            (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_zero 800)
            (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead assumeHead)))
        exact botE (negE (ltO_zero_neg (termBelow_var (x := 701) (by omega)))
          (cmpO_congr (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
            (termBelow_var (x := 701) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
            (eqRefl _) hA0 (eqRefl .zero) (weakHead assumeHead)))
      · -- T = S 10: unstep HaltsIn 700 702 (S 10) into (11, 12)
        haveP hUn := haltsIn_unstep (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 10) (by omega))
          (haltsIn_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 0) (by omega))
            (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_succ (termBelow_var (x := 10) (by omega)))
            (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead assumeHead)))
        have hCtx11 : ∀ f ∈ [Form.eq (.var 0) (.succ (.var 10)), LtO (.var 701) (.var 700),
            HaltsIn (.var 700) (.var 702) (.var 0), NormLeO (.var 701) (.var 702),
            LeO (.var 701) (.var 700), IsCNF (.var 701), IsCNF (.var 700),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (11 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · simp [Form.freeVars, Term.vars]; omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · exact hCtx f h2 v (by omega)
        refine exE2_as hv0 hv1 11 12 hUn ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (hardyStepO_boundIn _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega) (by omega) (by omega)
          (fun f hf => hCtx11 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx11 f hf hv1 (Or.inr (by omega)))
          (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
          (fun f hf => hCtx11 f hf 11 (Or.inl (by omega))) (fun f hf => hCtx11 f hf 12 (Or.inl (by omega)))
          (hQnf 11 (Or.inl (by omega))) (hQnf 12 (Or.inl (by omega)))
          (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
          (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        simp only [form_subst_and,
          hardyStepO_subst (x := hv0) (Or.inl (by omega)), hardyStepO_subst (x := hv1) (Or.inl (by omega)),
          haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
          show (700 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega,
          show (700 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega, show (11 : Nat) ≠ hv1 by omega]
        -- We have HardyStepO 700 702 11 12 ∧ HaltsIn 11 12 10
        haveP hCNF11 := hardyStepO_isCNF (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
          (termBelow_var (x := 11) (by omega))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (andEL assumeHead)
        haveP hLeX : .le (.var 702) (.var 12) :=
          orE (andER (andEL assumeHead))
            (leRwR (.var 702) (eqSymm (andER assumeHead)) (leOfLt (ltSuccSelf (.var 702))))
            (leOfEq (eqSymm (andER assumeHead)))
        haveP hNorm12 := normLeO_mono (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 12) (by omega))
          (isCNF_to_raw (termBelow_var (x := 701) (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          hLeX (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hLeG : LeO (.var 701) (.var 11) := by
          refine orE (em (IsSuccO (.var 700))) ?_ ?_
          · haveP hExPS := isSuccO_to_ex_predSuccO (termBelow_var (x := 700) (by omega)) assumeHead
            refine exE_as hv0 13 hExPS (predSuccO_boundIn _ _) (by omega)
              (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]))
                (freshInCtx_cons (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (fun f hf => hCtx11 f hf hv0 (Or.inr (by omega)))))
              (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars]))
              (freshInCtx_cons (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]))
                (freshInCtx_cons (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                  (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (fun f hf => hCtx11 f hf 13 (Or.inl (by omega)))))
              (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars])) (by simp [Form.freeVars, Term.vars]))
              (hornDerivable_not_free predSuccBody_valid (by simp [pairT_vars, Term.vars])) ?_
            simp only [predSuccO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega]
            haveP hF13 := fundO_succ_eq_predSucc (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 13) (by omega)) assumeHead
            haveP hEq13 := fundO_unique (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
              (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 11) (by omega))
              hF13 (andEL (andEL (weakHead (weakHead assumeHead))))
            haveP hPS11 := predSuccO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 13) (by omega))
              (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega)) (eqRefl _) hEq13 assumeHead
            exact predSuccO_lt_imp_le (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 11) (by omega))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              hPS11 (weakHead (weakHead (weakHead (weakHead assumeHead))))
          · haveP hNz : .neg (.eq (.var 700) zeroO) :=
              negI (negE (ltO_zero_neg (termBelow_var (x := 701) (by omega)))
                (cmpO_congr (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
                  (termBelow_var (x := 701) (by omega)) (termBelow_zeroO 800) (termBelow_zero 800)
                  (eqRefl _) assumeHead (eqRefl .zero) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            exact orIL (mc_dominance (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
              (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 11) (by omega))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
              (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
              (andI hNz assumeHead) (weakHead (weakHead (weakHead assumeHead)))
              (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andEL (weakHead assumeHead))))
        haveP hLtT : .lt (.var 10) (.var 0) := ltRwR (.var 10) (eqSymm (weakHead assumeHead)) (ltSuccSelf (.var 10))
        haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (termBelow_var (x := 10) (by omega)) hLtT
        simp only [F, Q, Form.subst, form_subst_or, form_subst_and, subst_le,
          form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega),
          isCNF_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
          normLeO_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
          show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega] at hIH
        haveP hI0 := allE 700 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
            (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
            (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
            (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _)))))))))
          (termBelow_var (x := 11) (by omega))) hIH
        simp only [Q, Form.subst, form_subst_or, form_subst_and, subst_le,
          form_subst_ex_ne (show hv0 ≠ 700 by omega), form_subst_ex_ne (show hv1 ≠ 700 by omega),
          isCNF_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
          normLeO_subst (x := 700) (Or.inl (by omega)), haltsIn_subst (x := 700) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
          show (10 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega, show hv1 ≠ 700 by omega] at hI0
        haveP hI2 := allE 702 (.var 12) _ (safe_of_boundIn_below
          (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
          (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
          (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _))))))
          (termBelow_var (x := 12) (by omega))) (allE_self 701 _ hI0)
        simp only [Q, Form.subst, form_subst_or, form_subst_and, subst_le,
          form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
          isCNF_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)),
          normLeO_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (11 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega,
          show (10 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at hI2
        haveP hRes := impE (impE (impE (impE (impE hI2 hCNF11)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hLeG) hNorm12) (andER assumeHead)
        -- Unpack hRes into 13, 14 and repack into Q
        have hCtx13 : ∀ f ∈ [Form.and (HardyStepO (.var 700) (.var 702) (.var 11) (.var 12)) (HaltsIn (.var 11) (.var 12) (.var 10)),
            Form.eq (.var 0) (.succ (.var 10)), LtO (.var 701) (.var 700),
            HaltsIn (.var 700) (.var 702) (.var 0), NormLeO (.var 701) (.var 702),
            LeO (.var 701) (.var 700), IsCNF (.var 701), IsCNF (.var 700),
            .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
            ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
          intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
          · exact not_mem_freeVars_and
              (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          · exact hCtx11 f h1 v (by omega)
        refine exE2_as hv0 hv1 13 14 hRes ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
          (by omega) (by omega) (by omega)
          (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx13 f hf hv1 (Or.inr (by omega)))
          (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
          (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (fun f hf => hCtx13 f hf 14 (Or.inl (by omega)))
          (hQnf 13 (Or.inl (by omega))) (hQnf 14 (Or.inl (by omega)))
          (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
            (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
              (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
          (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
            (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
              (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
        simp only [form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega,
          show (10 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega,
          show (10 : Nat) ≠ hv1 by omega, show (12 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
        refine exI hv0 (.var 13) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (x := 13) (by omega))) ?_
        simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega]
        refine exI hv1 (.var 14) _ (safe_of_boundIn_below
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (x := 14) (by omega))) ?_
        simp only [form_subst_and, subst_le, haltsIn_subst (x := hv1) (Or.inl (by omega)),
          Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
        exact andI (leTransCtx (andEL assumeHead) (leOfLt (weakHead hLtT)))
          (andI (leTransCtx (weakHead hLeX) (andEL (andER assumeHead))) (andER (andER assumeHead)))
    · -- γ = α: immediate with T' = T, x' = x!
      refine exI hv0 (.var 0) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (x := 0) (by omega))) ?_
      simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega]
      refine exI hv1 (.var 702) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (x := 702) (by omega))) ?_
      simp only [form_subst_and, subst_le, haltsIn_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv1 by omega, show (701 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega]
      exact andI (leRefl _) (andI (leRefl _)
        (haltsIn_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 0) (by omega))
          (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 0) (by omega))
          (eqSymm assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _)))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Q, Form.subst, form_subst_or, form_subst_and, subst_le,
    form_subst_ex_ne (show hv0 ≠ 700 by omega), form_subst_ex_ne (show hv1 ≠ 700 by omega),
    isCNF_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)),
    normLeO_subst (x := 700) (Or.inl (by omega)), haltsIn_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
    show (0 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega, show hv1 ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _))))))))
    (termBelow_var (by omega))) h1
  simp only [Q, Form.subst, form_subst_or, form_subst_and, subst_le,
    form_subst_ex_ne (show hv0 ≠ 701 by omega), form_subst_ex_ne (show hv1 ≠ 701 by omega),
    isCNF_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)),
    normLeO_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega,
    show (1 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega, show hv1 ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
    (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
    (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (hQ_bound _ _ _))))))
    (termBelow_var (by omega))) h2
  simp only [Q, Form.subst, form_subst_or, form_subst_and, subst_le,
    form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
    isCNF_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)),
    normLeO_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega,
    show (2 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at h3
  exact h3

theorem haltsIn_mono {Γ : List Form} {a g x T : Term}
    (ha : TermBelow 800 a) (hg : TermBelow 800 g) (hx : TermBelow 800 x) (hT : TermBelow 800 T)
    (hca : Prov Γ (IsCNF a)) (hcg : Prov Γ (IsCNF g)) (hle : Prov Γ (LeO g a))
    (hnorm : Prov Γ (NormLeO g x)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.le (.var hv0) T) (.and (.le x (.var hv1)) (HaltsIn g (.var hv1) (.var hv0)))))) := by
  have hi := inst0123 (Γ := Γ) haltsIn_mono_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (isCNF_boundIn _)
      (allBoundIn_imp (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
    hT ha hg hx
  simp only [Form.subst, form_subst_or, form_subst_and, subst_le,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega),
    form_subst_ex_ne (show hv0 ≠ 2 by omega), form_subst_ex_ne (show hv0 ≠ 3 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega),
    form_subst_ex_ne (show hv0 ≠ 908 by omega), form_subst_ex_ne (show hv0 ≠ 909 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega),
    form_subst_ex_ne (show hv1 ≠ 2 by omega), form_subst_ex_ne (show hv1 ≠ 3 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega),
    form_subst_ex_ne (show hv1 ≠ 908 by omega), form_subst_ex_ne (show hv1 ≠ 909 by omega),
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 3) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    isCNF_subst (x := 908) (Or.inr (by omega)), isCNF_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)),
    haltsIn_subst (x := 2) (Or.inl (by omega)), haltsIn_subst (x := 3) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)),
    haltsIn_subst (x := 908) (Or.inr (by omega)), haltsIn_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega,
    term_subst_of_not_free T 907 _ (termBelow_not_mem hT (by omega)),
    term_subst_of_not_free T 908 _ (termBelow_not_mem hT (by omega)),
    term_subst_of_not_free T 909 _ (termBelow_not_mem hT (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free g 909 _ (termBelow_not_mem hg (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hca) hcg) hle) hnorm) hh

end PAKit.Peel

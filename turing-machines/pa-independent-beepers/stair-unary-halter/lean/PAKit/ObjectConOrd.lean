import PAKit.BuchholzValid
import PAKit.ObjectConSyntax

/-!
# Generic Binder/Instantiation Utilities & Ordinal/Bound Arithmetic (`ObjectConOrd`)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. `allList`, `instList`, `exE1_fresh_head`, `exE_list_fresh_head` for arbitrary variable lists.
2. `RepeatOmegaO` norm, monotonicity, and `AddOneLt` / `ω * k + m < ω * (k + 1)` lemmas.
3. `StepBoundP` / `WithinBoundP` helpers, including `withinBoundP_of_closeT` via `closeT_eval_bound`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 1. Generic `allList` / `instList` and Freshness-Based `exE_list_fresh_head` -/

def allList : List Nat → Form → Form
  | [], p => p
  | y :: ys, p => .all y (allList ys p)

theorem allList_boundIn {lo hi : Nat} : ∀ (ys : List Nat) {p : Form},
    (∀ y ∈ ys, lo ≤ y ∧ y < hi) → AllBoundIn lo hi p → AllBoundIn lo hi (allList ys p)
  | [], _, _, hp => hp
  | y :: ys, _, hys, hp =>
    allBoundIn_all (hys y List.mem_cons_self).1 (hys y List.mem_cons_self).2
      (allList_boundIn ys (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hp)

theorem allList_subst_of_not_mem {z : Nat} {s : Term} : ∀ (ys : List Nat) (p : Form),
    z ∉ ys → (allList ys p).subst z s = allList ys (p.subst z s)
  | [], _, _ => rfl
  | y :: ys, p, hz => by
    have hzy : y ≠ z := fun h => hz (h ▸ List.mem_cons_self)
    have hzs : z ∉ ys := fun h => hz (List.mem_cons_of_mem _ h)
    simp only [allList, form_subst_all_ne hzy, allList_subst_of_not_mem ys p hzs]

theorem allList_inst_vars {Γ : List Form} :
    ∀ (ys zs : List Nat) (p : Form),
    ys.length = zs.length → ys.Nodup →
    (∀ y ∈ ys, y < 800) → (∀ z ∈ zs, 906 ≤ z) →
    AllBoundIn 800 906 p →
    Prov Γ (allList ys p) → Prov Γ (substVars ys zs p)
  | [], [], _, _, _, _, _, _, h => h
  | y :: ys, z :: zs, p, hLen, hNd, hYLt, hZGe, hBp, h => by
    rcases List.nodup_cons.mp hNd with ⟨hyYs, hNd'⟩
    have hzGe : 906 ≤ z := hZGe z List.mem_cons_self
    have hSafe : SafeSubst y (.var z) (allList ys p) :=
      safe_of_not_bound fun w hw hm => by
        simp only [Term.vars, List.mem_singleton] at hm; subst hm
        have : ∀ (ls : List Nat) (q : Form), (∀ a ∈ ls, a < 800) → AllBoundIn 800 906 q →
            ∀ v ∈ boundVars (allList ls q), v < 906 := by
          intro ls; induction ls with
          | nil => intro q _ hq v hv; exact (hq v hv).2
          | cons a as ih =>
            intro q has hq v hv
            simp only [allList, boundVars, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · have := has v List.mem_cons_self; omega
            · exact ih q (fun b hb => has b (List.mem_cons_of_mem _ hb)) hq v hv'
        have := this ys p (fun b hb => hYLt b (List.mem_cons_of_mem _ hb)) hBp w hw
        omega
    have h1 := allE y (.var z) (allList ys p) hSafe h
    rw [allList_subst_of_not_mem ys p hyYs] at h1
    exact allList_inst_vars ys zs (p.subst y (.var z)) (by simpa using hLen) hNd'
      (fun b hb => hYLt b (List.mem_cons_of_mem _ hb))
      (fun w hw => hZGe w (List.mem_cons_of_mem _ hw))
      (fun w hw => by rw [boundVars_subst] at hw; exact hBp w hw) h1
  | [], _ :: _, _, hLen, _, _, _, _, _ => by simp at hLen
  | _ :: _, [], _, hLen, _, _, _, _, _ => by simp at hLen

theorem allList_inst_terms {Γ : List Form} :
    ∀ (zs : List Nat) (ts : List Term) (p : Form),
    zs.length = ts.length → zs.Nodup →
    (∀ z ∈ zs, 906 ≤ z) → (∀ t ∈ ts, TermBelow 800 t) →
    AllBoundIn 800 906 p →
    Prov Γ (allList zs p) → Prov Γ (substTerms zs ts p)
  | [], [], _, _, _, _, _, _, h => h
  | z :: zs, t :: ts, p, hLen, hNd, hZGe, hTLt, hBp, h => by
    rcases List.nodup_cons.mp hNd with ⟨hzZs, hNd'⟩
    have ht : TermBelow 800 t := hTLt t List.mem_cons_self
    have hSafe : SafeSubst z t (allList zs p) :=
      safe_of_not_bound fun w hw hm => by
        have hwt := ht w hm
        have : ∀ (ls : List Nat) (q : Form), (∀ a ∈ ls, 906 ≤ a) → AllBoundIn 800 906 q →
            ∀ v ∈ boundVars (allList ls q), 800 ≤ v := by
          intro ls; induction ls with
          | nil => intro q _ hq v hv; exact (hq v hv).1
          | cons a as ih =>
            intro q has hq v hv
            simp only [allList, boundVars, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · have := has v List.mem_cons_self; omega
            · exact ih q (fun b hb => has b (List.mem_cons_of_mem _ hb)) hq v hv'
        have := this zs p (fun b hb => hZGe b (List.mem_cons_of_mem _ hb)) hBp w hw
        omega
    have h1 := allE z t (allList zs p) hSafe h
    rw [allList_subst_of_not_mem zs p hzZs] at h1
    exact allList_inst_terms zs ts (p.subst z t) (by simpa using hLen) hNd'
      (fun w hw => hZGe w (List.mem_cons_of_mem _ hw))
      (fun u hu => hTLt u (List.mem_cons_of_mem _ hu))
      (fun w hw => by rw [boundVars_subst] at hw; exact hBp w hw) h1
  | [], _ :: _, _, hLen, _, _, _, _, _ => by simp at hLen
  | _ :: _, [], _, hLen, _, _, _, _, _ => by simp at hLen

theorem allList_allI_nil : ∀ (zs : List Nat) (p : Form),
    Prov [] p → Prov [] (allList zs p)
  | [], _, h => h
  | z :: zs, p, h => allI z (freshInCtx_nil _) (allList_allI_nil zs p h)

/-- Generic multi-variable instantiation from a closed `allList ys p` theorem (`ys < 800`,
    `ts : TermBelow 800`, `AllBoundIn 800 906 p`) via fresh temporary variables `zs ≥ 906`. -/
theorem instList {Γ : List Form} (ys zs : List Nat) (ts : List Term) {p : Form}
    (hClosed : Derives (allList ys p))
    (hLen1 : ys.length = zs.length) (hLen2 : zs.length = ts.length)
    (hYNd : ys.Nodup) (hZNd : zs.Nodup)
    (hYLt : ∀ y ∈ ys, y < 800) (hZGe : ∀ z ∈ zs, 906 ≤ z) (hTLt : ∀ t ∈ ts, TermBelow 800 t)
    (hBp : AllBoundIn 800 906 p) :
    Prov Γ (substTerms zs ts (substVars ys zs p)) := by
  have h1 : Derives (allList zs (substVars ys zs p)) :=
    allList_allI_nil zs _ (allList_inst_vars ys zs p hLen1 hYNd hYLt hZGe hBp hClosed)
  have hBp' : AllBoundIn 800 906 (substVars ys zs p) := by
    have : ∀ (ls1 ls2 : List Nat) (q : Form), AllBoundIn 800 906 q → AllBoundIn 800 906 (substVars ls1 ls2 q) := by
      intro ls1; induction ls1 with
      | nil => intro ls2 q hq; cases ls2 <;> exact hq
      | cons a as ih =>
        intro ls2 q hq; cases ls2 with
        | nil => exact hq
        | cons b bs => exact ih bs _ (fun w hw => by rw [boundVars_subst] at hw; exact hq w hw)
    exact this ys zs p hBp
  exact allList_inst_terms zs ts (substVars ys zs p) hLen2 hZNd hZGe hTLt hBp' (ofDerives h1)

/-- Freshness-based single existential elimination (unpacks high binders `≥ 800` into any fresh `v < 800`). -/
theorem exE1_fresh_head {Γ : List Form} (y v : Nat) {p q : Form}
    (hy : 800 ≤ y) (hv : v < 800) (hBp : AllBoundIn 800 906 p)
    (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hvΓ : FreshInCtx v Γ) (hvq : v ∉ q.freeVars) (hvp : v ∉ (Form.ex y p).freeVars)
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov (.ex y p :: Γ) q := by
  have hvp' : v ∉ p.freeVars := fun hm => hvp (by
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hm, by omega⟩)
  refine exE y (freshInCtx_cons (not_mem_freeVars_ex_self y p) hyΓ) hyq assumeHead ?_
  have hExV : Prov (p :: .ex y p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp' (freshInCtx_cons hvp hvΓ)) hvq hExV ?_
  have hSub : Prov (.eq (.var v) (.var y) :: p :: .ex y p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p (safe_self y p)
      (safe_of_boundIn_below hBp (termBelow_var hv))
      (eqSymm assumeHead) (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))) hbody)

theorem exE_list_fresh_head {Γ : List Form} {q : Form} :
    ∀ (ys vs : List Nat) {p : Form},
    ys.length = vs.length →
    (∀ y ∈ ys, 800 ≤ y ∧ y < 906) → ys.Nodup →
    (∀ v ∈ vs, v < 800) → vs.Nodup →
    AllBoundIn 800 906 p →
    (∀ y ∈ ys, FreshInCtx y Γ ∧ y ∉ q.freeVars) →
    (∀ v ∈ vs, FreshInCtx v Γ ∧ v ∉ q.freeVars ∧ v ∉ (exList ys p).freeVars) →
    Prov (substVars ys vs p :: Γ) q →
    Prov (exList ys p :: Γ) q
  | [], [], _, _, _, _, _, _, _, _, _, hbody => hbody
  | y :: ys, v :: vs, p, hLen, hYR, hYNd, hVLt, hVNd, hBp, hYFr, hVFr, hbody => by
    rcases List.nodup_cons.mp hYNd with ⟨hyYs, hYNd'⟩
    rcases List.nodup_cons.mp hVNd with ⟨hvVs, hVNd'⟩
    have hyR := hYR y List.mem_cons_self
    have hvL := hVLt v List.mem_cons_self
    have hyF := hYFr y List.mem_cons_self
    have hvF := hVFr v List.mem_cons_self
    refine exE1_fresh_head y v hyR.1 hvL
      (exList_boundIn ys (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hBp)
      hyF.1 hyF.2 hvF.1 hvF.2.1 hvF.2.2 ?_
    rw [exList_subst_of_not_mem ys p hyYs]
    refine exE_list_fresh_head ys vs (p := p.subst y (.var v)) (by simpa using hLen)
      (fun z hz => hYR z (List.mem_cons_of_mem _ hz)) hYNd'
      (fun w hw => hVLt w (List.mem_cons_of_mem _ hw)) hVNd'
      (fun z hz => by rw [boundVars_subst] at hz; exact hBp z hz)
      (fun z hz => hYFr z (List.mem_cons_of_mem _ hz))
      (fun w hw => by
        have hwF := hVFr w (List.mem_cons_of_mem _ hw)
        refine ⟨hwF.1, hwF.2.1, fun hm => ?_⟩
        rw [← exList_subst_of_not_mem ys p hyYs] at hm
        rcases form_freeVars_subst_sub (exList ys p) y (.var v) hm with ⟨h1, hne⟩ | h2
        · exact hwF.2.2 (by simp only [exList, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨h1, hne⟩)
        · simp only [Term.vars, List.mem_singleton] at h2; subst h2; exact hvVs hw)
      hbody
  | [], _ :: _, _, hLen, _, _, _, _, _, _, _, _ => by simp at hLen
  | _ :: _, [], _, hLen, _, _, _, _, _, _, _, _ => by simp at hLen

/-- Introduce a derived fact in the current goal context `Γ` without annotating `Γ`. -/
theorem useH {Γ : List Form} {a q : Form} (ha : Prov Γ a) (f : Prov Γ a → Prov Γ q) : Prov Γ q := f ha

/-! ## 2. `RepeatOmegaO` Norm, Order, and Addition Lemmas -/

/-- For any `e`, `k`, `g`, `m`: if `IsCNF e`, `RepeatOmegaO e k g`, `NormLeO e m`, and `k ≤ m`, then
    `RunLeO e g k` and `NormLeO g m`. -/
theorem repeatOmegaO_run_normLe_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (IsCNF (.var 0))
      (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2))
      (.imp (NormLeO (.var 0) (.var 3))
      (.imp (.le (.var 1) (.var 3))
        (.and (RunLeO (.var 0) (.var 2) (.var 1)) (NormLeO (.var 2) (.var 3))))))))))) := by
  let P : Form := .all 700 (.all 701 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 700))
    (.imp (NormLeO (.var 0) (.var 701)) (.imp (.le (.var 1) (.var 701))
      (.and (RunLeO (.var 0) (.var 700) (.var 1)) (NormLeO (.var 700) (.var 701)))))))
  have hPFree : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
    simp only [P, Form.freeVars, Form.le, Form.and, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨h1 | (h2 | (h3 | (h4 | h5))), h701⟩, h700⟩
    · have := (pair3T_vars (.var 0) (.var 1) (.var 700) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pairT_vars (.var 0) (.var 701) v).mp (hornDerivable_freeVars normLeBody_valid _ v h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; omega
    · have := (pair3T_vars (.var 0) (.var 700) (.var 1) v).mp (hornDerivable_freeVars runLeBody_valid _ v h4)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pairT_vars (.var 700) (.var 701) v).mp (hornDerivable_freeVars normLeBody_valid _ v h5)
      simp only [Term.vars, List.mem_singleton] at this; omega
  have hMain : Derives (.all 0 (.imp (IsCNF (.var 0)) (.all 1 P))) := by
    refine allI 0 (freshInCtx_nil _) (impI (indOn 1 P
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)) ?_ ?_))
    · simp only [P, Form.subst, subst_le, form_subst_and,
        repeatOmegaO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
        runLeO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _))
          (impI (impI (impI ?_))))
      refine useH (repeatOmegaO_unique (tbV8 0) (termBelow_zero 800) (tbV8 700) (termBelow_zeroO 800)
        (weakHead (weakHead assumeHead)) (repeatOmegaO_zero (tbV8 0))) fun hEq => ?_
      exact andI
        (runLeO_congr (tbV8 0) (termBelow_zeroO 800) (termBelow_zero 800) (tbV8 0) (tbV8 700) (termBelow_zero 800)
          (eqRefl _) (eqSymm hEq) (eqRefl _) (runLeO_zero (tbV8 0) (termBelow_zero 800)))
        (normLeO_congr (termBelow_zeroO 800) (tbV8 701) (tbV8 700) (tbV8 701) (eqSymm hEq) (eqRefl _) (normLeO_zero (tbV8 701)))
    · simp only [P, Form.subst, subst_le, form_subst_and,
        repeatOmegaO_subst (x := 1) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
        runLeO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)))
          (impI (impI (impI ?_))))
      have hCtxFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [.le (.succ (.var 1)) (.var 701), NormLeO (.var 0) (.var 701), RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 700), P, IsCNF (.var 0)] := fun v hv =>
        freshInCtx_cons (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (freshInCtx_cons (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega))
            (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (freshInCtx_cons (hPFree v hv) (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _)))))
      have hQFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (RunLeO (.var 0) (.var 700) (.succ (.var 1))) (NormLeO (.var 700) (.var 701))).freeVars := fun v hv =>
        not_mem_freeVars_and
          (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (hornDerivable_not_free normLeBody_valid (by simp [pairT_vars, Term.vars]; omega))
      refine repeatOmegaO_cases 10 11 12 (tbV8 0) (termBelow_succ (tbV8 1)) (tbV8 700) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtxFr y (Or.inr hy))
        (allFreeBelow_and (allFreeBelow_horn runLeBody_valid (termBelow_pair3T (tbV8 0) (tbV8 700) (termBelow_succ (tbV8 1))))
          (allFreeBelow_horn normLeBody_valid (termBelow_pairT (tbV8 700) (tbV8 701))))
        ⟨hCtxFr 10 (Or.inl (by omega)), hCtxFr 11 (Or.inl (by omega)), hCtxFr 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead assumeHead))
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      refine useH (repeatOmegaO_congr (tbV8 0) (tbV8 11) (tbV8 12) (tbV8 0) (tbV8 1) (tbV8 12)
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))) fun hR => ?_
      refine useH (allE 700 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
          (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (normLeO_boundIn _ _))))))) (termBelow_var (x := 12) (by omega)))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hI1 => ?_
      simp only [Form.subst, form_subst_and,
        repeatOmegaO_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
        runLeO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at hI1
      have hI2 := allE 701 (.var 701) _ (safe_self 701 _) hI1; rw [form_subst_self] at hI2
      have hIH := impE (impE (impE hI2 hR) (weakHead (weakHead assumeHead)))
        (leTransCtx (leOfLt (ltSuccSelf (.var 1))) (weakHead assumeHead))
      have hRunS := runLeO_cons_eq (tbV8 0) (tbV8 12) (tbV8 1) (andEL hIH)
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hCnf0 => ?_
      have hRawCons := isRawE0_cons (tbV8 0) (tbV8 12) (isCNF_to_raw (tbV8 0) hCnf0)
        (isCNF_to_raw (tbV8 12) (repeatOmegaO_isCNF (tbV8 0) (tbV8 1) (tbV8 12) hCnf0 hR))
      have hRunM := runLeO_mono (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 0) (termBelow_succ (tbV8 1)) (tbV8 701)
        hRawCons (weakHead assumeHead) hRunS
      have hNormS := normLeO_cons (tbV8 0) (tbV8 12) (tbV8 701) hRunM (weakHead (weakHead assumeHead)) (andER hIH)
      exact andI
        (runLeO_congr (tbV8 0) (termBelow_consO (tbV8 0) (tbV8 12)) (termBelow_succ (tbV8 1)) (tbV8 0) (tbV8 700) (termBelow_succ (tbV8 1))
          (eqRefl _) (eqSymm (andEL (andER assumeHead))) (eqRefl _) hRunS)
        (normLeO_congr (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 701) (tbV8 700) (tbV8 701)
          (eqSymm (andEL (andER assumeHead))) (eqRefl _) hNormS)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have h0 := allE_self 1 _ (impE (allE_self 0 _ (ofDerives (Γ := [IsCNF (.var 0)]) hMain)) assumeHead)
  have h1 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (normLeO_boundIn _ _))))))) (termBelow_var (by omega))) h0
  simp only [Form.subst, form_subst_and,
    repeatOmegaO_subst (x := 700) (Or.inl (by omega)), normLeO_subst (x := 700) (Or.inl (by omega)),
    runLeO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (normLeO_boundIn _ _))))) (tbV8 3)) h1
  simp only [Form.subst, form_subst_and,
    repeatOmegaO_subst (x := 701) (Or.inl (by omega)), normLeO_subst (x := 701) (Or.inl (by omega)),
    runLeO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (2 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem repeatOmegaO_normLe {Γ : List Form} {e k g m : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hm : TermBelow 800 m)
    (hce : Prov Γ (IsCNF e)) (hrep : Prov Γ (RepeatOmegaO e k g)) (hne : Prov Γ (NormLeO e m)) (hle : Prov Γ (.le k m)) :
    Prov Γ (NormLeO g m) := by
  have hi := inst0123 (Γ := Γ) repeatOmegaO_run_normLe_closed
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_and (runLeO_boundIn _ _ _) (normLeO_boundIn _ _))))))
    he hk hg hm
  simp (disch := omega) only [Form.subst, subst_le, form_subst_and,
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)),
    isCNF_subst (x := 2) (Or.inl (by omega)), isCNF_subst (x := 3) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)),
    isCNF_subst (x := 908) (Or.inr (by omega)), isCNF_subst (x := 909) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
    runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
    runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
    runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
    runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 he, tb_sub_800 hk, tb_sub_800 hg] at hi
  exact andER (impE (impE (impE (impE hi hce) hrep) hne) hle)

theorem repeatOmegaO_zero_normLe {Γ : List Form} {k g m : Term}
    (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hm : TermBelow 800 m)
    (hrep : Prov Γ (RepeatOmegaO zeroO k g)) (hle : Prov Γ (.le k m)) : Prov Γ (NormLeO g m) :=
  repeatOmegaO_normLe (termBelow_zeroO 800) hk hg hm isCNF_zero hrep (normLeO_zero hm) hle

theorem repeatOmegaO_one_normLe {Γ : List Form} {k g m : Term}
    (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hm : TermBelow 800 m)
    (hrep : Prov Γ (RepeatOmegaO oneO k g)) (h1m : Prov Γ (.le (.num 1) m)) (hle : Prov Γ (.le k m)) :
    Prov Γ (NormLeO g m) :=
  repeatOmegaO_normLe (termBelow_oneO 800) hk hg hm isCNF_one hrep (normLeO_one hm h1m) hle

/-- Converse for `RunLeO` on `RepeatOmegaO`: if `RepeatOmegaO e k g` and `RunLeO e g m`, then `k ≤ m`. -/
theorem repeatOmegaO_runLe_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2))
      (.imp (RunLeO (.var 0) (.var 2) (.var 3)) (.le (.var 1) (.var 3)))))))) := by
  let P : Form := .all 700 (.all 701 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 700))
    (.imp (RunLeO (.var 0) (.var 700) (.var 701)) (.le (.var 1) (.var 701)))))
  have hPFree : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
    simp only [P, Form.freeVars, Form.le, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨h1 | (h2 | h3), h701⟩, h700⟩
    · have := (pair3T_vars (.var 0) (.var 1) (.var 700) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars (.var 0) (.var 700) (.var 701) v).mp (hornDerivable_freeVars runLeBody_valid _ v h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · simp only [Term.vars, List.mem_singleton] at h3; omega
  have hMain : Derives (.all 0 (.all 1 P)) := by
    refine allI 0 (freshInCtx_nil _) (indOn 1 P (freshInCtx_nil _) ?_ ?_)
    · simp only [P, Form.subst, subst_le, repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
        runLeO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI (impI (zeroLe (.var 701)))))
    · simp only [P, Form.subst, subst_le, repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
        runLeO_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
          (impI (impI ?_)))
      have hCtxFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [RunLeO (.var 0) (.var 700) (.var 701), RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 700), P] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (hPFree v hv) (freshInCtx_nil _)))
      have hQFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.succ (.var 1)) (.var 701)).freeVars := fun v hv => by
        simp [Form.le, Form.freeVars, Term.vars]; omega
      refine repeatOmegaO_cases 10 11 12 (tbV8 0) (termBelow_succ (tbV8 1)) (tbV8 700) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtxFr y (Or.inr hy))
        (allFreeBelow_le (termBelow_succ (tbV8 1)) (tbV8 701))
        ⟨hCtxFr 10 (Or.inl (by omega)), hCtxFr 11 (Or.inl (by omega)), hCtxFr 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead assumeHead)
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      refine useH (runLeO_congr (tbV8 0) (tbV8 700) (tbV8 701) (tbV8 0) (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 701)
          (eqRefl _) (andEL (andER assumeHead)) (eqRefl _) (weakHead assumeHead)) fun hRunCons => ?_
      have hEx := runLeO_cons_eq_inv (tbV8 0) (tbV8 12) (tbV8 701) hRunCons
      refine cut hEx (exE1_fresh_head hv0 20 (by omega) (by omega)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _))
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]) (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])))) (hCtxFr hv0 (Or.inr (by omega))))
        (hQFr hv0 (Or.inr (by omega)))
        (freshInCtx_cons (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]) (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])))) (hCtxFr 20 (Or.inl (by omega))))
        (hQFr 20 (Or.inl (by omega)))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, Term.vars]))))) ?_)
      simp only [form_subst_and, Form.subst, runLeO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega, show (701 : Nat) ≠ hv0 by omega]
      refine useH (repeatOmegaO_congr (tbV8 0) (tbV8 11) (tbV8 12) (tbV8 0) (tbV8 1) (tbV8 12)
        (eqRefl _) (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))) fun hR => ?_
      refine useH (allE 700 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))) (termBelow_var (x := 12) (by omega)))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hI1 => ?_
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at hI1
      have hI2 := allE 701 (.var 20) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _))) (tbV8 20)) hI1
      simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (12 : Nat) ≠ 701 by omega] at hI2
      exact leRwR (.succ (.var 1)) (eqSymm (andEL assumeHead)) (succLtSucc (impE (impE hI2 hR) (andER assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h0 := allE_self 1 _ (allE_self 0 _ (ofDerives (Γ := []) hMain))
  have h1 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))) (termBelow_var (by omega))) h0
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), runLeO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 3) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _))) (tbV8 3)) h1
  simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), runLeO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (2 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem repeatOmegaO_normLe_inv {Γ : List Form} {e k g m : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hm : TermBelow 800 m)
    (hrep : Prov Γ (RepeatOmegaO e k g)) (hnorm : Prov Γ (NormLeO g m)) : Prov Γ (.le k m) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 2))
      (.imp (NormLeO (.var 2) (.var 3)) (.le (.var 1) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    have hCtx4 : CtxFreeBelow 4 [NormLeO (.var 2) (.var 3), RepeatOmegaO (.var 0) (.var 1) (.var 2)] :=
      ctxFreeBelow_cons (allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 4))
    refine repeatOmegaO_cases 10 11 12 (tbV8 0) (tbV8 1) (tbV8 2) ⟨by omega, by omega, by omega⟩
      (fun y hy => ctxFreeBelow_fresh hCtx4 (by omega))
      (allFreeBelow_le (tbV8 1) (tbV8 3))
      ⟨ctxFreeBelow_fresh hCtx4 (by omega), ctxFreeBelow_fresh hCtx4 (by omega), ctxFreeBelow_fresh hCtx4 (by omega)⟩
      ⟨by simp [Form.le, Form.freeVars, Term.vars], by simp [Form.le, Form.freeVars, Term.vars], by simp [Form.le, Form.freeVars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
      (leRwL (.var 3) (eqSymm (andEL assumeHead)) (zeroLe (.var 3))) ?_
    refine useH (normLeO_congr (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 3)
      (andEL (andER assumeHead)) (eqRefl _) (weakHead assumeHead)) fun hCons => ?_
    have hRun := andEL (normLeO_cons_inv (tbV8 0) (tbV8 12) (tbV8 3) hCons)
    have hRun2 := runLeO_congr (tbV8 0) (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 3) (tbV8 0) (tbV8 2) (tbV8 3)
      (eqRefl _) (eqSymm (andEL (andER assumeHead))) (eqRefl _) hRun
    refine useH (inst0123 repeatOmegaO_runLe_inv_closed
      (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))
      (tbV8 0) (tbV8 1) (tbV8 2) (tbV8 3)) fun hi => ?_
    simp (disch := omega) only [Form.subst, subst_le,
      repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
      repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
      repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
      repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
      runLeO_subst (x := 0) (Or.inl (by omega)), runLeO_subst (x := 1) (Or.inl (by omega)),
      runLeO_subst (x := 2) (Or.inl (by omega)), runLeO_subst (x := 3) (Or.inl (by omega)),
      runLeO_subst (x := 906) (Or.inr (by omega)), runLeO_subst (x := 907) (Or.inr (by omega)),
      runLeO_subst (x := 908) (Or.inr (by omega)), runLeO_subst (x := 909) (Or.inr (by omega)),
      Term.subst, ↓reduceIte, if_neg] at hi
    exact impE (impE hi (weakHead (weakHead assumeHead))) hRun2
  have hi := inst0123 (Γ := Γ) hClosed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (normLeO_boundIn _ _) (allBoundIn_lt _ _ _ _)))
    he hk hg hm
  simp (disch := omega) only [Form.subst, subst_le,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    normLeO_subst (x := 0) (Or.inl (by omega)), normLeO_subst (x := 1) (Or.inl (by omega)),
    normLeO_subst (x := 2) (Or.inl (by omega)), normLeO_subst (x := 3) (Or.inl (by omega)),
    normLeO_subst (x := 906) (Or.inr (by omega)), normLeO_subst (x := 907) (Or.inr (by omega)),
    normLeO_subst (x := 908) (Or.inr (by omega)), normLeO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 he, tb_sub_800 hk, tb_sub_800 hg] at hi
  exact impE (impE hi hrep) hnorm

/-- Strict monotonicity of `RepeatOmegaO e k _` in `k`. -/
theorem repeatOmegaO_lt_of_lt_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (.lt (.var 1) (.var 2))
      (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 3)) (.imp (RepeatOmegaO (.var 0) (.var 2) (.var 4))
        (LtO (.var 3) (.var 4))))))))))) := by
  let P : Form := .all 700 (.all 701 (.all 702 (.imp (.lt (.var 1) (.var 700))
    (.imp (RepeatOmegaO (.var 0) (.var 1) (.var 701)) (.imp (RepeatOmegaO (.var 0) (.var 700) (.var 702))
      (LtO (.var 701) (.var 702)))))))
  have hPFree : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨⟨h1 | (h2 | (h3 | h4)), h702⟩, h701⟩, h700⟩
    · simp only [Term.vars, List.mem_singleton] at h1; omega
    · have := (pair3T_vars (.var 0) (.var 1) (.var 701) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h2)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars (.var 0) (.var 700) (.var 702) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h3)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars (.var 701) (.var 702) .zero v).mp (hornDerivable_freeVars cmpBody_valid _ v h4)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with rfl | rfl | h <;> omega
  have hMain : Derives (.all 0 (.imp (IsRawE0 (.var 0)) (.all 1 P))) := by
    refine allI 0 (freshInCtx_nil _) (impI (indOn 1 P
      (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _)) ?_ ?_))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (702 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      refine allI 700 (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _))
          (allI 702 (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _))
            (impI (impI (impI ?_)))))
      have hCtx : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [RepeatOmegaO (.var 0) (.var 700) (.var 702), RepeatOmegaO (.var 0) .zero (.var 701), .lt .zero (.var 700), IsRawE0 (.var 0)] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega)
              (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hQFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 701) (.var 702)).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (tbV8 0) (tbV8 700) (tbV8 702) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtx y (Or.inr hy))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 701) (tbV8 702) (termBelow_zero 800)))
        ⟨hCtx 10 (Or.inl (by omega)), hCtx 11 (Or.inl (by omega)), hCtx 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (ltZeroCtx .zero) (ltRwR .zero (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead)))))) ?_
      refine useH (repeatOmegaO_unique (tbV8 0) (termBelow_zero 800) (tbV8 701) (termBelow_zeroO 800)
        (weakHead (weakHead assumeHead)) (repeatOmegaO_zero (tbV8 0))) fun hEq0 => ?_
      exact ltO_congr (termBelow_zeroO 800) (termBelow_consO (tbV8 0) (tbV8 12)) (tbV8 701) (tbV8 702)
        (eqSymm hEq0) (eqSymm (andEL (andER assumeHead))) (cmpO_zero_cons (tbV8 0) (tbV8 12))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 1 by omega, show (701 : Nat) ≠ 1 by omega, show (702 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ 1 by omega]
      have hFrBase : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → FreshInCtx v [P, IsRawE0 (.var 0)] := fun v hv =>
        freshInCtx_cons (hPFree v hv) (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _)))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _)))
          (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_cons (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars])) (freshInCtx_nil _)))
            (impI (impI (impI ?_)))))
      have hCtx : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [RepeatOmegaO (.var 0) (.var 700) (.var 702), RepeatOmegaO (.var 0) (.succ (.var 1)) (.var 701), .lt (.succ (.var 1)) (.var 700), P, IsRawE0 (.var 0)] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (by simp [Form.freeVars, Term.vars]; omega) (hFrBase v hv)))
      have hQFr : ∀ v, (2 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 701) (.var 702)).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (tbV8 0) (termBelow_succ (tbV8 1)) (tbV8 701) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtx y (Or.inr hy))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 701) (tbV8 702) (termBelow_zero 800)))
        ⟨hCtx 10 (Or.inl (by omega)), hCtx 11 (Or.inl (by omega)), hCtx 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (succNeZero (.var 1)) (andEL assumeHead))) ?_
      have hC1 : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.succ (.var 1)) (.succ (.var 11))) (.and (.eq (.var 701) (consO (.var 0) (.var 12))) (RepeatOmegaO (.var 0) (.var 11) (.var 12)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
      refine repeatOmegaO_cases 20 21 22 (tbV8 0) (tbV8 700) (tbV8 702) ⟨by omega, by omega, by omega⟩
        (fun y hy => freshInCtx_cons (hC1 y (Or.inr hy)) (hCtx y (Or.inr hy)))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 701) (tbV8 702) (termBelow_zero 800)))
        ⟨freshInCtx_cons (hC1 20 (Or.inl (by omega))) (hCtx 20 (Or.inl (by omega))),
         freshInCtx_cons (hC1 21 (Or.inl (by omega))) (hCtx 21 (Or.inl (by omega))),
         freshInCtx_cons (hC1 22 (Or.inl (by omega))) (hCtx 22 (Or.inl (by omega)))⟩
        ⟨hQFr 20 (Or.inl (by omega)), hQFr 21 (Or.inl (by omega)), hQFr 22 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
        (botE (negE (ltZeroCtx (.succ (.var 1))) (ltRwR (.succ (.var 1)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
      refine useH (succLtCancel (ltRwR (.succ (.var 1)) (andEL assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hLt1 => ?_
      refine useH (repeatOmegaO_congr (tbV8 0) (tbV8 11) (tbV8 12) (tbV8 0) (tbV8 1) (tbV8 12)
        (eqRefl _) (eqSymm (succInj (andEL (weakHead assumeHead)))) (eqRefl _) (andER (andER (weakHead assumeHead)))) fun hR1 => ?_
      refine useH (allE 700 (.var 21) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))) (termBelow_var (x := 21) (by omega)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hI1 => ?_
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at hI1
      have hI2 := allE 701 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))) (termBelow_var (by omega))) hI1
      simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (21 : Nat) ≠ 701 by omega] at hI2
      have hI3 := allE 702 (.var 22) _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))) (tbV8 22)) hI2
      simp only [Form.subst, repeatOmegaO_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (21 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega] at hI3
      exact ltO_congr (termBelow_consO (tbV8 0) (tbV8 12)) (termBelow_consO (tbV8 0) (tbV8 22)) (tbV8 701) (tbV8 702)
        (eqSymm (andEL (andER (weakHead assumeHead)))) (eqSymm (andEL (andER assumeHead)))
        (ltO_cons_intro_tail (tbV8 0) (tbV8 12) (tbV8 22)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (impE (impE (impE hI3 hLt1) hR1) (andER (andER assumeHead))))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI ?_)))))
  have h0 := allE_self 1 _ (impE (allE_self 0 _ (ofDerives (Γ := [IsRawE0 (.var 0)]) hMain)) assumeHead)
  have h1 := allE 700 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))) (termBelow_var (by omega))) h0
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega, show (1 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 3) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (2 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 4) _ (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))) (tbV8 4)) h2
  simp only [Form.subst, repeatOmegaO_subst (x := 702) (Or.inl (by omega)), cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega, show (3 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem repeatOmegaO_lt_of_lt {Γ : List Form} {e k1 k2 a1 a2 : Term}
    (he : TermBelow 800 e) (hk1 : TermBelow 800 k1) (hk2 : TermBelow 800 k2) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (hre : Prov Γ (IsRawE0 e)) (hlt : Prov Γ (.lt k1 k2))
    (h1 : Prov Γ (RepeatOmegaO e k1 a1)) (h2 : Prov Γ (RepeatOmegaO e k2 a2)) : Prov Γ (LtO a1 a2) := by
  have hi := inst01234 (Γ := Γ) repeatOmegaO_lt_of_lt_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))
    he hk1 hk2 ha1 ha2
  simp (disch := omega) only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)), repeatOmegaO_subst (x := 4) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)), repeatOmegaO_subst (x := 910) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)), cmpO_subst (x := 4) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)), cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)), cmpO_subst (x := 910) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 he, tb_sub_800 hk1, tb_sub_800 hk2, tb_sub_800 ha1] at hi
  exact impE (impE (impE (impE hi hre) hlt) h1) h2

theorem repeatOmegaO_le_of_le {Γ : List Form} {e k1 k2 a1 a2 : Term}
    (he : TermBelow 800 e) (hk1 : TermBelow 800 k1) (hk2 : TermBelow 800 k2) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (hre : Prov Γ (IsRawE0 e)) (hle : Prov Γ (.le k1 k2))
    (h1 : Prov Γ (RepeatOmegaO e k1 a1)) (h2 : Prov Γ (RepeatOmegaO e k2 a2)) : Prov Γ (LeO a1 a2) :=
  ltSuccE hle
    (orIL (repeatOmegaO_lt_of_lt he hk1 hk2 ha1 ha2 (weakHead hre) assumeHead (weakHead h1) (weakHead h2)))
    (orIR (repeatOmegaO_unique he hk2 ha1 ha2
      (repeatOmegaO_congr he hk1 ha1 he hk2 ha1 (eqRefl _) assumeHead (eqRefl _) (weakHead h1)) (weakHead h2)))

/-- `AddO (finiteO k) oneO (consO zeroO (finiteO k))`. -/
theorem repeatOmegaO_zero_addOne_closed :
    Derives (.all 0 (.all 1 (.imp (RepeatOmegaO zeroO (.var 0) (.var 1)) (AddO (.var 1) oneO (consO zeroO (.var 1)))))) := by
  let P : Form := .all 700 (.imp (RepeatOmegaO zeroO (.var 0) (.var 700)) (AddO (.var 700) oneO (consO zeroO (.var 700))))
  have hPFree : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨h1 | h2, h700⟩
    · have := (pair3T_vars zeroO (.var 0) (.var 700) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with h | rfl | rfl <;> omega
    · have := (pair3T_vars (.var 700) oneO (consO zeroO (.var 700)) v).mp (hornDerivable_freeVars addBody_valid _ v h2)
      simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with rfl | (h | h) | (h | rfl) <;> omega
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
        consO_subst, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      refine useH (repeatOmegaO_unique (termBelow_zeroO 800) (termBelow_zero 800) (tbV8 700) (termBelow_zeroO 800)
        assumeHead (repeatOmegaO_zero (termBelow_zeroO 800))) fun hEq => ?_
      exact addO_congr (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_oneO 800)
        (tbV8 700) (termBelow_oneO 800) (termBelow_consO (termBelow_zeroO 800) (tbV8 700))
        (eqSymm hEq) (eqRefl _) (consO_congr (eqRefl _) (eqSymm hEq)) (addO_zero_left (termBelow_oneO 800))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
        consO_subst, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → FreshInCtx v [RepeatOmegaO zeroO (.succ (.var 0)) (.var 700), P] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (freshInCtx_cons (hPFree v hv) (freshInCtx_nil _))
      have hQFr : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (AddO (.var 700) oneO (consO zeroO (.var 700))).freeVars := fun v hv =>
        hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (termBelow_zeroO 800) (termBelow_succ (tbV8 0)) (tbV8 700) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtx y (Or.inr hy))
        (allFreeBelow_horn addBody_valid (termBelow_pair3T (tbV8 700) (termBelow_oneO 800) (termBelow_consO (termBelow_zeroO 800) (tbV8 700))))
        ⟨hCtx 10 (Or.inl (by omega)), hCtx 11 (Or.inl (by omega)), hCtx 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
        (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      refine useH (repeatOmegaO_congr (termBelow_zeroO 800) (tbV8 11) (tbV8 12) (termBelow_zeroO 800) (tbV8 0) (tbV8 12)
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))) fun hR => ?_
      refine useH (allE 700 (.var 12) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)) (tbV8 12))
        (weakHead (weakHead assumeHead))) fun hI1 => ?_
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
        consO_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at hI1
      have hAddC := addO_cons_one (termBelow_zeroO 800) (tbV8 12) (termBelow_consO (termBelow_zeroO 800) (tbV8 12))
        isRawE0_zero (impE hI1 hR)
      exact addO_congr (termBelow_consO (termBelow_zeroO 800) (tbV8 12)) (termBelow_oneO 800)
        (termBelow_consO (termBelow_zeroO 800) (termBelow_consO (termBelow_zeroO 800) (tbV8 12)))
        (tbV8 700) (termBelow_oneO 800) (termBelow_consO (termBelow_zeroO 800) (tbV8 700))
        (eqSymm (andEL (andER assumeHead))) (eqRefl _) (consO_congr (eqRefl _) (eqSymm (andEL (andER assumeHead)))) hAddC
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)) (tbV8 1))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
    consO_subst, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 700 by omega] at h1
  exact h1

theorem repeatOmegaO_zero_addOne {Γ : List Form} {k a : Term}
    (hk : TermBelow 800 k) (ha : TermBelow 800 a)
    (hrep : Prov Γ (RepeatOmegaO zeroO k a)) : Prov Γ (AddO a oneO (consO zeroO a)) := by
  have hi := inst01 (Γ := Γ) repeatOmegaO_zero_addOne_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)) hk ha
  simp (disch := omega) only [Form.subst, consO_subst,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hk] at hi
  exact impE hi hrep

theorem repeatOmegaO_zero_addOneLt {Γ : List Form} {k1 k2 a1 a2 : Term}
    (hk1 : TermBelow 800 k1) (hk2 : TermBelow 800 k2) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (hlt : Prov Γ (.lt (.succ k1) k2))
    (h1 : Prov Γ (RepeatOmegaO zeroO k1 a1)) (h2 : Prov Γ (RepeatOmegaO zeroO k2 a2)) :
    Prov Γ (AddOneLt a1 a2) :=
  addOneLt_intro ha1 (termBelow_consO (termBelow_zeroO 800) ha1) ha2
    (repeatOmegaO_zero_addOne hk1 ha1 h1)
    (repeatOmegaO_lt_of_lt (termBelow_zeroO 800) (termBelow_succ hk1) hk2 (termBelow_consO (termBelow_zeroO 800) ha1) ha2
      isRawE0_zero hlt (repeatOmegaO_succ (termBelow_zeroO 800) hk1 ha1 h1) h2)

theorem addO_zero_right_raw {Γ : List Form} {a : Term}
    (ha : TermBelow 800 a) (hraw : Prov Γ (IsRawE0 a)) : Prov Γ (AddO a zeroO a) := by
  have hClosed : Derives (.all 0 (.imp (IsRawE0 (.var 0)) (AddO (.var 0) zeroO (.var 0)))) := by
    refine allI 0 (freshInCtx_nil _) (impI ?_)
    have hCtx1 : CtxFreeBelow 1 [IsRawE0 (.var 0)] :=
      ctxFreeBelow_cons (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))) (ctxFreeBelow_nil 1)
    refine isRawE0_cases 10 11 (tbV8 0) (by omega) (by omega) (by omega)
      (fun y hy => ctxFreeBelow_fresh hCtx1 (by omega))
      (allFreeBelow_horn addBody_valid (termBelow_pair3T (tbV8 0) (termBelow_zeroO 800) (tbV8 0)))
      (ctxFreeBelow_fresh hCtx1 (by omega)) (ctxFreeBelow_fresh hCtx1 (by omega))
      (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]))
      (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]))
      (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      (addO_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) (tbV8 0) (termBelow_zeroO 800) (tbV8 0)
        (eqSymm assumeHead) (eqRefl _) (eqSymm assumeHead) (addO_zero_left (termBelow_zeroO 800)))
      (addO_congr (termBelow_consO (tbV8 10) (tbV8 11)) (termBelow_zeroO 800) (termBelow_consO (tbV8 10) (tbV8 11))
        (tbV8 0) (termBelow_zeroO 800) (tbV8 0)
        (eqSymm (andEL assumeHead)) (eqRefl _) (eqSymm (andEL assumeHead)) (addO_zero_right (tbV8 10) (tbV8 11)))
  have hi := inst0 (Γ := Γ) hClosed (allBoundIn_imp (isRawE0_boundIn _) (addO_boundIn _ _ _)) ha
  simp (disch := omega) only [Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte] at hi
  exact impE hi hraw

/-- `ω * k + finiteO m < ω * (k + 1)` (used for `ω*(j+2)+1`, `ω*(i+1)+2`, `ω+8`, and root `ω*(v0+2)+1 < ω²`). -/
theorem repeatOmegaO_one_add_lt_succ_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (RepeatOmegaO oneO (.var 0) (.var 1))
      (.imp (RepeatOmegaO zeroO (.var 2) (.var 3))
      (.imp (AddO (.var 1) (.var 3) (.var 4))
      (.imp (RepeatOmegaO oneO (.succ (.var 0)) (.var 5))
        (LtO (.var 4) (.var 5)))))))))))) := by
  let P : Form := .all 700 (.all 701 (.all 702 (.all 703 (.all 704
    (.imp (RepeatOmegaO oneO (.var 0) (.var 700))
    (.imp (RepeatOmegaO zeroO (.var 701) (.var 702))
    (.imp (AddO (.var 700) (.var 702) (.var 703))
    (.imp (RepeatOmegaO oneO (.succ (.var 0)) (.var 704))
      (LtO (.var 703) (.var 704))))))))))
  have hPFree : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
    simp only [P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨h1 | (h2 | (h3 | (h4 | h5))), h704⟩, h703⟩, h702⟩, h701⟩, h700⟩
    · have := (pair3T_vars oneO (.var 0) (.var 700) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
      simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with (h | h) | rfl | rfl <;> omega
    · have := (pair3T_vars zeroO (.var 701) (.var 702) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h2)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with h | rfl | rfl <;> omega
    · have := (pair3T_vars (.var 700) (.var 702) (.var 703) v).mp (hornDerivable_freeVars addBody_valid _ v h3)
      simp only [Term.vars, List.mem_singleton] at this; omega
    · have := (pair3T_vars oneO (.succ (.var 0)) (.var 704) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h4)
      simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with (h | h) | rfl | rfl <;> omega
    · have := (pair3T_vars (.var 703) (.var 704) .zero v).mp (hornDerivable_freeVars cmpBody_valid _ v h5)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil] at this; rcases this with rfl | rfl | h <;> omega
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
        (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))))
      refine useH (repeatOmegaO_unique (termBelow_oneO 800) (termBelow_zero 800) (tbV8 700) (termBelow_zeroO 800)
        (weakHead (weakHead (weakHead assumeHead))) (repeatOmegaO_zero (termBelow_oneO 800))) fun h700 => ?_
      have h703 := addO_unique (termBelow_zeroO 800) (tbV8 702) (tbV8 703) (tbV8 702)
        (addO_congr (tbV8 700) (tbV8 702) (tbV8 703) (termBelow_zeroO 800) (tbV8 702) (tbV8 703) h700 (eqRefl _) (eqRefl _) (weakHead assumeHead))
        (addO_zero_left (tbV8 702))
      refine useH (repeatOmegaO_unique (termBelow_oneO 800) (termBelow_succ (termBelow_zero 800)) (tbV8 704) (termBelow_omegaO 800)
        assumeHead (repeatOmegaO_succ (termBelow_oneO 800) (termBelow_zero 800) (termBelow_zeroO 800) (repeatOmegaO_zero (termBelow_oneO 800)))) fun h704 => ?_
      exact ltO_congr (tbV8 702) (termBelow_omegaO 800) (tbV8 703) (tbV8 704) (eqSymm h703) (eqSymm h704)
        (repeatOmegaO_lt_omegaPow (termBelow_zeroO 800) (termBelow_oneO 800) (tbV8 701) (tbV8 702)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)) (weakHead (weakHead assumeHead)))
    · simp only [P, Form.subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _))
          (allI 702 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))) (freshInCtx_nil _))
            (allI 703 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))))) (freshInCtx_nil _))
              (allI 704 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))))))) (freshInCtx_nil _))
                (impI (impI (impI (impI ?_))))))))
      have hCtx : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [RepeatOmegaO oneO (.succ (.succ (.var 0))) (.var 704), AddO (.var 700) (.var 702) (.var 703),
            RepeatOmegaO zeroO (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 700), P] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
          (freshInCtx_cons (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
                (freshInCtx_cons (hPFree v hv) (freshInCtx_nil _)))))
      have hQFr : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 703) (.var 704)).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (termBelow_oneO 800) (termBelow_succ (tbV8 0)) (tbV8 700) ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtx y (Or.inr hy))
        (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 703) (tbV8 704) (termBelow_zero 800)))
        ⟨hCtx 10 (Or.inl (by omega)), hCtx 11 (Or.inl (by omega)), hCtx 12 (Or.inl (by omega))⟩
        ⟨hQFr 10 (Or.inl (by omega)), hQFr 11 (Or.inl (by omega)), hQFr 12 (Or.inl (by omega))⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead (weakHead assumeHead)))
        (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      refine useH (repeatOmegaO_congr (termBelow_oneO 800) (tbV8 11) (tbV8 12) (termBelow_oneO 800) (tbV8 0) (tbV8 12)
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))) fun hR12 => ?_
      refine useH (repeatOmegaO_unique (termBelow_oneO 800) (termBelow_succ (termBelow_succ (tbV8 0)))
        (tbV8 704) (termBelow_consO (termBelow_oneO 800) (tbV8 700))
        (weakHead assumeHead)
        (repeatOmegaO_succ (termBelow_oneO 800) (termBelow_succ (tbV8 0)) (tbV8 700) (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun h704Eq => ?_
      -- Compute γ' = var 12 + var 702 via addO_total
      have hRaw12 := isCNF_to_raw (tbV8 12) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbV8 0) (tbV8 12) isCNF_one hR12)
      refine useH (isCNF_to_raw (tbV8 702) (repeatOmegaO_isCNF (termBelow_zeroO 800) (tbV8 701) (tbV8 702) isCNF_zero (weakHead (weakHead (weakHead assumeHead))))) fun hRaw702 => ?_
      have hC1 : ∀ v, (20 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          v ∉ (Form.and (.eq (.succ (.var 0)) (.succ (.var 11))) (.and (.eq (.var 700) (consO oneO (.var 12))) (RepeatOmegaO oneO (.var 11) (.var 12)))).freeVars := fun v hv =>
        not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))
      refine cut (addO_total (tbV8 12) (tbV8 702) hRaw12 hRaw702) (exE1_fresh_head hv0 20 (by omega) (by omega)
        (addO_boundIn _ _ _)
        (freshInCtx_cons (hC1 hv0 (Or.inr (by omega))) (hCtx hv0 (Or.inr (by omega))))
        (hQFr hv0 (Or.inr (by omega)))
        (freshInCtx_cons (hC1 20 (Or.inl (by omega))) (hCtx 20 (Or.inl (by omega))))
        (hQFr 20 (Or.inl (by omega)))
        (not_mem_freeVars_ex (Or.inr (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars])))) ?_)
      simp only [addO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (12 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega]
      -- Show var 703 = consO oneO (var 20) by splitting on var 702 = 0 vs consO zeroO _
      refine useH (show Prov _ (.eq (.var 703) (consO oneO (.var 20))) by
        have hC2 : ∀ v, (30 ≤ v ∧ v < 700) ∨ 800 ≤ v →
            FreshInCtx v [AddO (.var 12) (.var 702) (.var 20),
              .and (.eq (.succ (.var 0)) (.succ (.var 11))) (.and (.eq (.var 700) (consO oneO (.var 12))) (RepeatOmegaO oneO (.var 11) (.var 12))),
              RepeatOmegaO oneO (.succ (.succ (.var 0))) (.var 704), AddO (.var 700) (.var 702) (.var 703),
              RepeatOmegaO zeroO (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 700), P] := fun v hv =>
          freshInCtx_cons (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (freshInCtx_cons (hC1 v (by omega)) (hCtx v (by omega)))
        refine repeatOmegaO_cases 30 31 32 (termBelow_zeroO 800) (tbV8 701) (tbV8 702) ⟨by omega, by omega, by omega⟩
          (fun y hy => hC2 y (Or.inr hy))
          (allFreeBelow_eq (tbV8 703) (termBelow_consO (termBelow_oneO 800) (tbV8 20)))
          ⟨hC2 30 (Or.inl (by omega)), hC2 31 (Or.inl (by omega)), hC2 32 (Or.inl (by omega))⟩
          ⟨by simp [Form.freeVars, consO_vars, Term.vars], by simp [Form.freeVars, consO_vars, Term.vars], by simp [Form.freeVars, consO_vars, Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_
        · refine useH (addO_unique (tbV8 700) (termBelow_zeroO 800) (tbV8 703) (tbV8 700)
            (addO_congr (tbV8 700) (tbV8 702) (tbV8 703) (tbV8 700) (termBelow_zeroO 800) (tbV8 703)
              (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
            (addO_congr (termBelow_consO (termBelow_oneO 800) (tbV8 12)) (termBelow_zeroO 800) (termBelow_consO (termBelow_oneO 800) (tbV8 12))
              (tbV8 700) (termBelow_zeroO 800) (tbV8 700)
              (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))) (eqRefl _) (eqSymm (andEL (andER (weakHead (weakHead assumeHead)))))
              (addO_zero_right (termBelow_oneO 800) (tbV8 12)))) fun hA1 => ?_
          refine useH (addO_unique (tbV8 12) (termBelow_zeroO 800) (tbV8 20) (tbV8 12)
            (addO_congr (tbV8 12) (tbV8 702) (tbV8 20) (tbV8 12) (termBelow_zeroO 800) (tbV8 20)
              (eqRefl _) (andER assumeHead) (eqRefl _) (weakHead assumeHead))
            (addO_zero_right_raw (tbV8 12) (weakHead (weakHead hRaw12)))) fun hA2 => ?_
          exact eqTrans hA1 (eqTrans (andEL (andER (weakHead (weakHead assumeHead)))) (consO_congr (eqRefl _) (eqSymm hA2)))
        · refine useH (addO_cons_ge (termBelow_oneO 800) (tbV8 12) (termBelow_zeroO 800) (tbV8 32) (tbV8 20)
            (orIR (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
            (addO_congr (tbV8 12) (tbV8 702) (tbV8 20) (tbV8 12) (termBelow_consO (termBelow_zeroO 800) (tbV8 32)) (tbV8 20)
              (eqRefl _) (andEL (andER assumeHead)) (eqRefl _) (weakHead assumeHead))) fun hAddG => ?_
          exact addO_unique (termBelow_consO (termBelow_oneO 800) (tbV8 12)) (termBelow_consO (termBelow_zeroO 800) (tbV8 32))
            (tbV8 703) (termBelow_consO (termBelow_oneO 800) (tbV8 20))
            (addO_congr (tbV8 700) (tbV8 702) (tbV8 703) (termBelow_consO (termBelow_oneO 800) (tbV8 12)) (termBelow_consO (termBelow_zeroO 800) (tbV8 32)) (tbV8 703)
              (andEL (andER (weakHead (weakHead assumeHead)))) (andEL (andER assumeHead)) (eqRefl _)
              (weakHead (weakHead (weakHead (weakHead assumeHead))))) hAddG) fun h703Eq => ?_
      -- Apply IH to (12, 701, 702, 20, 700)
      refine useH (allE 700 (.var 12) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
          (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
            (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))))) (termBelow_var (x := 12) (by omega)))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) fun hI1 => ?_
      simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
        cmpO_subst (x := 700) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
        show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (704 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at hI1
      have hI2 := allE 701 (.var 701) _ (safe_self 701 _) hI1; rw [form_subst_self] at hI2
      have hI3 := allE 702 (.var 702) _ (safe_self 702 _) hI2; rw [form_subst_self] at hI3
      have hI4 := allE 703 (.var 20) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
        (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
          (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))) (termBelow_var (by omega))) hI3
      simp only [Form.subst, repeatOmegaO_subst (x := 703) (Or.inl (by omega)), addO_subst (x := 703) (Or.inl (by omega)),
        cmpO_subst (x := 703) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
        show (704 : Nat) ≠ 703 by omega, show (0 : Nat) ≠ 703 by omega, show (12 : Nat) ≠ 703 by omega, show (701 : Nat) ≠ 703 by omega, show (702 : Nat) ≠ 703 by omega] at hI4
      have hI5 := allE 704 (.var 700) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))) (tbV8 700)) hI4
      simp only [Form.subst, repeatOmegaO_subst (x := 704) (Or.inl (by omega)), addO_subst (x := 704) (Or.inl (by omega)),
        cmpO_subst (x := 704) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 704 by omega, show (12 : Nat) ≠ 704 by omega, show (701 : Nat) ≠ 704 by omega, show (702 : Nat) ≠ 704 by omega, show (20 : Nat) ≠ 704 by omega] at hI5
      have hLt20 := impE (impE (impE (impE hI5 (weakHead hR12)) (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead)
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      exact ltO_congr (termBelow_consO (termBelow_oneO 800) (tbV8 20)) (termBelow_consO (termBelow_oneO 800) (tbV8 700))
        (tbV8 703) (tbV8 704) (eqSymm h703Eq) (eqSymm (weakHead h704Eq))
        (ltO_cons_intro_tail (termBelow_oneO 800) (tbV8 20) (tbV8 700) isRawE0_one hLt20)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
    (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) ?_)))))
  have h0 := allE_self 0 _ (ofDerives (Γ := []) hMain)
  have h1 := allE 700 (.var 1) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))))) (termBelow_var (by omega))) h0
  simp only [Form.subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)), addO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega, show (704 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
        (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)), addO_subst (x := 701) (Or.inl (by omega)),
    cmpO_subst (x := 701) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))))) (termBelow_var (by omega))) h2
  simp only [Form.subst, repeatOmegaO_subst (x := 702) (Or.inl (by omega)), addO_subst (x := 702) (Or.inl (by omega)),
    cmpO_subst (x := 702) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (validIndBound_safe_below (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))))) (termBelow_var (by omega))) h3
  simp only [Form.subst, repeatOmegaO_subst (x := 703) (Or.inl (by omega)), addO_subst (x := 703) (Or.inl (by omega)),
    cmpO_subst (x := 703) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (704 : Nat) ≠ 703 by omega, show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  have h5 := allE 704 (.var 5) _ (safe_of_boundIn_below (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
    (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _))))) (tbV8 5)) h4
  simp only [Form.subst, repeatOmegaO_subst (x := 704) (Or.inl (by omega)), addO_subst (x := 704) (Or.inl (by omega)),
    cmpO_subst (x := 704) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega, show (2 : Nat) ≠ 704 by omega, show (3 : Nat) ≠ 704 by omega, show (4 : Nat) ≠ 704 by omega] at h5
  exact h5

theorem repeatOmegaO_one_add_lt_succ {Γ : List Form} {k ωk m fm γ ωk1 : Term}
    (hk : TermBelow 800 k) (hωk : TermBelow 800 ωk) (hm : TermBelow 800 m) (hfm : TermBelow 800 fm)
    (hγ : TermBelow 800 γ) (hωk1 : TermBelow 800 ωk1)
    (h1 : Prov Γ (RepeatOmegaO oneO k ωk)) (h2 : Prov Γ (RepeatOmegaO zeroO m fm))
    (hadd : Prov Γ (AddO ωk fm γ)) (h3 : Prov Γ (RepeatOmegaO oneO (.succ k) ωk1)) :
    Prov Γ (LtO γ ωk1) := by
  have hi := inst012345 (Γ := Γ) repeatOmegaO_one_add_lt_succ_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)))))
    hk hωk hm hfm hγ hωk1
  simp (disch := omega) only [Form.subst, consO_subst,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 2) (Or.inl (by omega)), repeatOmegaO_subst (x := 3) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 4) (Or.inl (by omega)), repeatOmegaO_subst (x := 5) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 908) (Or.inr (by omega)), repeatOmegaO_subst (x := 909) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 910) (Or.inr (by omega)), repeatOmegaO_subst (x := 911) (Or.inr (by omega)),
    addO_subst (x := 0) (Or.inl (by omega)), addO_subst (x := 1) (Or.inl (by omega)),
    addO_subst (x := 2) (Or.inl (by omega)), addO_subst (x := 3) (Or.inl (by omega)),
    addO_subst (x := 4) (Or.inl (by omega)), addO_subst (x := 5) (Or.inl (by omega)),
    addO_subst (x := 906) (Or.inr (by omega)), addO_subst (x := 907) (Or.inr (by omega)),
    addO_subst (x := 908) (Or.inr (by omega)), addO_subst (x := 909) (Or.inr (by omega)),
    addO_subst (x := 910) (Or.inr (by omega)), addO_subst (x := 911) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 4) (Or.inl (by omega)), cmpO_subst (x := 5) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 910) (Or.inr (by omega)), cmpO_subst (x := 911) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hk, tb_sub_800 hωk, tb_sub_800 hm, tb_sub_800 hfm, tb_sub_800 hγ] at hi
  exact impE (impE (impE (impE hi h1) h2) hadd) h3

theorem repeatOmegaO_one_addOne_lt_succ {Γ : List Form} {k ωk γ ωk1 : Term}
    (hk : TermBelow 800 k) (hωk : TermBelow 800 ωk) (hγ : TermBelow 800 γ) (hωk1 : TermBelow 800 ωk1)
    (h1 : Prov Γ (RepeatOmegaO oneO k ωk)) (hadd : Prov Γ (AddO ωk oneO γ))
    (h2 : Prov Γ (RepeatOmegaO oneO (.succ k) ωk1)) : Prov Γ (LtO γ ωk1) :=
  repeatOmegaO_one_add_lt_succ hk hωk (termBelow_num 800 1) (termBelow_oneO 800) hγ hωk1 h1
    (repeatOmegaO_succ (termBelow_zeroO 800) (termBelow_zero 800) (termBelow_zeroO 800) (repeatOmegaO_zero (termBelow_zeroO 800)))
    hadd h2

/-- Concrete finite ordinals `finiteNum n := ω^0 * n`. -/
def finiteNum : Nat → Term
  | 0 => zeroO
  | n + 1 => consO zeroO (finiteNum n)

theorem termBelow_finiteNum (N n : Nat) : TermBelow N (finiteNum n) := by
  induction n with
  | zero => exact termBelow_zeroO N
  | succ k ih => exact termBelow_consO (termBelow_zeroO N) ih

theorem repeatOmegaO_zero_finiteNum {Γ : List Form} (n : Nat) :
    Prov Γ (RepeatOmegaO zeroO (.num n) (finiteNum n)) := by
  induction n with
  | zero => exact repeatOmegaO_zero (termBelow_zeroO 800)
  | succ k ih => exact repeatOmegaO_succ (termBelow_zeroO 800) (termBelow_num 800 k) (termBelow_finiteNum 800 k) ih

theorem isCNF_finiteNum {Γ : List Form} (n : Nat) : Prov Γ (IsCNF (finiteNum n)) :=
  repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_num 800 n) (termBelow_finiteNum 800 n) isCNF_zero (repeatOmegaO_zero_finiteNum n)

/-! ## 3. `NormLeP`, `WithinBoundP`, `StepBoundP`, and `withinBoundP_of_closeT` -/

theorem stepBoundP_mono {Γ : List Form} {p s s1 s2 : Term}
    (hp : TermBelow 800 p) (hs : TermBelow 800 s) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hle : Prov Γ (.le s1 s2)) (hsb : Prov Γ (StepBoundP p s s2)) : Prov Γ (StepBoundP p s s1) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.le (.var 2) (.var 3))
      (.imp (StepBoundP (.var 0) (.var 1) (.var 3)) (StepBoundP (.var 0) (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    refine exE3_low_head fb0 fb1 fb2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega))) (ctxFreeBelow_nil 10))
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, Term.num, ↓reduceIte, if_neg]
    refine exI_list_b [fb0, fb1, fb2] [.var 10, .var 11, .var 12] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) ?_
    simp (disch := omega) only [substTerms, form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, Term.num, ↓reduceIte, if_neg]
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (leTransCtx (weakHead assumeHead) (andER (andER assumeHead))))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (stepBoundP_boundIn _ _ _) (stepBoundP_boundIn _ _ _)))
    hp hs hs1 hs2
  simp (disch := omega) only [Form.subst, subst_le,
    stepBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), stepBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    stepBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)), stepBoundP_subst (z := 3) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), stepBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    stepBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)), stepBoundP_subst (z := 909) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hs, tb_sub_800 hs1] at hi
  exact impE (impE hi hle) hsb

theorem stepBoundP_self_of_normLeP {Γ : List Form} {p α s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hn : Prov Γ (NormLeP p α s)) : Prov Γ (StepBoundP p s s) :=
  stepBoundP_mono hp hs hs (termBelow_succ hs) (leOfLt (ltSuccSelf s)) (stepBoundP_succ_of_normLeP hp ha hs hn)

theorem withinBoundP_of_le {Γ : List Form} {p s m n : Term}
    (hp : TermBelow 800 p) (hs : TermBelow 800 s) (hm : TermBelow 800 m) (hn : TermBelow 800 n)
    (hle : Prov Γ (.le m n)) (hw : Prov Γ (WithinBoundP p s n)) : Prov Γ (WithinBoundP p s m) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.le (.var 2) (.var 3))
      (.imp (WithinBoundP (.var 0) (.var 1) (.var 3)) (WithinBoundP (.var 0) (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    refine exE3_low_head fb0 fb1 fb2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega))) (ctxFreeBelow_nil 10))
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, if_neg]
    refine exI_list_b [fb0, fb1, fb2] [.var 10, .var 11, .var 12] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) ?_
    simp (disch := omega) only [substTerms, form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, if_neg]
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (leTransCtx (weakHead assumeHead) (andER (andER assumeHead))))
  have hi := inst0123 (Γ := Γ) hClosed (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (withinBoundP_boundIn _ _ _) (withinBoundP_boundIn _ _ _)))
    hp hs hm hn
  simp (disch := omega) only [Form.subst, subst_le,
    withinBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 3) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    withinBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 909) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hs, tb_sub_800 hm] at hi
  exact impE (impE hi hle) hw

theorem stepBoundP_add3_of_withinBoundP {Γ : List Form} {p s n : Term}
    (hp : TermBelow 800 p) (hs : TermBelow 800 s) (hn : TermBelow 800 n)
    (hw : Prov Γ (WithinBoundP p s n)) : Prov Γ (StepBoundP p s (.add s (.mul (.num 3) n))) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (WithinBoundP (.var 0) (.var 1) (.var 2))
      (StepBoundP (.var 0) (.var 1) (.add (.var 1) (.mul (.num 3) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI ?_)))
    refine exE3_low_head fb0 fb1 fb2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
      (ctxFreeBelow_nil 10)
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 1) (.add (.var 1) (.mul (.num 3) (.var 2))) z hz with h | h | h <;> simp [Term.vars, Term.num] at h <;> omega)
      (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, if_neg]
    refine exI_list_b [fb0, fb1, fb2] [.var 10, .var 11, .var 12] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) ?_
    simp (disch := omega) only [substTerms, form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, Term.num, ↓reduceIte, if_neg]
    refine useH (leTransCtx (leTransCtx (leOfLt (ltSuccSelf (.var 1))) (leOfLt (ltSuccSelf (.succ (.var 1)))))
        (leTransCtx
          (leRwL _ (eqTrans (mulSucc (.succ (.succ (.var 1))) .zero) (eqTrans (congrAddL _ (mulZero _)) (zeroAdd _)))
            (mulLeMulL (.succ (.succ (.var 1))) (succLeOfLt (zeroLtSucc (.succ (.var 11))))))
          (leOfLt (pow2O_gt (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 1))) (termBelow_succ (termBelow_succ (tbV8 11)))) (tbV8 12) (andEL (andER assumeHead)))))) fun hSLeB => ?_
    refine useH (eqTrans (addComm (.var 12) (.mul (.num 3) (.var 12))) (eqSymm (succMul (.num 3) (.var 12)))) fun h4B => ?_
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead))
      (leTransCtx (leTransCtx (addLeAddR (.mul (.num 3) (.var 2)) hSLeB) (addLeAddL (.var 12) (mulLeMulL (.num 3) (andER (andER assumeHead)))))
        (leRwL _ (eqSymm h4B) (mulLeMulR (.var 12) (numLe (m := 4) (n := 8) (by omega))))))
  have hi := inst012 (Γ := Γ) hClosed (allBoundIn_imp (withinBoundP_boundIn _ _ _) (stepBoundP_boundIn _ _ _)) hp hs hn
  simp (disch := omega) only [Form.subst,
    withinBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    withinBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    stepBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), stepBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    stepBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    stepBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), stepBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    stepBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, Term.num, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hs] at hi
  exact impE hi hw

theorem stepBoundP_add_of_withinBoundP {Γ : List Form} {p s n : Term}
    (hp : TermBelow 800 p) (hs : TermBelow 800 s) (hn : TermBelow 800 n)
    (hw : Prov Γ (WithinBoundP p s n)) : Prov Γ (StepBoundP p s (.add s n)) :=
  stepBoundP_mono hp hs (termBelow_add hs hn) (termBelow_add hs (termBelow_mul (termBelow_num 800 3) hn))
    (addLeAddL s (leRwL _ (eqTrans (succMul .zero n) (eqTrans (congrAddL _ (zeroMul n)) (zeroAdd n))) (mulLeMulR n (numLe (m := 1) (n := 3) (by omega)))))
    (stepBoundP_add3_of_withinBoundP hp hs hn hw)

/-- Key term-evaluation bound: if `p = pairT ctx cap`, `EnvBound env s`, `CloseT env t (constF n)`,
    and `t ≤ cap`, then `WithinBoundP p s n`. -/
theorem withinBoundP_of_closeT {Γ : List Form} {ctx cap env t s n : Term}
    (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (henv : TermBelow 800 env)
    (ht : TermBelow 800 t) (hs : TermBelow 800 s) (hn : TermBelow 800 n)
    (heb : Prov Γ (EnvBound env s)) (hc : Prov Γ (CloseT env t (constF n))) (hle : Prov Γ (.le t cap)) :
    Prov Γ (WithinBoundP (pairT ctx cap) s n) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (EnvBound (.var 2) (.var 4)) (.imp (CloseT (.var 2) (.var 3) (constF (.var 5))) (.imp (.le (.var 3) (.var 1))
        (WithinBoundP (pairT (.var 0) (.var 1)) (.var 4) (.var 5))))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
      (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
    have hCtx6 : CtxFreeBelow 6 [.le (.var 3) (.var 1), CloseT (.var 2) (.var 3) (constF (.var 5)), EnvBound (.var 2) (.var 4)] :=
      ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_horn closeTBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_constF (termBelow_var (by omega)))))
          (ctxFreeBelow_cons (allFreeBelow_horn envBoundBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 6)))
    have hG6 : AllFreeBelow 6 (WithinBoundP (pairT (.var 0) (.var 1)) (.var 4) (.var 5)) := fun z hz => by
      rcases withinBoundP_freeVars (pairT (.var 0) (.var 1)) (.var 4) (.var 5) z hz with h | h | h
      · simp [pairT_vars, Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
    refine cut (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 4))) (tbV8 3)))
      (exE1_low_head (N := 10) hv0 10 (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) (ctxFreeBelow_mono (by omega) hCtx6) (allFreeBelow_mono (by omega) hG6)
        (allFreeBelow_ex fun z hz => by
          have := (pairT_vars _ _ z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
          simp only [Term.vars, List.mem_append, List.mem_singleton] at this; rcases this with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) ?_)
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (4 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega]
    have hCtx11 : CtxFreeBelow 11 (Pow2O (.mul (.succ (.succ (.var 4))) (.var 3)) (.var 10) :: [.le (.var 3) (.var 1), CloseT (.var 2) (.var 3) (constF (.var 5)), EnvBound (.var 2) (.var 4)]) :=
      ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_succ (termBelow_succ (termBelow_var (by omega)))) (termBelow_var (by omega))) (termBelow_var (by omega)))) (ctxFreeBelow_mono (by omega) hCtx6)
    refine cut (pow2O_total (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 4))) (termBelow_succ (termBelow_succ (tbV8 1)))))
      (exE1_low_head (N := 11) hv0 11 (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _) hCtx11 (allFreeBelow_mono (by omega) hG6)
        (allFreeBelow_ex fun z hz => by
          have := (pairT_vars _ _ z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
          simp only [Term.vars, List.mem_append, List.mem_singleton] at this; rcases this with (rfl | rfl) | rfl; exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inl rfl) ?_)
    simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (4 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
    refine useH (closeT_eval_bound (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) (tbV8 10)
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead)) fun hBound => ?_
    refine useH (pow2O_mono
      (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 4))) (tbV8 3))
      (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 4))) (termBelow_succ (termBelow_succ (tbV8 1))))
      (tbV8 10) (tbV8 11)
      (mulLeMulL (.succ (.succ (.var 4))) (leTransCtx (weakHead (weakHead assumeHead)) (leTransCtx (leOfLt (ltSuccSelf (.var 1))) (leOfLt (ltSuccSelf (.succ (.var 1)))))))
      (weakHead assumeHead) assumeHead) fun hMono => ?_
    refine exI_list_b [fb0, fb1, fb2] [.var 0, .var 1, .var 11] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) ?_
    simp (disch := omega) only [substTerms, form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, if_neg]
    exact andI (eqRefl _) (andI assumeHead
      (leTransCtx (leTransCtx (leOfLt (ltSuccSelf (.var 5))) (leOfLt (ltSuccSelf (.succ (.var 5))))) (leTransCtx hBound hMono)))
  have hi := inst012345 (Γ := Γ) hClosed
    (allBoundIn_imp (envBound_boundIn _ _) (allBoundIn_imp (closeT_boundIn _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (withinBoundP_boundIn _ _ _))))
    hctx hcap henv ht hs hn
  simp (disch := omega) only [Form.subst, subst_le, Code.pairT_subst, tagT_subst,
    envBound_subst (z := 0) (Or.inl (by omega)), envBound_subst (z := 1) (Or.inl (by omega)), envBound_subst (z := 2) (Or.inl (by omega)),
    envBound_subst (z := 3) (Or.inl (by omega)), envBound_subst (z := 4) (Or.inl (by omega)), envBound_subst (z := 5) (Or.inl (by omega)),
    envBound_subst (z := 906) (Or.inr (by omega)), envBound_subst (z := 907) (Or.inr (by omega)), envBound_subst (z := 908) (Or.inr (by omega)),
    envBound_subst (z := 909) (Or.inr (by omega)), envBound_subst (z := 910) (Or.inr (by omega)), envBound_subst (z := 911) (Or.inr (by omega)),
    closeT_subst (z := 0) (Or.inl (by omega)), closeT_subst (z := 1) (Or.inl (by omega)), closeT_subst (z := 2) (Or.inl (by omega)),
    closeT_subst (z := 3) (Or.inl (by omega)), closeT_subst (z := 4) (Or.inl (by omega)), closeT_subst (z := 5) (Or.inl (by omega)),
    closeT_subst (z := 906) (Or.inr (by omega)), closeT_subst (z := 907) (Or.inr (by omega)), closeT_subst (z := 908) (Or.inr (by omega)),
    closeT_subst (z := 909) (Or.inr (by omega)), closeT_subst (z := 910) (Or.inr (by omega)), closeT_subst (z := 911) (Or.inr (by omega)),
    withinBoundP_subst (z := 0) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 1) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 2) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 3) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 4) (by omega) (by omega) (by omega) (Or.inl (by omega)), withinBoundP_subst (z := 5) (by omega) (by omega) (by omega) (Or.inl (by omega)),
    withinBoundP_subst (z := 906) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 907) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    withinBoundP_subst (z := 908) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 909) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    withinBoundP_subst (z := 910) (by omega) (by omega) (by omega) (Or.inr (by omega)), withinBoundP_subst (z := 911) (by omega) (by omega) (by omega) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hctx, tb_sub_800 hcap, tb_sub_800 henv, tb_sub_800 ht, tb_sub_800 hs] at hi
  exact impE (impE (impE hi heb) hc) hle

end PAKit.Buchholz

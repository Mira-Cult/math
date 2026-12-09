import Stair28ToHardy.CycleCandPA

/-!
# Radix-7 Tape Operations Inside `BeeperPA.Spec.PA`

Defines Horn predicates directly on radix-7 encoded half-tapes (avoiding `List Ink`
overhead): `Nz7`, `Data7`, `PreData7`, `PushRun`, `Push7`, `Salvage7`, `Paint7Rev`,
`Rev7Acc`, `Rev7`, and `XCount7`, together with structural radix-7 induction combinators
(`nz7_ind_fn*`, `data7_ind_fn*`, `preData7_ind_fn*`) powered by `tail_lt_push7T`.
-/
namespace Stair28ToHardy.RadixOpsPA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. Term Helpers & Structural Horn Validity for Radix-7 Terms -/

theorem push7T_subst (d t : Term) (x : Nat) (s : Term) :
    (push7T d t).subst x s = push7T (d.subst x s) (t.subst x s) := by
  simp only [push7T, radix, Term.subst, term_subst_num]

theorem push7_subst (d : Nat) (t : Term) (x : Nat) (s : Term) :
    (push7 d t).subst x s = push7 d (t.subst x s) := by
  simp only [push7, radix, Term.subst, term_subst_num]

theorem not_mem_push7T {u : Nat} {d t : Term} (hd : u ∉ d.vars) (ht : u ∉ t.vars) :
    u ∉ (push7T d t).vars := by
  intro hm
  simp only [push7T, radix, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, false_or] at hm
  exact hm.elim hd ht

theorem not_mem_push7 {u d : Nat} {t : Term} (ht : u ∉ t.vars) :
    u ∉ (push7 d t).vars :=
  not_mem_push7T (by rw [term_vars_num]; simp) ht

theorem push7T_congr {Γ : List Form} {a1 b1 a2 b2 : Term}
    (ha : Prov Γ (.eq a1 a2)) (hb : Prov Γ (.eq b1 b2)) :
    Prov Γ (.eq (push7T a1 b1) (push7T a2 b2)) :=
  congrAdd ha (congrMulR radix hb)

theorem push7_congr {Γ : List Form} (d : Nat) {b1 b2 : Term}
    (hb : Prov Γ (.eq b1 b2)) : Prov Γ (.eq (push7 d b1) (push7 d b2)) :=
  push7T_congr (eqRefl (.num d)) hb

theorem mem_tup3_vars {a b c : Term} {u : Nat} (h : u ∈ (tup3 a b c).vars) :
    u ∈ a.vars ∨ u ∈ b.vars ∨ u ∈ c.vars := by
  rcases (pairT_vars a (pairT b c) u).mp h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((pairT_vars b c u).mp h2)

theorem mem_tup4_vars {a b c d : Term} {u : Nat} (h : u ∈ (tup4 a b c d).vars) :
    u ∈ a.vars ∨ u ∈ b.vars ∨ u ∈ c.vars ∨ u ∈ d.vars := by
  rcases (pairT_vars a (tup3 b c d) u).mp h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (mem_tup3_vars h2)

theorem tup3_subst (a b c : Term) (x : Nat) (s : Term) :
    (tup3 a b c).subst x s = tup3 (a.subst x s) (b.subst x s) (c.subst x s) := by
  simp only [tup3, pairT_subst]

theorem tup4_subst (a b c d : Term) (x : Nat) (s : Term) :
    (tup4 a b c d).subst x s = tup4 (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s) := by
  simp only [tup4, pairT_subst]

theorem num_lt_radix {Γ : List Form} {d : Nat} (hd : d < 7) : Prov Γ (.lt (.num d) radix) :=
  lt_num_of_lt hd

theorem zero_lt_num {Γ : List Form} {d : Nat} (hd : 0 < d) : Prov Γ (.lt .zero (.num d)) :=
  lt_num_of_lt hd

/-! ## 2. `Nz7`, `Data7`, and `PreData7` -/

/-- `Nz7 xs`: every radix-7 digit of `xs` is strictly between `0` and `7` (`1..6`). -/
def nz7Body : HornBody :=
  .or (.pure (.eq (.var hornV) .zero))
      (.ex hv0 (.ex hv1
        (.and (.pure (.and (.eq (.var hornV) (push7T (.var hv0) (.var hv1)))
                           (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
              (.req (.var hv1)))))

theorem nz7Body_valid : nz7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide), by decide, by decide, by decide,
   by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Nz7 (xs : Term) : Form := hornDerivable nz7Body xs

theorem nz7_boundIn (xs : Term) : AllBoundIn 800 906 (Nz7 xs) := hornDerivable_boundIn nz7Body_valid xs
theorem nz7_freeVars (xs : Term) (u : Nat) (h : u ∈ (Nz7 xs).freeVars) : u ∈ xs.vars := hornDerivable_freeVars nz7Body_valid xs u h
theorem nz7_not_free {xs : Term} {u : Nat} (h : u ∉ xs.vars) : u ∉ (Nz7 xs).freeVars := fun hm => h (nz7_freeVars xs u hm)
theorem nz7_subst (xs : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Nz7 xs).subst v s = Nz7 (xs.subst v s) := hornDerivable_subst nz7Body_valid xs hv s

private theorem nz7_eval_subst (t : Term) :
    (nz7Body.eval (hornDerivable nz7Body)).subst hornV t =
    .or (.eq t .zero)
        (.ex hv0 (.ex hv1 (.and (.and (.eq t (push7T (.var hv0) (.var hv1)))
                                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                                (Nz7 (.var hv1))))) := by
  change (Form.or (.eq (.var hornV) .zero)
    (.ex hv0 (.ex hv1 (.and (.and (.eq (.var hornV) (push7T (.var hv0) (.var hv1)))
                                  (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                            (hornDerivable nz7Body (.var hv1)))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, push7T_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst nz7Body_valid (.var hv1) (x := hornV) (Or.inl (by decide)), radix, term_subst_num]
  rfl

theorem nz7_congr {Γ : List Form} {a b : Term} (ha : TermOutside 900 906 a) (hb : TermOutside 900 906 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (Nz7 a)) : Prov Γ (Nz7 b) :=
  hornDerivable_congr_any nz7Body_valid ha hb heq h

theorem nz7_nil {Γ : List Form} : Prov Γ (Nz7 .zero) := by
  apply horn_intro nz7Body_valid (termBelow_zero 800)
  rw [nz7_eval_subst]; exact orIL (eqRefl .zero)

theorem nz7_cons {Γ : List Form} {d t : Term} (hd : TermBelow 800 d) (ht : TermBelow 800 t)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix)) (hT : Prov Γ (Nz7 t)) :
    Prov Γ (Nz7 (push7T d t)) := by
  apply horn_intro nz7Body_valid (termBelow_push7T hd ht)
  rw [nz7_eval_subst]
  refine orIR ?_
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (nz7_boundIn _))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte,
    push7T_subst, nz7_subst _ hv0 (Or.inl (by decide)), Term.subst, radix, term_subst_num,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 d (termBelow_not_mem ht (by omega))]
  refine exI_below hv1 t _ (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (nz7_boundIn _)) ht ?_
  simp only [Form.subst, push7T_subst, nz7_subst _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_num, ↓reduceIte,
    term_subst_of_not_free d hv1 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) hT

theorem nz7_cons_num {Γ : List Form} {d : Nat} (h1 : 0 < d) (h2 : d < 7) {t : Term}
    (ht : TermBelow 800 t) (hT : Prov Γ (Nz7 t)) : Prov Γ (Nz7 (push7 d t)) :=
  nz7_cons (termBelow_num 800 d) ht (zero_lt_num h1) (num_lt_radix h2) hT

/-- Case eliminator for `Nz7 xs`: either `xs = 0` or `xs = push7T d t ∧ 0 < d < 7 ∧ Nz7 t`. -/
theorem nz7_cases {Γ : List Form} (dV tV : Nat) {xs : Term} {G : Form}
    (hdV : dV < 800) (htV : tV < 800) (hne : dV ≠ tV)
    (hxs : TermBelow 800 xs) (hd_xs : dV ∉ xs.vars) (ht_xs : tV ∉ xs.vars)
    (hdΓ : FreshInCtx dV Γ) (htΓ : FreshInCtx tV Γ)
    (hdG : dV ∉ G.freeVars) (htG : tV ∉ G.freeVars)
    (hNz : Prov Γ (Nz7 xs))
    (hNil : Prov (.eq xs .zero :: Γ) G)
    (hCons : Prov (.and (.and (.eq xs (push7T (.var dV) (.var tV)))
                              (.and (.lt .zero (.var dV)) (.lt (.var dV) radix)))
                        (Nz7 (.var tV)) :: Γ) G) :
    Prov Γ G := by
  have he := horn_elim nz7Body_valid hxs hNz
  rw [nz7_eval_subst] at he
  let exB := Form.ex dV (.ex tV (.and (.and (.eq xs (push7T (.var dV) (.var tV)))
    (.and (.lt .zero (.var dV)) (.lt (.var dV) radix))) (Nz7 (.var tV))))
  have hConv : Prov Γ (.or (.eq xs .zero) exB) := by
    refine orE he (orIL assumeHead) (orIR ?_)
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u
        [.ex hv0 (.ex hv1 (.and (.and (.eq xs (push7T (.var hv0) (.var hv1)))
          (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Nz7 (.var hv1))))] := fun u hlo hhi =>
      freshInCtx_cons (by
        by_cases h0 : u = hv0
        · subst h0; exact not_mem_freeVars_ex_self hv0 _
        · exact not_mem_freeVars_ex (Or.inr (by
            have h1 : u = hv1 := by omega
            subst h1; exact not_mem_freeVars_ex_self hv1 _))) (freshInCtx_nil _)
    have hNF : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ exB.freeVars := fun u hlo hhi =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
        (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (termBelow_not_mem hxs (by omega))
            (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and
            (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))))))
    have hClosed : Prov [] (.imp (.ex hv0 (.ex hv1 (.and (.and (.eq xs (push7T (.var hv0) (.var hv1)))
        (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Nz7 (.var hv1))))) exB) := by
      refine impI (exE2 hv0 hv1 (hFr hv0 (by omega) (by omega)) (hFr hv1 (by omega) (by omega))
        (hNF hv0 (by omega) (by omega)) (hNF hv1 (by omega) (by omega)) assumeHead ?_)
      let b0 := Form.and (.and (.eq xs (push7T (.var hv0) (.var hv1)))
        (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Nz7 (.var hv1))
      let Δ0 := [b0, .ex hv0 (.ex hv1 b0)]
      have hFrU : ∀ u, u < 800 → u ∉ xs.vars → FreshInCtx u Δ0 := fun u hu huxs => by
        have hb : u ∉ b0.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair huxs (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and
            (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))
        exact freshInCtx_cons hb (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb)))) (freshInCtx_nil _))
      refine exE dV (hFrU dV hdV hd_xs) (not_mem_freeVars_ex_self dV _) (ex_eq_var dV (.var hv0) (by simp [Term.vars]; omega)) ?_
      refine exE tV (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrU tV htV ht_xs))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self tV _))) (ex_eq_var tV (.var hv1) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var tV) (.var hv1) :: Form.eq (.var dV) (.var hv0) :: Δ0
      have hB : Prov Δ1 b0 := weakHead (weakHead assumeHead)
      have hEqX : Prov Δ1 (.eq xs (push7T (.var dV) (.var tV))) :=
        eqTrans (andEL (andEL hB)) (push7T_congr (eqSymm (weakHead assumeHead)) (eqSymm assumeHead))
      have hPos : Prov Δ1 (.lt .zero (.var dV)) := ltRwR .zero (eqSymm (weakHead assumeHead)) (andEL (andER (andEL hB)))
      have hLt : Prov Δ1 (.lt (.var dV) radix) := ltRwL radix (eqSymm (weakHead assumeHead)) (andER (andER (andEL hB)))
      have hNzT : Prov Δ1 (Nz7 (.var tV)) := nz7_congr (to900v hv1) (to900 (termBelow_var htV)) (eqSymm assumeHead) (andER hB)
      exact exI_self dV _ (exI_self tV _ (andI (andI hEqX (andI hPos hLt)) hNzT))
    exact impE (ofDerives hClosed) assumeHead
  refine orE hConv hNil ?_
  exact exE2 dV tV (freshInCtx_cons (not_mem_freeVars_ex_self dV _) hdΓ)
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self tV _))) htΓ) hdG htG assumeHead
    (weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)) hCons)

theorem nz7_elim_cons {Γ : List Form} {d t : Term} (hd : TermBelow 800 d) (ht : TermBelow 800 t)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hNz : Prov Γ (Nz7 (push7T d t))) : Prov Γ (Nz7 t) := by
  have hClosed : Prov [] (.all 700 (.all 710 (.imp (.lt .zero (.var 700))
      (.imp (.lt (.var 700) radix) (.imp (Nz7 (push7T (.var 700) (.var 710))) (Nz7 (.var 710))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
    let Δ0 := [Nz7 (push7T (.var 700) (.var 710)), .lt (.var 700) radix, .lt .zero (.var 700)]
    have hFr : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (nz7_not_free (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _)))
    refine nz7_cases 620 621 (by decide) (by decide) (by decide) (termBelow_push7T (tbv 700) (tbv 710))
      (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars]))
      (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega))
      (nz7_not_free (by simp [Term.vars])) (nz7_not_free (by simp [Term.vars])) assumeHead ?_ ?_
    · exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead assumeHead)))) assumeHead)
    · let Δ1 := Form.and (.and (.eq (push7T (.var 700) (.var 710)) (push7T (.var 620) (.var 621)))
          (.and (.lt .zero (.var 620)) (.lt (.var 620) radix))) (Nz7 (.var 621)) :: Δ0
      have hLt700 : Prov Δ1 (.lt (.var 700) radix) := weakHead (weakHead assumeHead)
      have hLt620 : Prov Δ1 (.lt (.var 620) radix) := andER (andER (andEL assumeHead))
      have hEqP : Prov Δ1 (.eq (push7T (.var 700) (.var 710)) (push7T (.var 620) (.var 621))) := andEL (andEL assumeHead)
      have hInj := push7T_inj hLt700 hLt620 hEqP
      exact nz7_congr (to900v 621) (to900v 710) (eqSymm (andER hInj)) (andER assumeHead)
  have hI := inst_closed_fn2 (Γ := Γ)
    (fun a b => .imp (.lt .zero a) (.imp (.lt a radix) (.imp (Nz7 (push7T a b)) (Nz7 b))))
    (fun _ _ => allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (nz7_boundIn _) (nz7_boundIn _))))
    (fun _ _ x hx _ => by
      simp only [Form.subst, push7T_subst, nz7_subst _ x (by omega), radix, term_subst_num, Term.subst])
    hd ht hClosed
  exact impE (impE (impE hI hpos) hlt) hNz

/-! ### `Data7` (digits `dX = 2`, `dP = 5`) -/

def data7Body : HornBody :=
  .or (.pure (.eq (.var hornV) .zero))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (push7 dX (.var hv0)))) (.req (.var hv0))))
       (.ex hv0 (.and (.pure (.eq (.var hornV) (push7 dP (.var hv0)))) (.req (.var hv0)))))

theorem data7Body_valid : data7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Data7 (xs : Term) : Form := hornDerivable data7Body xs

theorem data7_boundIn (xs : Term) : AllBoundIn 800 906 (Data7 xs) := hornDerivable_boundIn data7Body_valid xs
theorem data7_freeVars (xs : Term) (u : Nat) (h : u ∈ (Data7 xs).freeVars) : u ∈ xs.vars := hornDerivable_freeVars data7Body_valid xs u h
theorem data7_not_free {xs : Term} {u : Nat} (h : u ∉ xs.vars) : u ∉ (Data7 xs).freeVars := fun hm => h (data7_freeVars xs u hm)
theorem data7_subst (xs : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Data7 xs).subst v s = Data7 (xs.subst v s) := hornDerivable_subst data7Body_valid xs hv s

private theorem data7_eval_subst (t : Term) :
    (data7Body.eval (hornDerivable data7Body)).subst hornV t =
    .or (.eq t .zero)
    (.or (.ex hv0 (.and (.eq t (push7 dX (.var hv0))) (Data7 (.var hv0))))
         (.ex hv0 (.and (.eq t (push7 dP (.var hv0))) (Data7 (.var hv0))))) := by
  change (Form.or (.eq (.var hornV) .zero)
    (.or (.ex hv0 (.and (.eq (.var hornV) (push7 dX (.var hv0))) (hornDerivable data7Body (.var hv0))))
         (.ex hv0 (.and (.eq (.var hornV) (push7 dP (.var hv0))) (hornDerivable data7Body (.var hv0)))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, ↓reduceIte, hornDerivable_subst data7Body_valid (.var hv0) (x := hornV) (Or.inl (by decide))]
  rfl

theorem data7_congr {Γ : List Form} {a b : Term} (ha : TermOutside 900 906 a) (hb : TermOutside 900 906 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (Data7 a)) : Prov Γ (Data7 b) :=
  hornDerivable_congr_any data7Body_valid ha hb heq h

theorem data7_nil {Γ : List Form} : Prov Γ (Data7 .zero) := by
  apply horn_intro data7Body_valid (termBelow_zero 800)
  rw [data7_eval_subst]; exact orIL (eqRefl .zero)

theorem data7_cons_X {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (hT : Prov Γ (Data7 t)) :
    Prov Γ (Data7 (push7 dX t)) := by
  apply horn_intro data7Body_valid (termBelow_push7 dX ht)
  rw [data7_eval_subst]
  refine orIR (orIL (exI_below hv0 t _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (data7_boundIn _)) ht ?_))
  simp only [Form.and, Form.subst, push7_subst, data7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) hT

theorem data7_cons_P {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (hT : Prov Γ (Data7 t)) :
    Prov Γ (Data7 (push7 dP t)) := by
  apply horn_intro data7Body_valid (termBelow_push7 dP ht)
  rw [data7_eval_subst]
  refine orIR (orIR (exI_below hv0 t _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (data7_boundIn _)) ht ?_))
  simp only [Form.and, Form.subst, push7_subst, data7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) hT

theorem data7_cases {Γ : List Form} (tV : Nat) {xs : Term} {G : Form}
    (htV : tV < 800) (hxs : TermBelow 800 xs) (ht_xs : tV ∉ xs.vars)
    (htΓ : FreshInCtx tV Γ) (htG : tV ∉ G.freeVars)
    (hD : Prov Γ (Data7 xs))
    (hNil : Prov (.eq xs .zero :: Γ) G)
    (hX : Prov (.and (.eq xs (push7 dX (.var tV))) (Data7 (.var tV)) :: Γ) G)
    (hP : Prov (.and (.eq xs (push7 dP (.var tV))) (Data7 (.var tV)) :: Γ) G) :
    Prov Γ G := by
  have he := horn_elim data7Body_valid hxs hD
  rw [data7_eval_subst] at he
  have hConv : ∀ (d : Nat), Prov [] (.imp (.ex hv0 (.and (.eq xs (push7 d (.var hv0))) (Data7 (.var hv0))))
      (.ex tV (.and (.eq xs (push7 d (.var tV))) (Data7 (.var tV))))) := fun d => by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hxs (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)))
        (data7_not_free (by simp [Term.vars]; omega))))) assumeHead ?_)
    let b0 := Form.and (.eq xs (push7 d (.var hv0))) (Data7 (.var hv0))
    have hb0 : tV ∉ b0.freeVars := not_mem_freeVars_and
      (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega)))
      (data7_not_free (by simp [Term.vars]; omega))
    refine exE tV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self tV _) (ex_eq_var tV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self tV _ (andI (eqTrans (andEL (weakHead assumeHead)) (push7_congr d (eqSymm assumeHead)))
      (data7_congr (to900v hv0) (to900 (termBelow_var htV)) (eqSymm assumeHead) (andER (weakHead assumeHead))))
  refine orE he hNil (orE assumeHead ?_ ?_)
  · refine exE tV (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))
      (freshInCtx_cons (not_mem_freeVars_or
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))) htΓ))
      htG (impE (ofDerives (hConv dX)) assumeHead) ?_
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) hX
  · refine exE tV (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))
      (freshInCtx_cons (not_mem_freeVars_or
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))))) htΓ))
      htG (impE (ofDerives (hConv dP)) assumeHead) ?_
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) hP

theorem data7_to_nz7 {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) (hD : Prov Γ (Data7 xs)) :
    Prov Γ (Nz7 xs) := by
  have hS : Prov Γ (.imp (Data7 xs) (Nz7 xs)) :=
    strong_ind_fn0 (fun a => .imp (Data7 a) (Nz7 a))
      (fun _ => allBoundIn_imp (data7_boundIn _) (nz7_boundIn _))
      (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), nz7_subst _ v (by omega)])
      (by
        refine impI ?_
        let IH := Form.bAll 709 (.var 700) (.imp (Data7 (.var 709)) (Nz7 (.var 709)))
        have hFr : FreshInCtx 620 [Data7 (.var 700), IH] :=
          freshInCtx_cons (data7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_imp (data7_not_free (by simp [Term.vars])) (nz7_not_free (by simp [Term.vars]))⟩))
              (freshInCtx_nil _))
        refine data7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) hFr (nz7_not_free (by simp [Term.vars])) assumeHead ?_ ?_ ?_
        · exact nz7_congr (to900 tb0) (to900v 700) (eqSymm assumeHead) nz7_nil
        · have hlt : Prov (.and (.eq (.var 700) (push7 dX (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dX) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (Nz7 a))
            (fun _ => allBoundIn_imp (data7_boundIn _) (nz7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), nz7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact nz7_congr (to900 (termBelow_push7 dX (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (nz7_cons_num (by decide) (by decide) (tbv 620) hIH)
        · have hlt : Prov (.and (.eq (.var 700) (push7 dP (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (Nz7 a))
            (fun _ => allBoundIn_imp (data7_boundIn _) (nz7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), nz7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact nz7_congr (to900 (termBelow_push7 dP (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (nz7_cons_num (by decide) (by decide) (tbv 620) hIH))
      hxs
  exact impE hS hD

/-! ### `PreData7` (digits `dX = 2`, `dP = 5`, `dO = 4`) -/

def preData7Body : HornBody :=
  .or (.pure (.eq (.var hornV) .zero))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (push7 dX (.var hv0)))) (.req (.var hv0))))
  (.or (.ex hv0 (.and (.pure (.eq (.var hornV) (push7 dP (.var hv0)))) (.req (.var hv0))))
       (.ex hv0 (.and (.pure (.eq (.var hornV) (push7 dO (.var hv0)))) (.req (.var hv0))))))

theorem preData7Body_valid : preData7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   ⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def PreData7 (xs : Term) : Form := hornDerivable preData7Body xs

theorem preData7_boundIn (xs : Term) : AllBoundIn 800 906 (PreData7 xs) := hornDerivable_boundIn preData7Body_valid xs
theorem preData7_freeVars (xs : Term) (u : Nat) (h : u ∈ (PreData7 xs).freeVars) : u ∈ xs.vars := hornDerivable_freeVars preData7Body_valid xs u h
theorem preData7_not_free {xs : Term} {u : Nat} (h : u ∉ xs.vars) : u ∉ (PreData7 xs).freeVars := fun hm => h (preData7_freeVars xs u hm)
theorem preData7_subst (xs : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (PreData7 xs).subst v s = PreData7 (xs.subst v s) := hornDerivable_subst preData7Body_valid xs hv s

private theorem preData7_eval_subst (t : Term) :
    (preData7Body.eval (hornDerivable preData7Body)).subst hornV t =
    .or (.eq t .zero)
    (.or (.ex hv0 (.and (.eq t (push7 dX (.var hv0))) (PreData7 (.var hv0))))
    (.or (.ex hv0 (.and (.eq t (push7 dP (.var hv0))) (PreData7 (.var hv0))))
         (.ex hv0 (.and (.eq t (push7 dO (.var hv0))) (PreData7 (.var hv0)))))) := by
  change (Form.or (.eq (.var hornV) .zero)
    (.or (.ex hv0 (.and (.eq (.var hornV) (push7 dX (.var hv0))) (hornDerivable preData7Body (.var hv0))))
    (.or (.ex hv0 (.and (.eq (.var hornV) (push7 dP (.var hv0))) (hornDerivable preData7Body (.var hv0))))
         (.ex hv0 (.and (.eq (.var hornV) (push7 dO (.var hv0))) (hornDerivable preData7Body (.var hv0))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, ↓reduceIte, hornDerivable_subst preData7Body_valid (.var hv0) (x := hornV) (Or.inl (by decide))]
  rfl

theorem preData7_congr {Γ : List Form} {a b : Term} (ha : TermOutside 900 906 a) (hb : TermOutside 900 906 b)
    (heq : Prov Γ (.eq a b)) (h : Prov Γ (PreData7 a)) : Prov Γ (PreData7 b) :=
  hornDerivable_congr_any preData7Body_valid ha hb heq h

theorem preData7_nil {Γ : List Form} : Prov Γ (PreData7 .zero) := by
  apply horn_intro preData7Body_valid (termBelow_zero 800)
  rw [preData7_eval_subst]; exact orIL (eqRefl .zero)

theorem preData7_cons_X {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (hT : Prov Γ (PreData7 t)) :
    Prov Γ (PreData7 (push7 dX t)) := by
  apply horn_intro preData7Body_valid (termBelow_push7 dX ht)
  rw [preData7_eval_subst]
  refine orIR (orIL (exI_below hv0 t _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (preData7_boundIn _)) ht ?_))
  simp only [Form.and, Form.subst, push7_subst, preData7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) hT

theorem preData7_cons_P {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (hT : Prov Γ (PreData7 t)) :
    Prov Γ (PreData7 (push7 dP t)) := by
  apply horn_intro preData7Body_valid (termBelow_push7 dP ht)
  rw [preData7_eval_subst]
  refine orIR (orIR (orIL (exI_below hv0 t _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (preData7_boundIn _)) ht ?_)))
  simp only [Form.and, Form.subst, push7_subst, preData7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) hT

theorem preData7_cons_O {Γ : List Form} {t : Term} (ht : TermBelow 800 t) (hT : Prov Γ (PreData7 t)) :
    Prov Γ (PreData7 (push7 dO t)) := by
  apply horn_intro preData7Body_valid (termBelow_push7 dO ht)
  rw [preData7_eval_subst]
  refine orIR (orIR (orIR (exI_below hv0 t _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (preData7_boundIn _)) ht ?_)))
  simp only [Form.and, Form.subst, push7_subst, preData7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega))]
  exact andI (eqRefl _) hT

theorem preData7_cases {Γ : List Form} (tV : Nat) {xs : Term} {G : Form}
    (htV : tV < 800) (hxs : TermBelow 800 xs) (ht_xs : tV ∉ xs.vars)
    (htΓ : FreshInCtx tV Γ) (htG : tV ∉ G.freeVars)
    (hD : Prov Γ (PreData7 xs))
    (hNil : Prov (.eq xs .zero :: Γ) G)
    (hX : Prov (.and (.eq xs (push7 dX (.var tV))) (PreData7 (.var tV)) :: Γ) G)
    (hP : Prov (.and (.eq xs (push7 dP (.var tV))) (PreData7 (.var tV)) :: Γ) G)
    (hO : Prov (.and (.eq xs (push7 dO (.var tV))) (PreData7 (.var tV)) :: Γ) G) :
    Prov Γ G := by
  have he := horn_elim preData7Body_valid hxs hD
  rw [preData7_eval_subst] at he
  have hConv : ∀ (d : Nat), Prov [] (.imp (.ex hv0 (.and (.eq xs (push7 d (.var hv0))) (PreData7 (.var hv0))))
      (.ex tV (.and (.eq xs (push7 d (.var tV))) (PreData7 (.var tV))))) := fun d => by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hxs (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)))
        (preData7_not_free (by simp [Term.vars]; omega))))) assumeHead ?_)
    let b0 := Form.and (.eq xs (push7 d (.var hv0))) (PreData7 (.var hv0))
    have hb0 : tV ∉ b0.freeVars := not_mem_freeVars_and
      (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega)))
      (preData7_not_free (by simp [Term.vars]; omega))
    refine exE tV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self tV _) (ex_eq_var tV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self tV _ (andI (eqTrans (andEL (weakHead assumeHead)) (push7_congr d (eqSymm assumeHead)))
      (preData7_congr (to900v hv0) (to900 (termBelow_var htV)) (eqSymm assumeHead) (andER (weakHead assumeHead))))
  have hNFEx : ∀ (d : Nat), tV ∉ (Form.ex hv0 (.and (.eq xs (push7 d (.var hv0))) (PreData7 (.var hv0)))).freeVars := fun d =>
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (not_mem_freeVars_eq_pair ht_xs (not_mem_push7 (by simp [Term.vars]; omega)))
      (preData7_not_free (by simp [Term.vars]; omega))))
  refine orE he hNil (orE assumeHead ?_ (orE assumeHead ?_ ?_))
  · refine exE tV (freshInCtx_cons (hNFEx dX) (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX) (not_mem_freeVars_or (hNFEx dP) (hNFEx dO))) htΓ))
      htG (impE (ofDerives (hConv dX)) assumeHead) ?_
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) hX
  · refine exE tV (freshInCtx_cons (hNFEx dP) (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP) (hNFEx dO))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX) (not_mem_freeVars_or (hNFEx dP) (hNFEx dO))) htΓ)))
      htG (impE (ofDerives (hConv dP)) assumeHead) ?_
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))) hP
  · refine exE tV (freshInCtx_cons (hNFEx dO) (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP) (hNFEx dO))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX) (not_mem_freeVars_or (hNFEx dP) (hNFEx dO))) htΓ)))
      htG (impE (ofDerives (hConv dO)) assumeHead) ?_
    exact weakSub (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))) hO

theorem data7_to_preData7 {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) (hD : Prov Γ (Data7 xs)) :
    Prov Γ (PreData7 xs) := by
  have hS : Prov Γ (.imp (Data7 xs) (PreData7 xs)) :=
    strong_ind_fn0 (fun a => .imp (Data7 a) (PreData7 a))
      (fun _ => allBoundIn_imp (data7_boundIn _) (preData7_boundIn _))
      (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), preData7_subst _ v (by omega)])
      (by
        refine impI ?_
        let IH := Form.bAll 709 (.var 700) (.imp (Data7 (.var 709)) (PreData7 (.var 709)))
        have hFr : FreshInCtx 620 [Data7 (.var 700), IH] :=
          freshInCtx_cons (data7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_imp (data7_not_free (by simp [Term.vars])) (preData7_not_free (by simp [Term.vars]))⟩))
              (freshInCtx_nil _))
        refine data7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) hFr (preData7_not_free (by simp [Term.vars])) assumeHead ?_ ?_ ?_
        · exact preData7_congr (to900 tb0) (to900v 700) (eqSymm assumeHead) preData7_nil
        · have hlt : Prov (.and (.eq (.var 700) (push7 dX (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dX) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (PreData7 a))
            (fun _ => allBoundIn_imp (data7_boundIn _) (preData7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), preData7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact preData7_congr (to900 (termBelow_push7 dX (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (preData7_cons_X (tbv 620) hIH)
        · have hlt : Prov (.and (.eq (.var 700) (push7 dP (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (PreData7 a))
            (fun _ => allBoundIn_imp (data7_boundIn _) (preData7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), preData7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact preData7_congr (to900 (termBelow_push7 dP (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (preData7_cons_P (tbv 620) hIH))
      hxs
  exact impE hS hD

theorem preData7_to_nz7 {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) (hD : Prov Γ (PreData7 xs)) :
    Prov Γ (Nz7 xs) := by
  have hS : Prov Γ (.imp (PreData7 xs) (Nz7 xs)) :=
    strong_ind_fn0 (fun a => .imp (PreData7 a) (Nz7 a))
      (fun _ => allBoundIn_imp (preData7_boundIn _) (nz7_boundIn _))
      (fun _ v hv _ => by simp only [Form.subst, preData7_subst _ v (by omega), nz7_subst _ v (by omega)])
      (by
        refine impI ?_
        let IH := Form.bAll 709 (.var 700) (.imp (PreData7 (.var 709)) (Nz7 (.var 709)))
        have hFr : FreshInCtx 620 [PreData7 (.var 700), IH] :=
          freshInCtx_cons (preData7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_imp (preData7_not_free (by simp [Term.vars])) (nz7_not_free (by simp [Term.vars]))⟩))
              (freshInCtx_nil _))
        refine preData7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) hFr (nz7_not_free (by simp [Term.vars])) assumeHead ?_ ?_ ?_ ?_
        · exact nz7_congr (to900 tb0) (to900v 700) (eqSymm assumeHead) nz7_nil
        · have hlt : Prov (.and (.eq (.var 700) (push7 dX (.var 620))) (PreData7 (.var 620)) :: PreData7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dX) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (PreData7 a) (Nz7 a))
            (fun _ => allBoundIn_imp (preData7_boundIn _) (nz7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, preData7_subst _ v (by omega), nz7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact nz7_congr (to900 (termBelow_push7 dX (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (nz7_cons_num (by decide) (by decide) (tbv 620) hIH)
        · have hlt : Prov (.and (.eq (.var 700) (push7 dP (.var 620))) (PreData7 (.var 620)) :: PreData7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (PreData7 a) (Nz7 a))
            (fun _ => allBoundIn_imp (preData7_boundIn _) (nz7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, preData7_subst _ v (by omega), nz7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact nz7_congr (to900 (termBelow_push7 dP (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (nz7_cons_num (by decide) (by decide) (tbv 620) hIH)
        · have hlt : Prov (.and (.eq (.var 700) (push7 dO (.var 620))) (PreData7 (.var 620)) :: PreData7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
            ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dO) (by decide) (.var 620))
          have hIH := impE (inst_ball_fn0 (fun a => .imp (PreData7 a) (Nz7 a))
            (fun _ => allBoundIn_imp (preData7_boundIn _) (nz7_boundIn _))
            (fun _ v hv _ => by simp only [Form.subst, preData7_subst _ v (by omega), nz7_subst _ v (by omega)])
            (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
          exact nz7_congr (to900 (termBelow_push7 dO (tbv 620))) (to900v 700) (eqSymm (andEL assumeHead))
            (nz7_cons_num (by decide) (by decide) (tbv 620) hIH))
      hxs
  exact impE hS hD

/-! ## 3. `PushRun`: Pushing `n` Copies of Digit `d` onto `base` -/

def pushRunBody : HornBody :=
  .or (.ex hv0 (.ex hv1 (.pure (.eq (.var hornV) (tup4 (.var hv0) .zero (.var hv1) (.var hv1))))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (tup4 (.var hv0) (.succ (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3)))))
              (.req (tup4 (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))))

theorem pushRunBody_valid : pushRunBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def PushRun (d n base out : Term) : Form := hornDerivable pushRunBody (tup4 d n base out)

theorem pushRun_boundIn (d n base out : Term) : AllBoundIn 800 906 (PushRun d n base out) :=
  hornDerivable_boundIn pushRunBody_valid _
theorem pushRun_freeVars (d n base out : Term) (u : Nat) (h : u ∈ (PushRun d n base out).freeVars) :
    u ∈ d.vars ∨ u ∈ n.vars ∨ u ∈ base.vars ∨ u ∈ out.vars :=
  mem_tup4_vars (hornDerivable_freeVars pushRunBody_valid (tup4 d n base out) u h)
theorem pushRun_not_free {d n base out : Term} {u : Nat}
    (h1 : u ∉ d.vars) (h2 : u ∉ n.vars) (h3 : u ∉ base.vars) (h4 : u ∉ out.vars) :
    u ∉ (PushRun d n base out).freeVars := fun hm => by
  rcases pushRun_freeVars d n base out u hm with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
theorem pushRun_subst (d n base out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (PushRun d n base out).subst v s = PushRun (d.subst v s) (n.subst v s) (base.subst v s) (out.subst v s) := by
  unfold PushRun; rw [hornDerivable_subst pushRunBody_valid (tup4 d n base out) hv s, tup4_subst]

private theorem pushRun_eval_subst (t : Term) :
    (pushRunBody.eval (hornDerivable pushRunBody)).subst hornV t =
    .or (.ex hv0 (.ex hv1 (.eq t (tup4 (.var hv0) .zero (.var hv1) (.var hv1)))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (tup4 (.var hv0) (.succ (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
                (PushRun (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))) := by
  change (Form.or
    (.ex hv0 (.ex hv1 (.eq (.var hornV) (tup4 (.var hv0) .zero (.var hv1) (.var hv1)))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (.var hornV) (tup4 (.var hv0) (.succ (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
            (hornDerivable pushRunBody (tup4 (.var hv0) (.var hv1) (.var hv2) (.var hv3))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup4_subst, push7T_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide,
    ↓reduceIte, hornDerivable_subst pushRunBody_valid (tup4 (.var hv0) (.var hv1) (.var hv2) (.var hv3)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem pushRun_congr {Γ : List Form} {d1 n1 b1 o1 d2 n2 b2 o2 : Term}
    (hd1 : TermOutside 900 906 d1) (hn1 : TermOutside 900 906 n1) (hb1 : TermOutside 900 906 b1) (ho1 : TermOutside 900 906 o1)
    (hd2 : TermOutside 900 906 d2) (hn2 : TermOutside 900 906 n2) (hb2 : TermOutside 900 906 b2) (ho2 : TermOutside 900 906 o2)
    (ed : Prov Γ (.eq d1 d2)) (en : Prov Γ (.eq n1 n2)) (eb : Prov Γ (.eq b1 b2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (PushRun d1 n1 b1 o1)) : Prov Γ (PushRun d2 n2 b2 o2) :=
  hornDerivable_congr_any pushRunBody_valid (termOutside_tup4 hd1 hn1 hb1 ho1) (termOutside_tup4 hd2 hn2 hb2 ho2)
    (tup4_congr ed en eb eo) h

theorem pushRun_zero {Γ : List Form} {d base : Term} (hd : TermBelow 800 d) (hb : TermBelow 800 base) :
    Prov Γ (PushRun d .zero base base) := by
  apply horn_intro pushRunBody_valid (termBelow_tup4 hd tb0 hb hb)
  rw [pushRun_eval_subst]
  refine orIL ?_
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_eq _ _ _ _)) hd ?_
  simp only [Form.ex, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tup4_subst, Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free base hv0 d (termBelow_not_mem hb (by omega))]
  refine exI_below hv1 base _ (allBoundIn_eq _ _ _ _) hb ?_
  simp only [Form.subst, tup4_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv1 base (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free base hv1 base (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem pushRun_succ {Γ : List Form} {d n base out : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (h : Prov Γ (PushRun d n base out)) : Prov Γ (PushRun d (.succ n) base (push7T d out)) := by
  apply horn_intro pushRunBody_valid (termBelow_tup4 hd (termBelow_succ hn) hb (termBelow_push7T hd ho))
  rw [pushRun_eval_subst]
  refine orIR ?_
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (pushRun_boundIn _ _ _ _))))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide,
    ↓reduceIte, tup4_subst, push7T_subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 d (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 d (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv0 d (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 n _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (pushRun_boundIn _ _ _ _)))) hn ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tup4_subst, push7T_subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv1 n (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv1 n (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv1 n (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv1 n (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 base _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (pushRun_boundIn _ _ _ _))) hb ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tup4_subst, push7T_subst, pushRun_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv2 base (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv2 base (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv2 base (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv2 base (termBelow_not_mem ho (by omega))]
  refine exI_below hv3 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (pushRun_boundIn _ _ _ _)) ho ?_
  simp only [Form.subst, tup4_subst, push7T_subst, pushRun_subst _ _ _ _ hv3 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv3 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv3 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv3 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem pushRun_elim_zero {Γ : List Form} {d base out : Term}
    (hd : TermBelow 800 d) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (h : Prov Γ (PushRun d .zero base out)) : Prov Γ (.eq out base) := by
  have hClosed : Prov [] (.imp (PushRun d .zero base out) (.eq out base)) := by
    refine impI ?_
    have he0 : Prov [PushRun d .zero base out] _ := horn_elim pushRunBody_valid (termBelow_tup4 hd tb0 hb ho) assumeHead
    rw [pushRun_eval_subst] at he0
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [PushRun d .zero base out] := fun u _ _ =>
      freshInCtx_cons (pushRun_not_free (termBelow_not_mem hd (by omega)) (by simp [Term.vars])
        (termBelow_not_mem hb (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out base).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (termBelow_not_mem hb (by omega))
    refine orE he0 ?_ ?_
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact eqTrans (andER (andER (andER (tup4_inj assumeHead)))) (eqSymm (andEL (andER (andER (tup4_inj assumeHead)))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero (.var hv1)) (eqSymm (andEL (andER (tup4_inj (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem pushRun_elim_succ {Γ : List Form} (rV : Nat) {d n base out : Term}
    (hrV : rV < 800) (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ d.vars ∧ rV ∉ n.vars ∧ rV ∉ base.vars ∧ rV ∉ out.vars)
    (h : Prov Γ (PushRun d (.succ n) base out)) :
    Prov Γ (.ex rV (.and (.eq out (push7T d (.var rV))) (PushRun d n base (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7T d (.var rV))) (PushRun d n base (.var rV)))
  have hClosed : Prov [] (.imp (PushRun d (.succ n) base out) Q) := by
    refine impI ?_
    have he : Prov [PushRun d (.succ n) base out] _ := horn_elim pushRunBody_valid (termBelow_tup4 hd (termBelow_succ hn) hb ho) assumeHead
    rw [pushRun_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [PushRun d (.succ n) base out] := fun u _ _ =>
      freshInCtx_cons (pushRun_not_free (termBelow_not_mem hd (by omega)) (by simpa [Term.vars] using termBelow_not_mem hn (by omega))
        (termBelow_not_mem hb (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega)))
        (pushRun_not_free (termBelow_not_mem hd (by omega)) (termBelow_not_mem hn (by omega))
          (termBelow_not_mem hb (by omega)) (by simp [Term.vars]; omega))))
    refine orE he ?_ ?_
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (succNeZero n) (andEL (andER (tup4_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.eq (tup4 d (.succ n) base out) (tup4 (.var hv0) (.succ (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
        (PushRun (.var hv0) (.var hv1) (.var hv2) (.var hv3))
      have hb0 : rV ∉ b0.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup4_vars hr_nf.1 (by simpa [Term.vars] using hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2)
          (not_mem_tup4_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE rV
        (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb0))))))))
          (freshInCtx_cons (pushRun_not_free hr_nf.1 (by simpa [Term.vars] using hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2) (freshInCtx_nil _))))
        (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv3) :: b0 ::
        .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b0))) :: [PushRun d (.succ n) base out]
      have hInj : Prov Δ1 _ := tup4_inj (andEL (weakHead assumeHead))
      have hEqO : Prov Δ1 (.eq out (push7T d (.var rV))) :=
        eqTrans (andER (andER (andER hInj))) (push7T_congr (eqSymm (andEL hInj)) (eqSymm assumeHead))
      have hPR : Prov Δ1 (PushRun d n base (.var rV)) :=
        pushRun_congr (to900v hv0) (to900v hv1) (to900v hv2) (to900v hv3)
          (to900 hd) (to900 hn) (to900 hb) (to900 (termBelow_var hrV))
          (eqSymm (andEL hInj)) (eqSymm (succInj (andEL (andER hInj)))) (eqSymm (andEL (andER (andER hInj)))) (eqSymm assumeHead)
          (andER (weakHead assumeHead))
      exact exI_self rV _ (andI hEqO hPR)
  exact impE (ofDerives hClosed) h

theorem pushRun_total {Γ : List Form} (outV : Nat) {d n base : Term}
    (ho : outV < 800) (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base)
    (ho_nf : outV ∉ d.vars ∧ outV ∉ n.vars ∧ outV ∉ base.vars) :
    Prov Γ (.ex outV (PushRun d n base (.var outV))) := by
  let F (n' d' b' : Term) : Form := .ex hv0 (PushRun d' n' b' (.var hv0))
  have hFB : ∀ n' d' b', AllBoundIn 800 906 (F n' d' b') := fun _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (pushRun_boundIn _ _ _ _)
  have hFFV : ∀ n' d' b' z, z ∈ (F n' d' b').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars := fun _ _ _ z hz => by
    simp only [F, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases pushRun_freeVars _ _ _ _ z hz.1 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exfalso; exact hz.2 (by simpa [Term.vars] using h)
  have hFSub : ∀ n' d' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' d' b').subst v s = F (n'.subst v s) (d'.subst v s) (b'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), Term.subst]
  have hEx : Prov Γ (F n d base) := nat_ind_fn2 F hFB hFFV hFSub
    (by
      refine exI_below hv0 (.var 711) _ (pushRun_boundIn _ _ _ _) (tbv 711) ?_
      simp only [pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      exact pushRun_zero (tbv 710) (tbv 711))
    (by
      have hIH : Prov [.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))] _ :=
        inst_all_fn2 (F (.var 700)) (fun _ _ => hFB _ _ _)
          (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun a b v hv s => by rw [hFSub _ a b v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (tbv 711) assumeHead
      refine exE hv0 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex_self hv0 _))))) (freshInCtx_nil _))
        (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 620
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_ex (Or.inr
            (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))) (freshInCtx_nil _)))
        (not_mem_freeVars_ex (Or.inr (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exI_below hv0 (push7T (.var 710) (.var 620)) _ (pushRun_boundIn _ _ _ _) (termBelow_push7T (tbv 710) (tbv 620)) ?_
      simp only [pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide]
      exact pushRun_succ (tbv 710) (tbv 700) (tbv 711) (tbv 620)
        (pushRun_congr (to900v 710) (to900v 700) (to900v 711) (to900v hv0)
          (to900v 710) (to900v 700) (to900v 711) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)))
    hn hd hb
  -- Rename `hv0` (800) → `outV` (< 800) via `ex_eq_var` in a closed implication!
  have hRenClosed : Prov [] (.imp (.ex hv0 (PushRun d n base (.var hv0))) (.ex outV (PushRun d n base (.var outV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (pushRun_not_free (termBelow_not_mem hd (by omega)) (termBelow_not_mem hn (by omega))
        (termBelow_not_mem hb (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : outV ∉ (PushRun d n base (.var hv0)).freeVars :=
      pushRun_not_free ho_nf.1 ho_nf.2.1 ho_nf.2.2 (by simp [Term.vars]; omega)
    refine exE outV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (pushRun_congr (to900 hd) (to900 hn) (to900 hb) (to900v hv0)
      (to900 hd) (to900 hn) (to900 hb) (to900 (termBelow_var ho))
      (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRenClosed) hEx

theorem pushRun_unique {Γ : List Form} {d n base o1 o2 : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base)
    (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (h1 : Prov Γ (PushRun d n base o1)) (h2 : Prov Γ (PushRun d n base o2)) :
    Prov Γ (.eq o1 o2) := by
  -- Use `nat_ind_fn3` with `(n, d, base, o1)` and inner `.all hv0` (`800`!) for `o2`!
  let G (n' d' b' a' : Term) : Form := .imp (PushRun d' n' b' a') (.all hv0 (.imp (PushRun d' n' b' (.var hv0)) (.eq a' (.var hv0))))
  have hGB : ∀ n' d' b' a', AllBoundIn 800 906 (G n' d' b' a') := fun _ _ _ _ =>
    allBoundIn_imp (pushRun_boundIn _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
  have hGFV : ∀ n' d' b' a' z, z ∈ (G n' d' b' a').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars ∨ z ∈ a'.vars := fun _ _ _ _ z hz => by
    simp only [G, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨h | h, hne⟩
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso; exact hne (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso; exact hne (by simpa [Term.vars] using h)
  have hGSub : ∀ n' d' b' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (G n' d' b' a').subst v s = G (n'.subst v s) (d'.subst v s) (b'.subst v s) (a'.subst v s) := fun _ _ _ _ v hv _ => by
    simp only [G, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (G n d base o1) := nat_ind_fn3 G hGB hGFV hGSub
    (by
      refine impI (allI hv0 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)) (impI ?_))
      refine exE 620
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      exact eqTrans (pushRun_elim_zero (tbv 710) (tbv 711) (tbv 712) (weakHead (weakHead assumeHead)))
        (eqTrans (eqSymm (pushRun_elim_zero (tbv 710) (tbv 711) (tbv 620)
          (pushRun_congr (to900v 710) (to900 tb0) (to900v 711) (to900v hv0)
            (to900v 710) (to900 tb0) (to900v 711) (to900v 620)
            (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)))) assumeHead))
    (by
      refine impI (allI hv0 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hGFV _ _ _ _ hv0 hm with h | h | h | h <;> simp [Term.vars] at h))))))) (freshInCtx_nil _))) (impI ?_))
      let H := Form.all 710 (.all 711 (.all 712 (G (.var 700) (.var 710) (.var 711) (.var 712))))
      let Δ0 := [PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var hv0),
                 PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var 712), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
              intro hm; rcases hGFV _ _ _ _ u hm with h | h | h | h <;> simp [Term.vars] at h <;> omega))))))) (freshInCtx_nil _)))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (Form.eq (.var 712) (.var hv0)).freeVars := fun u _ _ =>
        not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
      have hPR2 : Prov Δ1 (PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var 620)) :=
        pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v hv0)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hEx1 : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 712)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead))
      refine exE 621 (hFr1 621 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) hEx1 ?_
      let Δ2 := Form.and (.eq (.var 712) (push7T (.var 710) (.var 621))) (PushRun (.var 710) (.var 700) (.var 711) (.var 621)) :: Δ1
      have hEx2 : Prov Δ2 _ := pushRun_elim_succ 622 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hPR2)
      refine exE 622
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr1 622 (by omega) (by omega)))
        (hGNF 622 (by omega) (by omega)) hEx2 ?_
      let Δ3 := Form.and (.eq (.var 620) (push7T (.var 710) (.var 622))) (PushRun (.var 710) (.var 700) (.var 711) (.var 622)) :: Δ2
      have hIH : Prov Δ3 _ := inst_all_fn3 (G (.var 700)) (fun _ _ _ => hGB _ _ _ _)
        (fun z hz => by rcases hGFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun a b c v hv s => by rw [hGSub _ a b c v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hAll621 := impE hIH (andER (weakHead assumeHead))
      have hE622 := allE_below hv0 (.var 622) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) (tbv 622) hAll621
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (621 : Nat) ≠ hv0 by decide] at hE622
      have hEqR := impE hE622 (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead))
        (eqTrans (push7T_congr (eqRefl _) hEqR) (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead)))))
    hn hd hb ho1
  have hE := allE_below hv0 o2 _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)) ho2 (impE hAll h1)
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv0 o2 (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 o2 (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 o2 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free o1 hv0 o2 (termBelow_not_mem ho1 (by omega))] at hE
  exact impE hE h2

theorem pushRun_add {Γ : List Form} {d n m base mid out : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hm : TermBelow 800 m)
    (hb : TermBelow 800 base) (hmid : TermBelow 800 mid) (ho : TermBelow 800 out)
    (h1 : Prov Γ (PushRun d m base mid)) (h2 : Prov Γ (PushRun d n mid out)) :
    Prov Γ (PushRun d (.add n m) base out) := by
  let F (n' d' b' m' : Term) : Form :=
    .all hv0 (.all hv1 (.imp (PushRun d' m' b' (.var hv0))
      (.imp (PushRun d' n' (.var hv0) (.var hv1)) (PushRun d' (.add n' m') b' (.var hv1)))))
  have hFB : ∀ n' d' b' m', AllBoundIn 800 906 (F n' d' b' m') := fun _ _ _ _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _))))
  have hFFV : ∀ n' d' b' m' z, z ∈ (F n' d' b' m').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars ∨ z ∈ m'.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨h | h | h, h1⟩, h0⟩
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · simp only [Term.vars, List.mem_append] at h; exact h.elim Or.inl (fun hm => Or.inr (Or.inr (Or.inr hm)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso; exact h1 (by simpa [Term.vars] using h)
  have hFSub : ∀ n' d' b' m' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' d' b' m').subst v s = F (n'.subst v s) (d'.subst v s) (b'.subst v s) (m'.subst v s) := fun _ _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F n d base m) := nat_ind_fn3 F hFB hFFV hFSub
    (by
      refine allI hv0 (freshInCtx_nil _) (allI hv1 (freshInCtx_nil _) (impI (impI ?_)))
      refine exE 620 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
        (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))))
        (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      exact pushRun_congr (to900v 710) (to900v 712) (to900v 711) (to900v hv0)
        (to900v 710) (to900 (termBelow_add tb0 (tbv 712))) (to900v 711) (to900v hv1)
        (eqRefl _) (eqSymm (zeroAdd (.var 712))) (eqRefl _)
        (eqTrans (eqSymm (weakHead assumeHead)) (eqTrans (eqSymm (pushRun_elim_zero (tbv 710) (tbv 620) (tbv 621)
          (pushRun_congr (to900v 710) (to900 tb0) (to900v hv0) (to900v hv1)
            (to900v 710) (to900 tb0) (to900v 620) (to900v 621)
            (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead assumeHead))))) assumeHead))
        (weakHead (weakHead (weakHead assumeHead))))
    (by
      let H := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
      have hFrH : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ H.freeVars := fun u hlo hhi =>
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ _ _ u hm with h | h | h | h <;> simp [Term.vars] at h <;> omega))))))
      refine allI hv0 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ _ _ hv0 hm with h | h | h | h <;> simp [Term.vars] at h))))))) (freshInCtx_nil _))
        (allI hv1 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ _ _ hv1 hm with h | h | h | h <;> simp [Term.vars] at h))))))) (freshInCtx_nil _)) (impI (impI ?_)))
      let Δ0 := [PushRun (.var 710) (.succ (.var 700)) (.var hv0) (.var hv1),
                 PushRun (.var 710) (.var 712) (.var 711) (.var hv0), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (hFrH u hlo hhi) (freshInCtx_nil _)))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (PushRun (.var 710) (.add (.succ (.var 700)) (.var 712)) (.var 711) (.var hv1)).freeVars := fun u _ _ =>
        pushRun_not_free (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
      have hPR2 : Prov Δ2 (PushRun (.var 710) (.succ (.var 700)) (.var 620) (.var 621)) :=
        pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v hv0) (to900v hv1)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 620) (to900v 621)
          (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
      have hExR : Prov Δ2 _ := pushRun_elim_succ 622 (by decide) (tbv 710) (tbv 700) (tbv 620) (tbv 621)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hPR2
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 622 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) hExR ?_
      let Δ3 := Form.and (.eq (.var 621) (push7T (.var 710) (.var 622))) (PushRun (.var 710) (.var 700) (.var 620) (.var 622)) :: Δ2
      have hIH : Prov Δ3 _ := inst_all_fn3 (F (.var 700)) (fun _ _ _ => hFB _ _ _ _)
        (fun z hz => by rcases hFFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun a b c v hv s => by rw [hFSub _ a b c v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 712) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hE0 := allE_below hv0 (.var 620) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _)))) (tbv 620) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide, show (712 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 622) _
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _))) (tbv 622) hE0
      simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide,
        show (712 : Nat) ≠ hv1 by decide, show (620 : Nat) ≠ hv1 by decide] at hE1
      have hPR1 : Prov Δ3 (PushRun (.var 710) (.var 712) (.var 711) (.var 620)) :=
        pushRun_congr (to900v 710) (to900v 712) (to900v 711) (to900v hv0)
          (to900v 710) (to900v 712) (to900v 711) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead)))
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hAdd := impE (impE hE1 hPR1) (andER assumeHead)
      have hSucc := pushRun_succ (tbv 710) (termBelow_add (tbv 700) (tbv 712)) (tbv 711) (tbv 622) hAdd
      exact pushRun_congr (to900v 710) (to900 (termBelow_succ (termBelow_add (tbv 700) (tbv 712)))) (to900v 711) (to900 (termBelow_push7T (tbv 710) (tbv 622)))
        (to900v 710) (to900 (termBelow_add (termBelow_succ (tbv 700)) (tbv 712))) (to900v 711) (to900v hv1)
        (eqRefl _) (eqSymm (succAdd (.var 700) (.var 712))) (eqRefl _) (eqTrans (eqSymm (andEL assumeHead)) (weakHead assumeHead)) hSucc)
    hn hd hb hm
  have hE0 := allE_below hv0 mid _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _)))) hmid hAll
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 mid (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 mid (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 mid (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv0 mid (termBelow_not_mem hm (by omega))] at hE0
  have hE1 := allE_below hv1 out _
    (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _))) ho hE0
  simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv1 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv1 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv1 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free m hv1 out (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free mid hv1 out (termBelow_not_mem hmid (by omega))] at hE1
  exact impE (impE hE1 h1) h2

theorem pushRun_snoc {Γ : List Form} {d n base out : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (h : Prov Γ (PushRun d n (push7T d base) out)) : Prov Γ (PushRun d (.succ n) base out) := by
  have h1 : Prov Γ (PushRun d (.succ .zero) base (push7T d base)) := pushRun_succ hd tb0 hb hb (pushRun_zero hd hb)
  have hA := pushRun_add hd hn (termBelow_succ tb0) hb (termBelow_push7T hd hb) ho h1 h
  exact pushRun_congr (to900 hd) (to900 (termBelow_add hn (termBelow_succ tb0))) (to900 hb) (to900 ho)
    (to900 hd) (to900 (termBelow_succ hn)) (to900 hb) (to900 ho)
    (eqRefl _) (eqTrans (addSucc n .zero) (congrSucc (addZero n))) (eqRefl _) (eqRefl _) hA

theorem pushRun_dG_zero {Γ : List Form} {n : Term} (hn : TermBelow 800 n) :
    Prov Γ (PushRun (.num dG) n .zero .zero) := by
  exact nat_ind_fn0 (fun n' => PushRun (.num dG) n' .zero .zero)
    (fun _ => pushRun_boundIn _ _ _ _)
    (fun _ v hv _ => by simp only [pushRun_subst _ _ _ _ v (by omega), term_subst_num, Term.subst])
    (pushRun_zero (termBelow_num 800 dG) tb0)
    (pushRun_congr (to900 (termBelow_num 800 dG)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 (termBelow_push7 dG tb0))
      (to900 (termBelow_num 800 dG)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 tb0)
      (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (ofDerives zero_eq_push7_zero))
      (pushRun_succ (termBelow_num 800 dG) (tbv 700) tb0 tb0 assumeHead))
    hn

theorem pushRun_nz7 {Γ : List Form} {d n base out : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hNb : Prov Γ (Nz7 base)) (hPR : Prov Γ (PushRun d n base out)) : Prov Γ (Nz7 out) := by
  let F (n' d' b' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.imp (Nz7 b') (.all hv0 (.imp (PushRun d' n' b' (.var hv0)) (Nz7 (.var hv0))))))
  have hFB : ∀ n' d' b', AllBoundIn 800 906 (F n' d' b') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_imp (nz7_boundIn _) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (nz7_boundIn _)))))
  have hFFV : ∀ n' d' b' z, z ∈ (F n' d' b').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | h | ⟨h | h, h0⟩
    · simp only [Term.vars, List.not_mem_nil, false_or] at h; exact Or.inr (Or.inl h)
    · simp only [radix, term_vars_num, List.not_mem_nil, or_false] at h; exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (nz7_freeVars _ z h))
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using nz7_freeVars _ z h)
  have hFSub : ∀ n' d' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' d' b').subst v s = F (n'.subst v s) (d'.subst v s) (b'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), pushRun_subst _ _ _ _ v (by omega), radix, term_subst_num, Term.subst]
  have hAll : Prov Γ (F n d base) := nat_ind_fn2 F hFB hFFV hFSub
    (by
      refine impI (impI (impI (allI hv0
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _)))) (impI ?_))))
      refine exE 620
        (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _)))))
        (nz7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      exact nz7_congr (to900v 711) (to900v hv0)
        (eqTrans (eqSymm (pushRun_elim_zero (tbv 710) (tbv 711) (tbv 620)
          (pushRun_congr (to900v 710) (to900 tb0) (to900v 711) (to900v hv0)
            (to900v 710) (to900 tb0) (to900v 711) (to900v 620)
            (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)))) assumeHead) (weakHead (weakHead assumeHead)))
    (by
      let H := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
      have hFrH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ H.freeVars := fun u hu =>
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))
      refine impI (impI (impI (allI hv0
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
              (freshInCtx_cons (hFrH hv0 (Or.inl rfl)) (freshInCtx_nil _))))) (impI ?_))))
      let Δ0 := [PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var hv0), Nz7 (.var 711),
                 .lt (.var 710) radix, .lt .zero (.var 710), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (nz7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hPR1 : Prov Δ1 (PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var 620)) :=
        pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v hv0)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hExR : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hPR1
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (nz7_not_free (by simp [Term.vars])) hExR ?_
      let Δ2 := Form.and (.eq (.var 620) (push7T (.var 710) (.var 621))) (PushRun (.var 710) (.var 700) (.var 711) (.var 621)) :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn2 (F (.var 700)) (fun _ _ => hFB _ _ _)
        (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun a b v hv s => by rw [hFSub _ a b v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hAllR := impE (impE (impE hIH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead assumeHead)))
      have hER := allE_below hv0 (.var 621) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (nz7_boundIn _)) (tbv 621) hAllR
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hER
      have hNzR := impE hER (andER assumeHead)
      exact nz7_congr (to900 (termBelow_push7T (tbv 710) (tbv 621))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead assumeHead))
        (nz7_cons (tbv 710) (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) hNzR))
    hn hd hb
  have hE := allE_below hv0 out _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (nz7_boundIn _)) ho (impE (impE (impE hAll hpos) hlt) hNb)
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv0 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 out (termBelow_not_mem hb (by omega))] at hE
  exact impE hE hPR

private theorem pushRun_pred_const (P : Term → Form) (d : Nat)
    (hPB : ∀ t, AllBoundIn 800 906 (P t))
    (hPFV : ∀ t z, z ∈ (P t).freeVars → z ∈ t.vars)
    (hPSub : ∀ t v, (v < 900 ∨ 906 ≤ v) → ∀ s, (P t).subst v s = P (t.subst v s))
    (hPCongr : ∀ {Γ : List Form} {a b : Term}, TermOutside 900 906 a → TermOutside 900 906 b → Prov Γ (.eq a b) → Prov Γ (P a) → Prov Γ (P b))
    (hPCons : ∀ {Γ : List Form} {t : Term}, TermBelow 800 t → Prov Γ (P t) → Prov Γ (P (push7 d t)))
    {Γ : List Form} {n base out : Term} (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hPb : Prov Γ (P base)) (hPR : Prov Γ (PushRun (.num d) n base out)) : Prov Γ (P out) := by
  let F (n' b' : Term) : Form := .imp (P b') (.all hv0 (.imp (PushRun (.num d) n' b' (.var hv0)) (P (.var hv0))))
  have hFB : ∀ n' b', AllBoundIn 800 906 (F n' b') := fun _ _ =>
    allBoundIn_imp (hPB _) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (hPB _)))
  have hFFV : ∀ n' b' z, z ∈ (F n' b').freeVars → z ∈ n'.vars ∨ z ∈ b'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨h | h, h0⟩
    · exact Or.inr (hPFV _ z h)
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · rw [term_vars_num] at h; exact nomatch h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using hPFV _ z h)
  have hFSub : ∀ n' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' b').subst v s = F (n'.subst v s) (b'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      hPSub _ v (by omega), pushRun_subst _ _ _ _ v (by omega), term_subst_num, Term.subst]
  have hAll : Prov Γ (F n base) := nat_ind_fn1 F hFB hFSub
    (by
      refine impI (allI hv0 (freshInCtx_cons (fun hm => by have := hPFV _ hv0 hm; simp [Term.vars] at this) (freshInCtx_nil _)) (impI ?_))
      refine exE 620
        (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (fun hm => by have := hPFV _ 620 hm; simp [Term.vars] at this) (freshInCtx_nil _)))
        (fun hm => by have := hPFV _ 620 hm; simp [Term.vars] at this) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      exact hPCongr (to900v 710) (to900v hv0)
        (eqTrans (eqSymm (pushRun_elim_zero (termBelow_num 800 d) (tbv 710) (tbv 620)
          (pushRun_congr (to900 (termBelow_num 800 d)) (to900 tb0) (to900v 710) (to900v hv0)
            (to900 (termBelow_num 800 d)) (to900 tb0) (to900v 710) (to900v 620)
            (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)))) assumeHead) (weakHead (weakHead assumeHead)))
    (by
      let H := Form.all 710 (F (.var 700) (.var 710))
      have hFrH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ H.freeVars := fun u hu =>
        not_mem_freeVars_all (Or.inr (by intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))
      refine impI (allI hv0 (freshInCtx_cons (fun hm => by have := hPFV _ hv0 hm; simp [Term.vars] at this)
        (freshInCtx_cons (hFrH hv0 (Or.inl rfl)) (freshInCtx_nil _))) (impI ?_))
      let Δ0 := [PushRun (.num d) (.succ (.var 700)) (.var 710) (.var hv0), P (.var 710), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (fun hm => by have := hPFV _ u hm; simp [Term.vars] at this; omega)
            (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (fun hm => by have := hPFV _ 620 hm; simp [Term.vars] at this)
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hPR1 : Prov Δ1 (PushRun (.num d) (.succ (.var 700)) (.var 710) (.var 620)) :=
        pushRun_congr (to900 (termBelow_num 800 d)) (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v hv0)
          (to900 (termBelow_num 800 d)) (to900 (termBelow_succ (tbv 700))) (to900v 710) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hExR : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (termBelow_num 800 d) (tbv 700) (tbv 710) (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hPR1
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (fun hm => by have := hPFV _ 621 hm; simp [Term.vars] at this) hExR ?_
      let Δ2 := Form.and (.eq (.var 620) (push7 d (.var 621))) (PushRun (.num d) (.var 700) (.var 710) (.var 621)) :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn1 (F (.var 700)) (fun _ => hFB _ _)
        (fun a v hv s => by rw [hFSub _ a v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hER := allE_below hv0 (.var 621) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (hPB _)) (tbv 621)
        (impE hIH (weakHead (weakHead (weakHead assumeHead))))
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), hPSub _ hv0 (Or.inl (by decide)),
        term_subst_num, Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hER
      exact hPCongr (to900 (termBelow_push7 d (tbv 621))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead assumeHead)) (hPCons (tbv 621) (impE hER (andER assumeHead))))
    hn hb
  have hE := allE_below hv0 out _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (hPB _)) ho (impE hAll hPb)
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), hPSub _ hv0 (Or.inl (by decide)),
    term_subst_num, Term.subst, ↓reduceIte,
    term_subst_of_not_free n hv0 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 out (termBelow_not_mem hb (by omega))] at hE
  exact impE hE hPR

theorem pushRun_dX_data7 {Γ : List Form} {n base out : Term}
    (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hDb : Prov Γ (Data7 base)) (hPR : Prov Γ (PushRun (.num dX) n base out)) : Prov Γ (Data7 out) :=
  pushRun_pred_const Data7 dX data7_boundIn data7_freeVars data7_subst
    data7_congr data7_cons_X hn hb ho hDb hPR

theorem pushRun_dP_data7 {Γ : List Form} {n base out : Term}
    (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hDb : Prov Γ (Data7 base)) (hPR : Prov Γ (PushRun (.num dP) n base out)) : Prov Γ (Data7 out) :=
  pushRun_pred_const Data7 dP data7_boundIn data7_freeVars data7_subst
    data7_congr data7_cons_P hn hb ho hDb hPR

theorem pushRun_dO_preData7 {Γ : List Form} {n base out : Term}
    (hn : TermBelow 800 n) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hDb : Prov Γ (PreData7 base)) (hPR : Prov Γ (PushRun (.num dO) n base out)) : Prov Γ (PreData7 out) :=
  pushRun_pred_const PreData7 dO preData7_boundIn preData7_freeVars preData7_subst
    preData7_congr preData7_cons_O hn hb ho hDb hPR

/-! ## 4. `Push7`: Radix-7 Concatenation (`xs ++ base` for `Nz7 xs`) -/

def push7Body : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.and (.eq (.var hornV) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
                           (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
              (.req (tup3 (.var hv1) (.var hv2) (.var hv3))))))))

theorem push7Body_valid : push7Body.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Push7 (xs base out : Term) : Form := hornDerivable push7Body (tup3 xs base out)

theorem push7_boundIn (xs base out : Term) : AllBoundIn 800 906 (Push7 xs base out) :=
  hornDerivable_boundIn push7Body_valid _
theorem push7_freeVars (xs base out : Term) (u : Nat) (h : u ∈ (Push7 xs base out).freeVars) :
    u ∈ xs.vars ∨ u ∈ base.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (hornDerivable_freeVars push7Body_valid (tup3 xs base out) u h)
theorem push7_not_free {xs base out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ base.vars) (h3 : u ∉ out.vars) :
    u ∉ (Push7 xs base out).freeVars := fun hm => by
  rcases push7_freeVars xs base out u hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
theorem push7_subst_form (xs base out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Push7 xs base out).subst v s = Push7 (xs.subst v s) (base.subst v s) (out.subst v s) := by
  unfold Push7; rw [hornDerivable_subst push7Body_valid (tup3 xs base out) hv s, tup3_subst]

private theorem push7_eval_subst (t : Term) :
    (push7Body.eval (hornDerivable push7Body)).subst hornV t =
    .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq t (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                (Push7 (.var hv1) (.var hv2) (.var hv3))))))) := by
  change (Form.or
    (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.and (.eq (.var hornV) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
                  (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
            (hornDerivable push7Body (tup3 (.var hv1) (.var hv2) (.var hv3))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup3_subst, push7T_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide,
    ↓reduceIte, hornDerivable_subst push7Body_valid (tup3 (.var hv1) (.var hv2) (.var hv3)) (x := hornV) (Or.inl (by decide)), radix, term_subst_num]
  rfl

theorem push7_form_congr {Γ : List Form} {x1 b1 o1 x2 b2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (hb1 : TermOutside 900 906 b1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (hb2 : TermOutside 900 906 b2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (eb : Prov Γ (.eq b1 b2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Push7 x1 b1 o1)) : Prov Γ (Push7 x2 b2 o2) :=
  hornDerivable_congr_any push7Body_valid (termOutside_tup3 hx1 hb1 ho1) (termOutside_tup3 hx2 hb2 ho2)
    (tup3_congr ex eb eo) h

theorem push7_nil {Γ : List Form} {base : Term} (hb : TermBelow 800 base) : Prov Γ (Push7 .zero base base) := by
  apply horn_intro push7Body_valid (termBelow_tup3 tb0 hb hb)
  rw [push7_eval_subst]
  refine orIL (exI_below hv0 base _ (allBoundIn_eq _ _ _ _) hb ?_)
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte, term_subst_of_not_free base hv0 base (termBelow_not_mem hb (by omega))]
  exact eqRefl _

theorem push7_cons {Γ : List Form} {d t base out : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Push7 t base out)) : Prov Γ (Push7 (push7T d t) base (push7T d out)) := by
  apply horn_intro push7Body_valid (termBelow_tup3 (termBelow_push7T hd ht) hb (termBelow_push7T hd ho))
  rw [push7_eval_subst]
  refine orIR ?_
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (push7_boundIn _ _ _))))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide,
    ↓reduceIte, tup3_subst, push7T_subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), radix, term_subst_num, Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free base hv0 d (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv0 d (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (push7_boundIn _ _ _)))) ht ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), term_subst_num, Term.subst,
    term_subst_of_not_free d hv1 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free base hv1 t (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv1 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 base _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (push7_boundIn _ _ _))) hb ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), term_subst_num, Term.subst,
    term_subst_of_not_free d hv2 base (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 base (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free base hv2 base (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv2 base (termBelow_not_mem ho (by omega))]
  refine exI_below hv3 out _ (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (push7_boundIn _ _ _)) ho ?_
  simp only [Form.subst, tup3_subst, push7T_subst, push7_subst_form _ _ _ hv3 (Or.inl (by decide)),
    term_subst_num, Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv3 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv3 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free base hv3 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem push7_cons_num {Γ : List Form} {d : Nat} (h1 : 0 < d) (h2 : d < 7) {t base out : Term}
    (ht : TermBelow 800 t) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (h : Prov Γ (Push7 t base out)) : Prov Γ (Push7 (push7 d t) base (push7 d out)) :=
  push7_cons (termBelow_num 800 d) ht hb ho (zero_lt_num h1) (num_lt_radix h2) h

theorem push7_elim_nil {Γ : List Form} {base out : Term}
    (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (h : Prov Γ (Push7 .zero base out)) : Prov Γ (.eq out base) := by
  have hClosed : Prov [] (.imp (Push7 .zero base out) (.eq out base)) := by
    refine impI ?_
    have he : Prov [Push7 .zero base out] _ := horn_elim push7Body_valid (termBelow_tup3 tb0 hb ho) assumeHead
    rw [push7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [Push7 .zero base out] := fun u _ _ =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]) (termBelow_not_mem hb (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out base).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (termBelow_not_mem hb (by omega))
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact eqTrans (andER (andER (tup3_inj assumeHead))) (eqSymm (andEL (andER (tup3_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (tup3_inj (andEL (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem push7_elim_cons {Γ : List Form} (rV : Nat) {d t base out : Term}
    (hrV : rV < 800) (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ d.vars ∧ rV ∉ t.vars ∧ rV ∉ base.vars ∧ rV ∉ out.vars)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Push7 (push7T d t) base out)) :
    Prov Γ (.ex rV (.and (.eq out (push7T d (.var rV))) (Push7 t base (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7T d (.var rV))) (Push7 t base (.var rV)))
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Push7 (push7T d t) base out) Q))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Push7 (push7T d t) base out, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim push7Body_valid (termBelow_tup3 (termBelow_push7T hd ht) hb ho) assumeHead
    rw [push7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (push7_not_free (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega)))
        (termBelow_not_mem hb (by omega)) (termBelow_not_mem ho (by omega)))
        (freshInCtx_cons (by intro hm; simp only [Form.freeVars, radix, term_vars_num, List.mem_append, List.not_mem_nil, or_false] at hm; exact termBelow_not_mem hd (by omega) hm)
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, Term.vars, List.mem_append, List.not_mem_nil, false_or] at hm; exact termBelow_not_mem hd (by omega) hm) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (by simp [Term.vars]; omega)))
        (push7_not_free (termBelow_not_mem ht (by omega)) (termBelow_not_mem hb (by omega)) (by simp [Term.vars]; omega))))
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (tup3_inj assumeHead)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.and (.eq (tup3 (push7T d t) base out) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (push7T (.var hv0) (.var hv3))))
          (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Push7 (.var hv1) (.var hv2) (.var hv3))
      have hb0 : rV ∉ b0.freeVars := not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup3_vars (not_mem_push7T hr_nf.1 hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2)
          (not_mem_tup3_vars (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
        (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE rV
        (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb0))))))))
          (freshInCtx_cons (push7_not_free (not_mem_push7T hr_nf.1 hr_nf.2.1) hr_nf.2.2.1 hr_nf.2.2.2)
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, radix, term_vars_num, List.mem_append, List.not_mem_nil, or_false] at hm; exact hr_nf.1 hm)
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, Term.vars, List.mem_append, List.not_mem_nil, false_or] at hm; exact hr_nf.1 hm) (freshInCtx_nil _))))))
        (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv3) :: b0 ::
        .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b0))) :: Δ0
      have hT : Prov Δ1 _ := tup3_inj (andEL (andEL (weakHead assumeHead)))
      have hLtD : Prov Δ1 (.lt d radix) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have hLtH : Prov Δ1 (.lt (.var hv0) radix) := andER (andER (andEL (weakHead assumeHead)))
      have hInj := push7T_inj hLtD hLtH (andEL hT)
      exact exI_self rV _ (andI (eqTrans (andER (andER hT)) (push7T_congr (eqSymm (andEL hInj)) (eqSymm assumeHead)))
        (push7_form_congr (to900v hv1) (to900v hv2) (to900v hv3)
          (to900 ht) (to900 hb) (to900 (termBelow_var hrV))
          (eqSymm (andER hInj)) (eqSymm (andEL (andER hT))) (eqSymm assumeHead) (andER (weakHead assumeHead))))
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem push7_total {Γ : List Form} (outV : Nat) {xs base : Term}
    (ho : outV < 800) (hxs : TermBelow 800 xs) (hb : TermBelow 800 base)
    (ho_nf : outV ∉ xs.vars ∧ outV ∉ base.vars)
    (hNz : Prov Γ (Nz7 xs)) : Prov Γ (.ex outV (Push7 xs base (.var outV))) := by
  let F (x' b' : Term) : Form := .imp (Nz7 x') (.ex hv0 (Push7 x' b' (.var hv0)))
  have hFB : ∀ x' b', AllBoundIn 800 906 (F x' b') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (push7_boundIn _ _ _))
  have hFFV : ∀ x' b' z, z ∈ (F x' b').freeVars → z ∈ x'.vars ∨ z ∈ b'.vars := fun _ _ z hz => by
    simp only [F, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' b').subst v s = F (x'.subst v s) (b'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hEx : Prov Γ (.ex hv0 (Push7 xs base (.var hv0))) := impE (strong_ind_fn1 F hFB hFFV hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    let Δ0 := [Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)) (freshInCtx_nil _))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (Form.ex hv0 (Push7 (.var 700) (.var 710) (.var hv0))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine nz7_cases 620 621 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) assumeHead ?_ ?_
    · refine exI_below hv0 (.var 710) _ (push7_boundIn _ _ _) (tbv 710) ?_
      simp only [push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      exact push7_form_congr (to900 tb0) (to900v 710) (to900v 710) (to900v 700) (to900v 710) (to900v 710)
        (eqSymm assumeHead) (eqRefl _) (eqRefl _) (push7_nil (tbv 710))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 620) (.var 621))) (.and (.lt .zero (.var 620)) (.lt (.var 620) radix))) (Nz7 (.var 621))
      have hlt : Prov (bC :: Δ0) (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH := impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 710) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 622) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (by
            intro hm; rcases hFFV _ _ hv0 hm with h | h <;> simp [Term.vars] at h))⟩)) (freshInCtx_nil _))))
        (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 622 (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 622 (Or.inr rfl)) (hFr0 622 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 622) (.var hv0) :: Push7 (.var 621) (.var 710) (.var hv0) :: bC :: Δ0
      have hP622 : Prov Δ2 _ := push7_form_congr (to900v 621) (to900v 710) (to900v hv0) (to900v 621) (to900v 710) (to900v 622)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hStep := push7_cons (tbv 620) (tbv 621) (tbv 710) (tbv 622)
        (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead))))) hP622
      refine exI_below hv0 (push7T (.var 620) (.var 622)) _ (push7_boundIn _ _ _) (termBelow_push7T (tbv 620) (tbv 622)) ?_
      simp only [push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      exact push7_form_congr (to900 (termBelow_push7T (tbv 620) (tbv 621))) (to900v 710) (to900 (termBelow_push7T (tbv 620) (tbv 622)))
        (to900v 700) (to900v 710) (to900 (termBelow_push7T (tbv 620) (tbv 622)))
        (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (eqRefl _) (eqRefl _) hStep) hxs hb) hNz
  have hRenClosed : Prov [] (.imp (.ex hv0 (Push7 xs base (.var hv0))) (.ex outV (Push7 xs base (.var outV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (push7_not_free (termBelow_not_mem hxs (by omega)) (termBelow_not_mem hb (by omega))
        (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : outV ∉ (Push7 xs base (.var hv0)).freeVars := push7_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega)
    refine exE outV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (push7_form_congr (to900 hxs) (to900 hb) (to900v hv0)
      (to900 hxs) (to900 hb) (to900 (termBelow_var ho)) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRenClosed) hEx

theorem push7_unique {Γ : List Form} {xs base o1 o2 : Term}
    (hxs : TermBelow 800 xs) (hb : TermBelow 800 base) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hNz : Prov Γ (Nz7 xs)) (h1 : Prov Γ (Push7 xs base o1)) (h2 : Prov Γ (Push7 xs base o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (x' b' a' : Term) : Form :=
    .imp (Nz7 x') (.imp (Push7 x' b' a') (.all hv0 (.imp (Push7 x' b' (.var hv0)) (.eq a' (.var hv0)))))
  have hFB : ∀ x' b' a', AllBoundIn 800 906 (F x' b' a') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (push7_boundIn _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ x' b' a' z, z ∈ (F x' b' a').freeVars → z ∈ x'.vars ∨ z ∈ b'.vars ∨ z ∈ a'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' b' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' b' a').subst v s = F (x'.subst v s) (b'.subst v s) (a'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs base o1) := strong_ind_fn2 F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 624)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0
      (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Push7 (.var 700) (.var 710) (.var hv0), Push7 (.var 700) (.var 710) (.var 711), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 624 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 624 → u ∉ (Form.eq (.var 711) (.var hv0)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 624 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hP2_1 : Prov Δ1 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine nz7_cases 621 622 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · have h10 : Prov (.eq (.var 700) .zero :: Δ1) _ := push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711)
        assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have h20 : Prov (.eq (.var 700) .zero :: Δ1) _ := push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620)
        assumeHead (eqRefl _) (eqRefl _) (weakHead hP2_1)
      exact eqTrans (push7_elim_nil (tbv 710) (tbv 711) h10)
        (eqTrans (eqSymm (push7_elim_nil (tbv 710) (tbv 620) h20)) (weakHead assumeHead))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 621) (.var 622))) (.and (.lt .zero (.var 621)) (.lt (.var 621) radix))) (Nz7 (.var 622))
      let Δ2 := bC :: Δ1
      have hFr2 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
      have hC1 : Prov Δ2 (Push7 (push7T (.var 621) (.var 622)) (.var 710) (.var 711)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))
      have hC2 : Prov Δ2 (Push7 (push7T (.var 621) (.var 622)) (.var 710) (.var 620)) :=
        push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hP2_1)
      have hEx1 : Prov Δ2 _ := push7_elim_cons 623 (by decide) (tbv 621) (tbv 622) (tbv 710) (tbv 711)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hC1
      refine exE 623 (hFr2 623 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hEx1 ?_
      let Δ3 := Form.and (.eq (.var 711) (push7T (.var 621) (.var 623))) (Push7 (.var 622) (.var 710) (.var 623)) :: Δ2
      have hEx2 : Prov Δ3 _ := push7_elim_cons 624 (by decide) (tbv 621) (tbv 622) (tbv 710) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (weakHead hC2)
      refine exE 624 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 624 (by omega) (by omega)))
        (hGNF 624 (by omega) (by omega)) hEx2 ?_
      let Δ4 := Form.and (.eq (.var 620) (push7T (.var 621) (.var 624))) (Push7 (.var 622) (.var 710) (.var 624)) :: Δ3
      have hlt : Prov Δ4 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead assumeHead))))))
      have hIH := inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 622) (tbv 710) (tbv 623) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt
      have hAll2 := impE (impE hIH (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))
      have hE2 := allE_below hv0 (.var 624) _ (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (tbv 624) hAll2
      simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (623 : Nat) ≠ hv0 by decide] at hE2
      have hEqR := impE hE2 (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead))
        (eqTrans (push7T_congr (eqRefl _) hEqR) (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))) hxs hb ho1
  have hE := allE_below hv0 o2 _ (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) ho2 (impE (impE hAll hNz) h1)
  simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 o2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free base hv0 o2 (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free o1 hv0 o2 (termBelow_not_mem ho1 (by omega))] at hE
  exact impE hE h2

theorem push7_zero_right {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs) (hNz : Prov Γ (Nz7 xs)) :
    Prov Γ (Push7 xs .zero xs) := by
  refine impE (strong_ind_fn0 (fun a => .imp (Nz7 a) (Push7 a .zero a))
    (fun _ => allBoundIn_imp (nz7_boundIn _) (push7_boundIn _ _ _))
    (fun _ v hv _ => by simp only [Form.subst, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst])
    (by
      refine impI ?_
      let IH := Form.bAll 709 (.var 700) (.imp (Nz7 (.var 709)) (Push7 (.var 709) .zero (.var 709)))
      have hFr : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u [Nz7 (.var 700), IH] := fun u hlo hhi =>
        freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
            (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))⟩)) (freshInCtx_nil _))
      refine nz7_cases 620 621 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
        (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) assumeHead ?_ ?_
      · exact push7_form_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900v 700) (to900 tb0) (to900v 700)
          (eqSymm assumeHead) (eqRefl _) (eqSymm assumeHead) (push7_nil tb0)
      · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 620) (.var 621))) (.and (.lt .zero (.var 620)) (.lt (.var 620) radix))) (Nz7 (.var 621))
        have hlt : Prov [bC, Nz7 (.var 700), IH] (.lt (.var 621) (.var 700)) :=
          ltRwR (.var 621) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
        have hIH := impE (inst_ball_fn0 (fun a => .imp (Nz7 a) (Push7 a .zero a))
          (fun _ => allBoundIn_imp (nz7_boundIn _) (push7_boundIn _ _ _))
          (fun _ v hv _ => by simp only [Form.subst, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst])
          (tbv 621) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
        exact push7_form_congr (to900 (termBelow_push7T (tbv 620) (tbv 621))) (to900 tb0) (to900 (termBelow_push7T (tbv 620) (tbv 621)))
          (to900v 700) (to900 tb0) (to900v 700) (eqSymm (andEL (andEL assumeHead))) (eqRefl _) (eqSymm (andEL (andEL assumeHead)))
          (push7_cons (tbv 620) (tbv 621) tb0 (tbv 621) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hIH)) hxs) hNz

theorem push7_assoc {Γ : List Form} {xs ys base xy yz out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hb : TermBelow 800 base)
    (hxy : TermBelow 800 xy) (hyz : TermBelow 800 yz) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 xs))
    (h1 : Prov Γ (Push7 xs ys xy)) (h2 : Prov Γ (Push7 ys base yz)) (h3 : Prov Γ (Push7 xs yz out)) :
    Prov Γ (Push7 xy base out) := by
  let F (x' y' b' : Term) : Form :=
    .imp (Nz7 x') (.all hv0 (.all hv1 (.all hv2
      (.imp (Push7 x' y' (.var hv0)) (.imp (Push7 y' b' (.var hv1)) (.imp (Push7 x' (.var hv1) (.var hv2)) (Push7 (.var hv0) b' (.var hv2))))))))
  have hFB : ∀ x' y' b', AllBoundIn 800 906 (F x' y' b') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))))
  have hFFV : ∀ x' y' b' z, z ∈ (F x' y' b').freeVars → z ∈ x'.vars ∨ z ∈ y'.vars ∨ z ∈ b'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨⟨⟨h | h | h | h, h2⟩, h1⟩, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exfalso; exact h1 (by simpa [Term.vars] using h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' y' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' y' b').subst v s = F (x'.subst v s) (y'.subst v s) (b'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll : Prov Γ (F xs ys base) := strong_ind_fn2 F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 626)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (allI hv0 (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl (by omega))) (freshInCtx_nil _)))
      (allI hv1 (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv1 (Or.inl (by omega))) (freshInCtx_nil _)))
        (allI hv2 (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv2 (Or.inl (by omega))) (freshInCtx_nil _)))
          (impI (impI (impI ?_))))))
    let Δ0 := [Push7 (.var 700) (.var hv1) (.var hv2), Push7 (.var 710) (.var 711) (.var hv1),
               Push7 (.var 700) (.var 710) (.var hv0), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 626 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 626 → u ∉ (Push7 (.var hv0) (.var 711) (.var hv2)).freeVars := fun u _ _ =>
      push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 622 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 622 (by omega) (by omega))))
      (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv2) (by simp [Term.vars])) ?_
    let Δ3 := Form.eq (.var 622) (.var hv2) :: Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr3 : ∀ u, 623 ≤ u → u ≤ 626 → FreshInCtx u Δ3 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))))
    have hP1 : Prov Δ3 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hP2 : Prov Δ3 (Push7 (.var 710) (.var 711) (.var 621)) :=
      push7_form_congr (to900v 710) (to900v 711) (to900v hv1) (to900v 710) (to900v 711) (to900v 621)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hP3 : Prov Δ3 (Push7 (.var 700) (.var 621) (.var 622)) :=
      push7_form_congr (to900v 700) (to900v hv1) (to900v hv2) (to900v 700) (to900v 621) (to900v 622)
        (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead)))
    refine nz7_cases 623 624 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr3 623 (by omega) (by omega)) (hFr3 624 (by omega) (by omega))
      (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) ?_ ?_
    · have hE1 := push7_elim_nil (tbv 710) (tbv 620)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP1))
      have hE3 := push7_elim_nil (tbv 621) (tbv 622)
        (push7_form_congr (to900v 700) (to900v 621) (to900v 622) (to900 tb0) (to900v 621) (to900v 622) assumeHead (eqRefl _) (eqRefl _) (weakHead hP3))
      exact push7_form_congr (to900v 710) (to900v 711) (to900v 621) (to900v hv0) (to900v 711) (to900v hv2)
        (eqTrans (eqSymm hE1) (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _)
        (eqTrans (eqSymm hE3) (weakHead assumeHead)) (weakHead hP2)
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 623) (.var 624))) (.and (.lt .zero (.var 623)) (.lt (.var 623) radix))) (Nz7 (.var 624))
      let Δ4 := bC :: Δ3
      have hFr4 : ∀ u, 625 ≤ u → u ≤ 626 → FreshInCtx u Δ4 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))) (hFr3 u (by omega) (by omega))
      have hEx1 : Prov Δ4 _ := push7_elim_cons 625 (by decide) (tbv 623) (tbv 624) (tbv 710) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hP1))
      refine exE 625 (hFr4 625 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) hEx1 ?_
      let Δ5 := Form.and (.eq (.var 620) (push7T (.var 623) (.var 625))) (Push7 (.var 624) (.var 710) (.var 625)) :: Δ4
      have hEx3 : Prov Δ5 _ := push7_elim_cons 626 (by decide) (tbv 623) (tbv 624) (tbv 621) (tbv 622)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead))))
        (push7_form_congr (to900v 700) (to900v 621) (to900v 622) (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 621) (to900v 622)
          (andEL (andEL (weakHead assumeHead))) (eqRefl _) (eqRefl _) (weakHead (weakHead hP3)))
      refine exE 626 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr4 626 (by omega) (by omega)))
        (hGNF 626 (by omega) (by omega)) hEx3 ?_
      let Δ6 := Form.and (.eq (.var 622) (push7T (.var 623) (.var 626))) (Push7 (.var 624) (.var 621) (.var 626)) :: Δ5
      have hlt : Prov Δ6 (.lt (.var 624) (.var 700)) := ltRwR (.var 624) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead)))))
        (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead assumeHead))))))
      have hIH := impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 624) (tbv 710) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) hlt)
        (andER (weakHead (weakHead assumeHead)))
      have hE0 := allE_below hv0 (.var 625) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) (tbv 625) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (624 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 621) _
        (allBoundIn_all (by omega) (by omega)
          (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) (tbv 621) hE0
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst,
        show (624 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (625 : Nat) ≠ hv1 by decide] at hE1
      have hE2 := allE_below hv2 (.var 626) _
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _)))) (tbv 626) hE1
      simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (624 : Nat) ≠ hv2 by decide, show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide,
        show (625 : Nat) ≠ hv2 by decide, show (621 : Nat) ≠ hv2 by decide] at hE2
      have hRec := impE (impE (impE hE2 (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead hP2)))) (andER assumeHead)
      have hStep := push7_cons (tbv 623) (tbv 625) (tbv 711) (tbv 626)
        (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead))))) hRec
      exact push7_form_congr (to900 (termBelow_push7T (tbv 623) (tbv 625))) (to900v 711) (to900 (termBelow_push7T (tbv 623) (tbv 626)))
        (to900v hv0) (to900v 711) (to900v hv2)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hStep) hxs hys hb
  have hE0 := allE_below hv0 xy _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _)))))) hxy (impE hAll hNz)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv0 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free base hv0 xy (termBelow_not_mem hb (by omega))] at hE0
  have hE1 := allE_below hv1 yz _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _))))) hyz hE0
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv1 yz (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv1 yz (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free base hv1 yz (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free xy hv1 yz (termBelow_not_mem hxy (by omega))] at hE1
  have hE2 := allE_below hv2 out _
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (push7_boundIn _ _ _)))) ho hE1
  simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv2 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv2 out (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free base hv2 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free xy hv2 out (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free yz hv2 out (termBelow_not_mem hyz (by omega))] at hE2
  exact impE (impE (impE hE2 h1) h2) h3

theorem push7_nz7 {Γ : List Form} {xs base out : Term}
    (hxs : TermBelow 800 xs) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hNb : Prov Γ (Nz7 base)) (hP : Prov Γ (Push7 xs base out)) :
    Prov Γ (Nz7 out) := by
  let F (x' b' : Term) : Form := .imp (Nz7 x') (.imp (Nz7 b') (.all hv0 (.imp (Push7 x' b' (.var hv0)) (Nz7 (.var hv0)))))
  have hFB : ∀ x' b', AllBoundIn 800 906 (F x' b') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (nz7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (nz7_boundIn _))))
  have hFFV : ∀ x' b' z, z ∈ (F x' b').freeVars → z ∈ x'.vars ∨ z ∈ b'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · exact Or.inr (nz7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using nz7_freeVars _ z h)
  have hFSub : ∀ x' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' b').subst v s = F (x'.subst v s) (b'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 623)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Push7 (.var 700) (.var 710) (.var hv0), Nz7 (.var 710), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 623 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (nz7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 623 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hP620 : Prov Δ1 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine nz7_cases 621 622 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
      (nz7_not_free (by simp [Term.vars])) (nz7_not_free (by simp [Term.vars])) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · have hE := push7_elim_nil (tbv 710) (tbv 620)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP620))
      exact nz7_congr (to900v 710) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 621) (.var 622))) (.and (.lt .zero (.var 621)) (.lt (.var 621) radix))) (Nz7 (.var 622))
      have hExR : Prov (bC :: Δ1) _ := push7_elim_cons 623 (by decide) (tbv 621) (tbv 622) (tbv 710) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hP620))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
          (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm))) (nz7_not_free (by simp [Term.vars]))) (hFr1 623 (by omega) (by omega)))
        (nz7_not_free (by simp [Term.vars])) hExR ?_
      let Δ3 := Form.and (.eq (.var 620) (push7T (.var 621) (.var 623))) (Push7 (.var 622) (.var 710) (.var 623)) :: bC :: Δ1
      have hlt : Prov Δ3 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (andEL (weakHead assumeHead)))) (tail_lt_push7T (andEL (andER (andEL (weakHead assumeHead)))))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 622) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt)
        (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hER := allE_below hv0 (.var 623) _ (allBoundIn_imp (push7_boundIn _ _ _) (nz7_boundIn _)) (tbv 623) hIH
      simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hER
      exact nz7_congr (to900 (termBelow_push7T (tbv 621) (tbv 623))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead)))
        (nz7_cons (tbv 621) (tbv 623) (andEL (andER (andEL (weakHead assumeHead)))) (andER (andER (andEL (weakHead assumeHead)))) (impE hER (andER assumeHead)))) hxs hb
  have hE := allE_below hv0 out _ (allBoundIn_imp (push7_boundIn _ _ _) (nz7_boundIn _)) ho (impE (impE hAll hNx) hNb)
  simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free base hv0 out (termBelow_not_mem hb (by omega))] at hE
  exact impE hE hP

theorem push7_data7 {Γ : List Form} {xs base out : Term}
    (hxs : TermBelow 800 xs) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hDx : Prov Γ (Data7 xs)) (hDb : Prov Γ (Data7 base)) (hP : Prov Γ (Push7 xs base out)) :
    Prov Γ (Data7 out) := by
  let F (x' b' : Term) : Form := .imp (Data7 x') (.imp (Data7 b') (.all hv0 (.imp (Push7 x' b' (.var hv0)) (Data7 (.var hv0)))))
  have hFB : ∀ x' b', AllBoundIn 800 906 (F x' b') := fun _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (data7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (data7_boundIn _))))
  have hFFV : ∀ x' b' z, z ∈ (F x' b').freeVars → z ∈ x'.vars ∨ z ∈ b'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (data7_freeVars _ z h)
    · exact Or.inr (data7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using data7_freeVars _ z h)
  have hFSub : ∀ x' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' b').subst v s = F (x'.subst v s) (b'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, data7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Push7 (.var 700) (.var 710) (.var hv0), Data7 (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (data7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hP620 : Prov Δ1 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (d : Nat) (h1 : 0 < d) (h2 : d < 7)
        (hCons : ∀ {Δ : List Form} {t : Term}, TermBelow 800 t → Prov Δ (Data7 t) → Prov Δ (Data7 (push7 d t))) :
        Prov (.and (.eq (.var 700) (push7 d (.var 621))) (Data7 (.var 621)) :: Δ1) (Data7 (.var hv0)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 d (.var 621))) (Data7 (.var 621)) :: Δ1
      have hExR : Prov Δ2 _ := push7_elim_cons 622 (by decide) (termBelow_num 800 d) (tbv 621) (tbv 710) (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num h1) (num_lt_radix h2)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 d (tbv 621))) (to900v 710) (to900v 620)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hP620))
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (data7_not_free (by simp [Term.vars]))) (hFr1 622 (by omega) (by omega))) (data7_not_free (by simp [Term.vars])) hExR ?_
      let Δ3 := Form.and (.eq (.var 620) (push7 d (.var 622))) (Push7 (.var 621) (.var 710) (.var 622)) :: Δ2
      have hlt : Prov Δ3 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt)
        (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hER := allE_below hv0 (.var 622) _ (allBoundIn_imp (push7_boundIn _ _ _) (data7_boundIn _)) (tbv 622) hIH
      simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hER
      exact data7_congr (to900 (termBelow_push7 d (tbv 622))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) (hCons (tbv 622) (impE hER (andER assumeHead)))
    refine data7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (data7_not_free (by simp [Term.vars])) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX (by decide) (by decide) data7_cons_X) (stepD dP (by decide) (by decide) data7_cons_P)
    have hE := push7_elim_nil (tbv 710) (tbv 620)
      (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP620))
    exact data7_congr (to900v 710) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hxs hb
  have hE := allE_below hv0 out _ (allBoundIn_imp (push7_boundIn _ _ _) (data7_boundIn _)) ho (impE (impE hAll hDx) hDb)
  simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free base hv0 out (termBelow_not_mem hb (by omega))] at hE
  exact impE hE hP

theorem push7_preData7 {Γ : List Form} {xs base out : Term}
    (hxs : TermBelow 800 xs) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hDx : Prov Γ (PreData7 xs)) (hDb : Prov Γ (PreData7 base)) (hP : Prov Γ (Push7 xs base out)) :
    Prov Γ (PreData7 out) := by
  let F (x' b' : Term) : Form := .imp (PreData7 x') (.imp (PreData7 b') (.all hv0 (.imp (Push7 x' b' (.var hv0)) (PreData7 (.var hv0)))))
  have hFB : ∀ x' b', AllBoundIn 800 906 (F x' b') := fun _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_imp (preData7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (preData7_boundIn _))))
  have hFFV : ∀ x' b' z, z ∈ (F x' b').freeVars → z ∈ x'.vars ∨ z ∈ b'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · exact Or.inr (preData7_freeVars _ z h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using preData7_freeVars _ z h)
  have hFSub : ∀ x' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' b').subst v s = F (x'.subst v s) (b'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, preData7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (preData7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Push7 (.var 700) (.var 710) (.var hv0), PreData7 (.var 710), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (preData7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hP620 : Prov Δ1 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (d : Nat) (h1 : 0 < d) (h2 : d < 7)
        (hCons : ∀ {Δ : List Form} {t : Term}, TermBelow 800 t → Prov Δ (PreData7 t) → Prov Δ (PreData7 (push7 d t))) :
        Prov (.and (.eq (.var 700) (push7 d (.var 621))) (PreData7 (.var 621)) :: Δ1) (PreData7 (.var hv0)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 d (.var 621))) (PreData7 (.var 621)) :: Δ1
      have hExR : Prov Δ2 _ := push7_elim_cons 622 (by decide) (termBelow_num 800 d) (tbv 621) (tbv 710) (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (zero_lt_num h1) (num_lt_radix h2)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 d (tbv 621))) (to900v 710) (to900v 620)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hP620))
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (preData7_not_free (by simp [Term.vars]))) (hFr1 622 (by omega) (by omega))) (preData7_not_free (by simp [Term.vars])) hExR ?_
      let Δ3 := Form.and (.eq (.var 620) (push7 d (.var 622))) (Push7 (.var 621) (.var 710) (.var 622)) :: Δ2
      have hlt : Prov Δ3 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt)
        (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hER := allE_below hv0 (.var 622) _ (allBoundIn_imp (push7_boundIn _ _ _) (preData7_boundIn _)) (tbv 622) hIH
      simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), preData7_subst _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hER
      exact preData7_congr (to900 (termBelow_push7 d (tbv 622))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) (hCons (tbv 622) (impE hER (andER assumeHead)))
    refine preData7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (preData7_not_free (by simp [Term.vars])) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX (by decide) (by decide) preData7_cons_X) (stepD dP (by decide) (by decide) preData7_cons_P)
      (stepD dO (by decide) (by decide) preData7_cons_O)
    have hE := push7_elim_nil (tbv 710) (tbv 620)
      (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP620))
    exact preData7_congr (to900v 710) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hxs hb
  have hE := allE_below hv0 out _ (allBoundIn_imp (push7_boundIn _ _ _) (preData7_boundIn _)) ho (impE (impE hAll hDx) hDb)
  simp only [Form.subst, push7_subst_form _ _ _ hv0 (Or.inl (by decide)), preData7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free base hv0 out (termBelow_not_mem hb (by omega))] at hE
  exact impE hE hP

theorem push7_pushRun {Γ : List Form} {d n r base out : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hr : TermBelow 800 r) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h1 : Prov Γ (PushRun d n .zero r)) (h2 : Prov Γ (PushRun d n base out)) :
    Prov Γ (Push7 r base out) := by
  let F (n' d' b' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix)
      (.all hv0 (.all hv1 (.imp (PushRun d' n' .zero (.var hv0)) (.imp (PushRun d' n' b' (.var hv1)) (Push7 (.var hv0) b' (.var hv1)))))))
  have hFB : ∀ n' d' b', AllBoundIn 800 906 (F n' d' b') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _))))))
  have hFFV : ∀ n' d' b' z, z ∈ (F n' d' b').freeVars → z ∈ n'.vars ∨ z ∈ d'.vars ∨ z ∈ b'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨⟨h | h | h, h1⟩, h0⟩
    · simp only [Term.vars, List.not_mem_nil, false_or] at h; exact Or.inr (Or.inl h)
    · simp only [radix, term_vars_num, List.not_mem_nil, or_false] at h; exact Or.inr (Or.inl h)
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · simp [Term.vars] at h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases pushRun_freeVars _ _ _ _ z h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
  have hFSub : ∀ n' d' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n' d' b').subst v s = F (n'.subst v s) (d'.subst v s) (b'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), push7_subst_form _ _ _ v (by omega), radix, term_subst_num, Term.subst]
  have hAll := nat_ind_fn2 (Γ := Γ) F hFB hFFV hFSub
    (by
      refine impI (impI (allI hv0
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _)))
        (allI hv1 (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _))) (impI (impI ?_)))))
      let Δ0 := [PushRun (.var 710) .zero (.var 711) (.var hv1), PushRun (.var 710) .zero .zero (.var hv0),
                 .lt (.var 710) radix, .lt .zero (.var 710)]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _))))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
      have hE0 : Prov Δ2 _ := pushRun_elim_zero (tbv 710) tb0 (tbv 620)
        (pushRun_congr (to900v 710) (to900 tb0) (to900 tb0) (to900v hv0) (to900v 710) (to900 tb0) (to900 tb0) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      have hE1 : Prov Δ2 _ := pushRun_elim_zero (tbv 710) (tbv 711) (tbv 621)
        (pushRun_congr (to900v 710) (to900 tb0) (to900v 711) (to900v hv1) (to900v 710) (to900 tb0) (to900v 711) (to900v 621)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead)))
      exact push7_form_congr (to900 tb0) (to900v 711) (to900v 711) (to900v hv0) (to900v 711) (to900v hv1)
        (eqTrans (eqSymm hE0) (weakHead assumeHead)) (eqRefl _) (eqTrans (eqSymm hE1) assumeHead) (push7_nil (tbv 711)))
    (by
      let H := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
      have hFrH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 623)) → u ∉ H.freeVars := fun u hu =>
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
          intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))
      refine impI (impI (allI hv0 (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_cons (hFrH hv0 (Or.inl (by omega))) (freshInCtx_nil _))))
        (allI hv1 (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_cons (hFrH hv1 (Or.inl (by omega))) (freshInCtx_nil _)))) (impI (impI ?_)))))
      let Δ0 := [PushRun (.var 710) (.succ (.var 700)) (.var 711) (.var hv1), PushRun (.var 710) (.succ (.var 700)) .zero (.var hv0),
                 .lt (.var 710) radix, .lt .zero (.var 710), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 623 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
                (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 623 → u ∉ (Push7 (.var hv0) (.var 711) (.var hv1)).freeVars := fun u _ _ =>
        push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
      have hFr2 : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega)))
      have hEx1 : Prov Δ2 _ := pushRun_elim_succ 622 (by decide) (tbv 710) (tbv 700) tb0 (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv0)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 622 (hFr2 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hEx1 ?_
      let Δ3 := Form.and (.eq (.var 620) (push7T (.var 710) (.var 622))) (PushRun (.var 710) (.var 700) .zero (.var 622)) :: Δ2
      have hEx2 : Prov Δ3 _ := pushRun_elim_succ 623 (by decide) (tbv 710) (tbv 700) (tbv 711) (tbv 621)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v hv1)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900v 711) (to900v 621)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 623 (by omega) (by omega)))
        (hGNF 623 (by omega) (by omega)) hEx2 ?_
      let Δ4 := Form.and (.eq (.var 621) (push7T (.var 710) (.var 623))) (PushRun (.var 710) (.var 700) (.var 711) (.var 623)) :: Δ3
      have hIH : Prov Δ4 _ := impE (impE (inst_all_fn2 (F (.var 700)) (fun _ _ => hFB _ _ _)
        (fun z hz => by rcases hFFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun a b v hv s => by rw [hFSub _ a b v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hE0 := allE_below hv0 (.var 622) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _)))) (tbv 622) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 623) _
        (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _))) (tbv 623) hE0
      simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (622 : Nat) ≠ hv1 by decide] at hE1
      have hStep := push7_cons (tbv 710) (tbv 622) (tbv 711) (tbv 623)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (impE (impE hE1 (andER (weakHead assumeHead))) (andER assumeHead))
      exact push7_form_congr (to900 (termBelow_push7T (tbv 710) (tbv 622))) (to900v 711) (to900 (termBelow_push7T (tbv 710) (tbv 623)))
        (to900v hv0) (to900v 711) (to900v hv1)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) hStep) hn hd hb
  have hE0 := allE_below hv0 r _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _))))
    hr (impE (impE hAll hpos) hlt)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
    push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free d hv0 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 r (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv0 r (termBelow_not_mem hb (by omega))] at hE0
  have hE1 := allE_below hv1 out _
    (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (push7_boundIn _ _ _))) ho hE0
  simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv1 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv1 out (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free base hv1 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free r hv1 out (termBelow_not_mem hr (by omega))] at hE1
  exact impE (impE hE1 h1) h2

end Stair28ToHardy.RadixOpsPA


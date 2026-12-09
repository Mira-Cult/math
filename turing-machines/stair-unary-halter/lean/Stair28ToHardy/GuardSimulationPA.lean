import Stair28ToHardy.ClippingPA

/-!
# Full Simulation of the Original 6-State, 6-Symbol, 30-Arm Guard Machine in `BeeperPA.Spec.PA`

Simulates every positive cut and the initial unary guard entry of the exact original
machine `Stair28.SeededUnaryEntry.guard` directly inside `BeeperPA.Spec.PA`:
- Section 0: `CleanBelow`, time-abstracted `AtReach`, one-line `atReach_trans`,
  single-step `AtReach` rules, and `[guardTrace]`-context induction/instantiation combinators.
- Section 1: Primitive flights (`rightRun_reach`, `seek6_pa`, `lender6_pa`, `strip6_pa`,
  `paint_path_pa`, `scanL_qFX_pa`, `scanL_qFU_pa`, `low6_qFX_stop_pa`, `low6_qFX_blank_pa`,
  `low6_qFU_stop_pa`, `low6_qFU_blank_pa`, `high_turn6_pa`).
- Section 2: Macro flights (`compare_batch6_pa`, `plan_sound6_pa`, `paid_path6_pa`,
  `consume_zeros6_pa`, `unpaid_path6_pa`).
- Section 3: Main exports (`positive_cut_step`, `positive_guard_cut`, `initExtracted_to_atRow`).
-/
namespace Stair28ToHardy.GuardSimulationPA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA
open Stair28ToHardy.RadixOpsPA Stair28ToHardy.RadixOps2PA
open Stair28ToHardy.BlocksPaidPA Stair28ToHardy.PaidQueuePA
open Stair28ToHardy.ClippingPA
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## 0. `CleanBelow`, `AtReach`, and `[guardTrace]` Combinators -/

/-- A term avoiding both the guard-trace scratch/bound vars `{11,30,31,32,33,35,36,37}`
    and all Horn/PAKit bound variables `≥ 800`. -/
def CleanBelow (t : Term) : Prop := CleanTerm t ∧ TermBelow 800 t

theorem cb_zero : CleanBelow .zero := ⟨clean_zero, tb0⟩
theorem cb_num (n : Nat) : CleanBelow (.num n) := ⟨clean_num n, termBelow_num 800 n⟩
theorem cb_var {v : Nat} (hlo : 40 ≤ v) (hhi : v < 800) : CleanBelow (.var v) :=
  ⟨clean_var_hi hlo, termBelow_var hhi⟩
theorem cbv (v : Nat) (h : 40 ≤ v ∧ v < 800 := by decide) : CleanBelow (.var v) := cb_var h.1 h.2
theorem cb_succ {t : Term} (ht : CleanBelow t) : CleanBelow (.succ t) := ⟨clean_succ ht.1, termBelow_succ ht.2⟩
theorem cb_add {a b : Term} (ha : CleanBelow a) (hb : CleanBelow b) : CleanBelow (.add a b) :=
  ⟨clean_add ha.1 hb.1, termBelow_add ha.2 hb.2⟩
theorem cb_push7 (d : Nat) {t : Term} (ht : CleanBelow t) : CleanBelow (push7 d t) :=
  ⟨clean_push7 d ht.1, termBelow_push7 d ht.2⟩
theorem cb_push7T {d t : Term} (hd : CleanBelow d) (ht : CleanBelow t) : CleanBelow (push7T d t) :=
  ⟨clean_push7T hd.1 ht.1, termBelow_push7T hd.2 ht.2⟩
theorem cb_consT {h t : Term} (hh : CleanBelow h) (ht : CleanBelow t) : CleanBelow (consT h t) :=
  ⟨clean_consT hh.1 ht.1, termBelow_consT hh.2 ht.2⟩

/-- Time-abstracted macro-step reachability: for every time `850`, starting at
    `AtMode m1 (.var 850) q1 l1 r1` reaches `AtMode m2 t' q2 l2 r2` with `TimeRel s (.var 850) t'`. -/
def AtReach (s m1 m2 : Bool) (q1 l1 r1 q2 l2 r2 : Term) : Form :=
  .all 850 (.imp (AtMode m1 (.var 850) q1 l1 r1) (Reach s m2 (.var 850) q2 l2 r2))

theorem atReach_not_free {s m1 m2 : Bool} {u : Nat} {q1 l1 r1 q2 l2 r2 : Term}
    (hlo : 8 ≤ u) (hq1 : u ∉ q1.vars) (hl1 : u ∉ l1.vars) (hr1 : u ∉ r1.vars)
    (hq2 : u ∉ q2.vars) (hl2 : u ∉ l2.vars) (hr2 : u ∉ r2.vars) :
    u ∉ (AtReach s m1 m2 q1 l1 r1 q2 l2 r2).freeVars := by
  by_cases h850 : u = 850
  · subst h850; exact not_mem_freeVars_all_self 850 _
  · exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
      (not_mem_freeVars_atMode hlo (by simp [Term.vars, h850]) hq1 hl1 hr1)
      (not_mem_freeVars_reach hlo (by simp [Term.vars, h850]) hq2 hl2 hr2)))

theorem atReach_freeVars {s m1 m2 : Bool} {q1 l1 r1 q2 l2 r2 : Term} {z : Nat}
    (hz : 8 ≤ z) (h : z ∈ (AtReach s m1 m2 q1 l1 r1 q2 l2 r2).freeVars) :
    z ∈ q1.vars ∨ z ∈ l1.vars ∨ z ∈ r1.vars ∨ z ∈ q2.vars ∨ z ∈ l2.vars ∨ z ∈ r2.vars := by
  by_cases h1 : z ∈ q1.vars; · exact Or.inl h1
  by_cases h2 : z ∈ l1.vars; · exact Or.inr (Or.inl h2)
  by_cases h3 : z ∈ r1.vars; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : z ∈ q2.vars; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : z ∈ l2.vars; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  by_cases h6 : z ∈ r2.vars; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  exact False.elim (atReach_not_free hz h1 h2 h3 h4 h5 h6 h)

theorem atReach_safe (s m1 m2 : Bool) (x : Nat) (t q1 l1 r1 q2 l2 r2 : Term)
    (ht : CleanTerm t) (h850 : 850 ∉ t.vars) :
    SafeSubst x t (AtReach s m1 m2 q1 l1 r1 q2 l2 r2) := by
  unfold AtReach
  by_cases hx : x = 850
  · exact Or.inl hx.symm
  · exact Or.inr ⟨h850,
      safeSubst_atMode m1 x t (.var 850) q1 l1 r1 ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1,
      safeSubst_reach s m2 x t (.var 850) q2 l2 r2 ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2⟩

theorem atReach_subst (s m1 m2 : Bool) (x : Nat) (hx : (40 ≤ x ∧ x < 800) ∨ 937 ≤ x)
    (t q1 l1 r1 q2 l2 r2 : Term) :
    (AtReach s m1 m2 q1 l1 r1 q2 l2 r2).subst x t =
      AtReach s m1 m2 (q1.subst x t) (l1.subst x t) (r1.subst x t) (q2.subst x t) (l2.subst x t) (r2.subst x t) := by
  have h12 : 12 ≤ x := by omega
  have h35 : x ≠ 35 := by omega
  have h36 : x ≠ 36 := by omega
  have h37 : x ≠ 37 := by omega
  have h850 : 850 ≠ x := by omega
  unfold AtReach
  simp only [Form.subst, h850, ↓reduceIte]
  rw [subst_atMode m1 x t (.var 850) q1 l1 r1 h12 h35 h36,
      subst_reach s m2 x t (.var 850) q2 l2 r2 h12 h35 h36 h37]
  simp only [Term.subst, h850, ↓reduceIte]

theorem atReach_elim {Γ : List Form} {s m1 m2 : Bool} {t q1 l1 r1 q2 l2 r2 : Term}
    (ht : CleanTerm t) (hq1 : TermBelow 800 q1) (hl1 : TermBelow 800 l1) (hr1 : TermBelow 800 r1)
    (hq2 : TermBelow 800 q2) (hl2 : TermBelow 800 l2) (hr2 : TermBelow 800 r2)
    (hR : Prov Γ (AtReach s m1 m2 q1 l1 r1 q2 l2 r2))
    (hAt : Prov Γ (AtMode m1 t q1 l1 r1)) :
    Prov Γ (Reach s m2 t q2 l2 r2) := by
  have hE := allE 850 t (.imp (AtMode m1 (.var 850) q1 l1 r1) (Reach s m2 (.var 850) q2 l2 r2))
    ⟨safeSubst_atMode m1 850 t (.var 850) q1 l1 r1 ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1,
     safeSubst_reach s m2 850 t (.var 850) q2 l2 r2 ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2⟩ hR
  simp only [Form.subst] at hE
  rw [subst_atMode m1 850 t (.var 850) q1 l1 r1 (by decide) (by decide) (by decide),
      subst_reach s m2 850 t (.var 850) q2 l2 r2 (by decide) (by decide) (by decide) (by decide)] at hE
  simp only [Term.subst, ↓reduceIte,
    term_subst_of_not_free q1 850 t (termBelow_not_mem hq1 (by omega)),
    term_subst_of_not_free l1 850 t (termBelow_not_mem hl1 (by omega)),
    term_subst_of_not_free r1 850 t (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free q2 850 t (termBelow_not_mem hq2 (by omega)),
    term_subst_of_not_free l2 850 t (termBelow_not_mem hl2 (by omega)),
    term_subst_of_not_free r2 850 t (termBelow_not_mem hr2 (by omega))] at hE
  exact impE hE hAt

theorem atReach_intro {Γ : List Form} {s m1 m2 : Bool} {q1 l1 r1 q2 l2 r2 : Term}
    (h850Γ : FreshInCtx 850 Γ)
    (h : Prov (AtMode m1 (.var 850) q1 l1 r1 :: Γ) (Reach s m2 (.var 850) q2 l2 r2)) :
    Prov Γ (AtReach s m1 m2 q1 l1 r1 q2 l2 r2) :=
  allI 850 h850Γ (impI h)

theorem atReach_refl {Γ : List Form} {m : Bool} {q l r : Term}
    (h850Γ : FreshInCtx 850 Γ) (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r) :
    Prov Γ (AtReach false m m q l r q l r) :=
  atReach_intro h850Γ (reach_refl (clean_var_hi (by decide)) hq hl hr assumeHead)

theorem atReach_weaken_safe {Γ : List Form} {m1 m2 : Bool} {q1 l1 r1 q2 l2 r2 : Term}
    (h850Γ : FreshInCtx 850 Γ) (hq1 : CleanTerm q1) (hl1 : CleanTerm l1) (hr1 : CleanTerm r1)
    (h37Γ : FreshInCtx 37 Γ)
    (h : Prov Γ (AtReach true m1 m2 q1 l1 r1 q2 l2 r2)) :
    Prov Γ (AtReach false m1 m2 q1 l1 r1 q2 l2 r2) :=
  atReach_intro h850Γ (reach_weaken
    (freshInCtx_cons (not_mem_freeVars_atMode (by decide) (by simp [Term.vars])
      hq1.2.2.2.2.2.2.2 hl1.2.2.2.2.2.2.2 hr1.2.2.2.2.2.2.2) h37Γ)
    (impE (allE_self 850 _ (weakHead h)) assumeHead))

theorem atReach_congr {Γ : List Form} {s m1 m2 : Bool} {q1 l1 r1 q2 l2 r2 q1' l1' r1' q2' l2' r2' : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hq1 : CleanTerm q1) (hl1 : CleanTerm l1) (hr1 : CleanTerm r1)
    (hq2 : CleanTerm q2) (hl2 : CleanTerm l2) (hr2 : CleanTerm r2)
    (hq1' : CleanTerm q1') (hl1' : CleanTerm l1') (hr1' : CleanTerm r1')
    (hq2' : CleanTerm q2') (hl2' : CleanTerm l2') (hr2' : CleanTerm r2')
    (eq1 : Prov Γ (.eq q1 q1')) (el1 : Prov Γ (.eq l1 l1')) (er1 : Prov Γ (.eq r1 r1'))
    (eq2 : Prov Γ (.eq q2 q2')) (el2 : Prov Γ (.eq l2 l2')) (er2 : Prov Γ (.eq r2 r2'))
    (h : Prov Γ (AtReach s m1 m2 q1 l1 r1 q2 l2 r2)) :
    Prov Γ (AtReach s m1 m2 q1' l1' r1' q2' l2' r2') := by
  refine atReach_intro h850Γ ?_
  have hAt1 : Prov (AtMode m1 (.var 850) q1' l1' r1' :: Γ) (AtMode m1 (.var 850) q1 l1 r1) :=
    atMode_congr (clean_var_hi (by decide)) (clean_var_hi (by decide)) hq1' hq1 hl1' hl1 hr1' hr1
      (eqRefl _) (eqSymm (weakHead eq1)) (eqSymm (weakHead el1)) (eqSymm (weakHead er1)) assumeHead
  have hR : Prov (AtMode m1 (.var 850) q1' l1' r1' :: Γ) (Reach s m2 (.var 850) q2 l2 r2) :=
    impE (allE_self 850 _ (weakHead h)) hAt1
  exact reach_congr
    (freshInCtx_cons (not_mem_freeVars_atMode (by decide) (by simp [Term.vars])
      hq1'.2.2.2.2.2.2.2 hl1'.2.2.2.2.2.2.2 hr1'.2.2.2.2.2.2.2) h37Γ)
    (clean_var_hi (by decide)) hq2 hq2' hl2 hl2' hr2 hr2'
    (eqRefl _) (weakHead eq2) (weakHead el2) (weakHead er2) hR

/-- One-line macro-step transitivity for `AtReach` (zero time-variable callbacks!). -/
theorem atReach_trans {Γ : List Form} {s1 s2 m1 m2 m3 : Bool}
    {q1 l1 r1 q2 l2 r2 q3 l3 r3 : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hq1 : CleanBelow q1) (hl1 : CleanBelow l1) (hr1 : CleanBelow r1)
    (hq2 : TermBelow 800 q2) (hl2 : TermBelow 800 l2) (hr2 : TermBelow 800 r2)
    (hq3 : TermBelow 800 q3) (hl3 : TermBelow 800 l3) (hr3 : TermBelow 800 r3)
    (h1 : Prov Γ (AtReach s1 m1 m2 q1 l1 r1 q2 l2 r2))
    (h2 : Prov Γ (AtReach s2 m2 m3 q2 l2 r2 q3 l3 r3)) :
    Prov Γ (AtReach (s1 || s2) m1 m3 q1 l1 r1 q3 l3 r3) := by
  refine atReach_intro h850Γ ?_
  have hR1 : Prov (AtMode m1 (.var 850) q1 l1 r1 :: Γ) (Reach s1 m2 (.var 850) q2 l2 r2) :=
    impE (allE_self 850 _ (weakHead h1)) assumeHead
  exact reach_all_trans 850 (clean_var_hi (by decide)) (by decide)
    (termBelow_not_mem hq2 (by omega)) (termBelow_not_mem hl2 (by omega)) (termBelow_not_mem hr2 (by omega))
    (termBelow_not_mem hq3 (by omega)) (termBelow_not_mem hl3 (by omega)) (termBelow_not_mem hr3 (by omega))
    (freshInCtx_cons (not_mem_freeVars_atMode (by decide) (by simp [Term.vars])
      hq1.1.2.2.2.2.2.2.2 hl1.1.2.2.2.2.2.2.2 hr1.1.2.2.2.2.2.2.2) h37Γ)
    (clean_var_hi (by decide)) hR1 (weakHead h2)

theorem atReach_stepR {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardRightSpec q d q' w))
    {l r : Term} (h850Γ : FreshInCtx 850 Γ) (hl : CleanTerm l) (hr : CleanTerm r)
    (hTr : Prov Γ guardTrace) :
    Prov Γ (AtReach true false false (.num q) l (push7 d r) (.num q') (push7 w l) r) :=
  atReach_intro h850Γ (reach_of_stepR hArm (clean_var_hi (by decide)) hl hr (weakHead hTr) assumeHead)

theorem atReach_stepR_blank {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardRightSpec q dG q' w))
    {l : Term} (h850Γ : FreshInCtx 850 Γ) (hl : CleanTerm l) (hTr : Prov Γ guardTrace) :
    Prov Γ (AtReach true false false (.num q) l .zero (.num q') (push7 w l) .zero) :=
  atReach_intro h850Γ (reach_of_stepR_blank hArm (clean_var_hi (by decide)) hl (weakHead hTr) assumeHead)

theorem atReach_stepL {Γ : List Form} {q d q' w : Nat}
    (hArm : Derives (guardLeftSpec q d q' w))
    {l r : Term} (h850Γ : FreshInCtx 850 Γ) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hl : CleanTerm l) (hr : CleanTerm r) (hTr : Prov Γ guardTrace) :
    Prov Γ (AtReach true false true (.num q) l (push7 d r) (.num q') l (push7 w r)) :=
  atReach_intro h850Γ (reach_of_stepL hArm (clean_var_hi (by decide)) hl hr
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) (not_mem_vars_num 35 q) hl.2.2.2.2.2.1 (not_mem_vars_push7 35 d r hr.2.2.2.2.2.1)) h35Γ)
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) (not_mem_vars_num 36 q) hl.2.2.2.2.2.2.1 (not_mem_vars_push7 36 d r hr.2.2.2.2.2.2.1)) h36Γ)
    (weakHead hTr) assumeHead)

theorem atReach_stepL_rblank {Γ : List Form} {q q' w : Nat}
    (hArm : Derives (guardLeftSpec q dG q' w))
    {l : Term} (h850Γ : FreshInCtx 850 Γ) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ)
    (hl : CleanTerm l) (hTr : Prov Γ guardTrace) :
    Prov Γ (AtReach true false true (.num q) l .zero (.num q') l (push7 w .zero)) :=
  atReach_intro h850Γ (reach_of_stepL_rblank hArm (clean_var_hi (by decide)) hl
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) (not_mem_vars_num 35 q) hl.2.2.2.2.2.1 (by simp [Term.vars])) h35Γ)
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) (not_mem_vars_num 36 q) hl.2.2.2.2.2.2.1 (by simp [Term.vars])) h36Γ)
    (weakHead hTr) assumeHead)

theorem atReach_L_to_R_push7 {Γ : List Form} {d : Nat} (hd : d < 7) {q l r : Term}
    (h850Γ : FreshInCtx 850 Γ) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r) :
    Prov Γ (AtReach false true false q (push7 d l) r q l (push7 d r)) :=
  atReach_intro h850Γ (reach_L_to_R_push7 hd
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.1 (not_mem_vars_push7 35 d l hl.2.2.2.2.2.1) hr.2.2.2.2.2.1) h35Γ)
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.1 (not_mem_vars_push7 36 d l hl.2.2.2.2.2.2.1) hr.2.2.2.2.2.2.1) h36Γ)
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.2 (not_mem_vars_push7 37 d l hl.2.2.2.2.2.2.2) hr.2.2.2.2.2.2.2) h37Γ)
    (clean_var_hi (by decide)) hq hl hr (reach_refl (clean_var_hi (by decide)) hq (clean_push7 d hl) hr assumeHead))

theorem atReach_L_to_R_zero {Γ : List Form} {q r : Term}
    (h850Γ : FreshInCtx 850 Γ) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hq : CleanTerm q) (hr : CleanTerm r) :
    Prov Γ (AtReach false true false q .zero r q .zero (push7 dG r)) :=
  atReach_intro h850Γ (reach_L_to_R_zero
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.1 (by simp [Term.vars]) hr.2.2.2.2.2.1) h35Γ)
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.1 (by simp [Term.vars]) hr.2.2.2.2.2.2.1) h36Γ)
    (freshInCtx_cons (not_mem_freeVars_atRowL (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.2 (by simp [Term.vars]) hr.2.2.2.2.2.2.2) h37Γ)
    (clean_var_hi (by decide)) hq hr (reach_refl (clean_var_hi (by decide)) hq clean_zero hr assumeHead))

theorem atReach_R_to_L_push7 {Γ : List Form} {d : Nat} (hd : d < 7) {q l r : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hq : CleanTerm q) (hl : CleanTerm l) (hr : CleanTerm r) :
    Prov Γ (AtReach false false true q l (push7 d r) q (push7 d l) r) :=
  atReach_intro h850Γ (reach_R_to_L_push7 hd
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.2 hl.2.2.2.2.2.2.2 (not_mem_vars_push7 37 d r hr.2.2.2.2.2.2.2)) h37Γ)
    (clean_var_hi (by decide)) hq hl hr (reach_refl (clean_var_hi (by decide)) hq hl (clean_push7 d hr) assumeHead))

theorem atReach_R_to_L_zero {Γ : List Form} {q r : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ) (hq : CleanTerm q) (hr : CleanTerm r) :
    Prov Γ (AtReach false false true q .zero (push7 dG r) q .zero r) :=
  atReach_intro h850Γ (reach_R_to_L_zero
    (freshInCtx_cons (not_mem_freeVars_atRow (by decide) (by simp [Term.vars]) hq.2.2.2.2.2.2.2 (by simp [Term.vars]) (not_mem_vars_push7 37 dG r hr.2.2.2.2.2.2.2)) h37Γ)
    (clean_var_hi (by decide)) hq hr (reach_refl (clean_var_hi (by decide)) hq clean_zero (clean_push7 dG hr) assumeHead))

/-- Substitution-safety predicate for formulas built from Horn predicates (`[800, 937)`) and `AtReach` (`{11,35,36,37,850}`). -/
def SafeClean (f : Form) : Prop :=
  ∀ (v : Nat) (s : Term), ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) →
    (CleanTerm s ∧ TermOutside 800 937 s) → SafeSubst v s f

theorem safeClean_of_boundIn {hi : Nat} (hhi : hi ≤ 937) {f : Form} (hb : AllBoundIn 800 hi f) : SafeClean f :=
  fun _ _ _ hs => safe_of_boundIn_outside (allBoundIn_mono (by omega) hhi hb) hs.2

theorem safeClean_atReach (s m1 m2 : Bool) (q1 l1 r1 q2 l2 r2 : Term) :
    SafeClean (AtReach s m1 m2 q1 l1 r1 q2 l2 r2) :=
  fun v _ _ hs => atReach_safe s m1 m2 v _ q1 l1 r1 q2 l2 r2 hs.1 (fun hm => by rcases hs.2 850 hm with h | h <;> omega)

theorem safeClean_imp {p q : Form} (hp : SafeClean p) (hq : SafeClean q) : SafeClean (.imp p q) :=
  fun v s hv hs => ⟨hp v s hv hs, hq v s hv hs⟩

theorem safeClean_and {p q : Form} (hp : SafeClean p) (hq : SafeClean q) : SafeClean (.and p q) :=
  fun v s hv hs => ⟨hp v s hv hs, hq v s hv hs⟩

theorem safeClean_neg {p : Form} (hp : SafeClean p) : SafeClean (.neg p) :=
  fun v s hv hs => hp v s hv hs

theorem safeClean_eq (a b : Term) : SafeClean (.eq a b) := fun _ _ _ _ => trivial
theorem safeClean_lt (a b : Term) : SafeClean (.lt a b) := fun _ _ _ _ => trivial

theorem safeClean_all_hi {x : Nat} (hlo : 800 ≤ x) (hhi : x < 937) {p : Form} (hp : SafeClean p) :
    SafeClean (.all x p) := fun v s hv hs =>
  Or.inr ⟨fun hm => by rcases hs.2 x hm with h | h <;> omega, hp v s hv hs⟩

theorem safeClean_ex_hi {x : Nat} (hlo : 800 ≤ x) (hhi : x < 937) {p : Form} (hp : SafeClean p) :
    SafeClean (.ex x p) := safeClean_neg (safeClean_all_hi hlo hhi (safeClean_neg hp))

theorem cleanOutside_of_cb {t : Term} (ht : CleanBelow t) : CleanTerm t ∧ TermOutside 800 937 t :=
  ⟨ht.1, fun u hu => Or.inl (ht.2 u hu)⟩

theorem cleanOutside_var_ge {y : Nat} (hy : 937 ≤ y) : CleanTerm (.var y) ∧ TermOutside 800 937 (.var y) :=
  ⟨clean_var_hi (by omega), termOutside_var_ge hy⟩

/-- Instantiate a single free variable `x ≥ 8` inside context `[guardTrace]`. -/
theorem inst_trace_var {x : Nat} {s : Term} {f : Form}
    (hx : 8 ≤ x) (hSafe : SafeSubst x s f) (h : Prov [guardTrace] f) :
    Prov [guardTrace] (f.subst x s) :=
  allE x s f hSafe (allI x (freshInCtx_cons (guardTrace_not_free hx) (freshInCtx_nil _)) h)

/-- Lift a `[guardTrace]`-proved formula to any `Γ` carrying `Prov Γ guardTrace`. -/
theorem lift_from_trace {Γ : List Form} {f : Form} (hTr : Prov Γ guardTrace) (h : Prov [guardTrace] f) :
    Prov Γ f :=
  impE (ofDerives (Γ := Γ) (impI h)) hTr

/-- Freshness in `[guardTrace]` for any variable `≥ 8`. -/
theorem frTrace {u : Nat} (hu : 8 ≤ u) : FreshInCtx u [guardTrace] :=
  freshInCtx_cons (guardTrace_not_free hu) (freshInCtx_nil _)

/-- `nat_ind` in `[guardTrace]` for a `SafeClean` formula `F` over `1` induction var (`700`) and `4` extra params (`701..704`). -/
theorem trace_nat_ind5 {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hS : ∀ a b c d e, SafeClean (F a b c d e))
    (hFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars)
    (hSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    (hZero : Prov [guardTrace] (F .zero (.var 701) (.var 702) (.var 703) (.var 704)))
    (hStep : Prov [.all 701 (.all 702 (.all 703 (.all 704 (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704))))), guardTrace]
                  (F (.succ (.var 700)) (.var 701) (.var 702) (.var 703) (.var 704)))
    {t0 t1 t2 t3 t4 : Term} (h0 : CleanBelow t0) (h1 : CleanBelow t1) (h2 : CleanBelow t2)
    (h3 : CleanBelow t3) (h4 : CleanBelow t4) (hTr : Prov Γ guardTrace) :
    Prov Γ (F t0 t1 t2 t3 t4) := by
  let P (x : Term) := Form.all 701 (.all 702 (.all 703 (.all 704 (F x (.var 701) (.var 702) (.var 703) (.var 704)))))
  have hPSub : ∀ x s, (P x).subst 700 s = P (x.subst 700 s) := fun x s => by
    simp only [P, Form.subst, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide,
      show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 700 (Or.inl ⟨by decide, by decide⟩), Term.subst]
  have hInd : Prov [guardTrace] (.all 700 (P (.var 700))) := by
    refine indOn 700 (P (.var 700)) (frTrace (by decide)) ?_ ?_
    · rw [hPSub]; simp only [Term.subst, ↓reduceIte]
      exact allI 701 (frTrace (by decide)) (allI 702 (frTrace (by decide)) (allI 703 (frTrace (by decide)) (allI 704 (frTrace (by decide)) hZero)))
    · rw [hPSub]; simp only [Term.subst, ↓reduceIte]
      have hFrP : ∀ u, 701 ≤ u → u ≤ 704 → FreshInCtx u [P (.var 700), guardTrace] := fun u hu1 hu2 =>
        freshInCtx_cons (by
          intro hm; simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨⟨⟨h, h4'⟩, h3'⟩, h2'⟩, h1'⟩
          rcases hFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega))
      exact allI 701 (hFrP 701 (by omega) (by omega)) (allI 702 (hFrP 702 (by omega) (by omega))
        (allI 703 (hFrP 703 (by omega) (by omega)) (allI 704 (hFrP 704 (by omega) (by omega)) hStep)))
  have hBase : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)) :=
    allE_self 704 _ (allE_self 703 _ (allE_self 702 _ (allE_self 701 _ (allE_self 700 _ hInd))))
  have bStep : ∀ {v y : Nat} {a b c d e : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y)) (d.subst v (.var y)) (e.subst v (.var y))) := by
    intro v y a b c d e hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hS a b c d e v (.var y) hv (cleanOutside_var_ge hy)) h
    rwa [hSub a b c d e v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c d e : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s)) := by
    intro v s a b c d e hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hS a b c d e v s (Or.inr hv) (cleanOutside_of_cb hs)) h
    rwa [hSub a b c d e v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hBase
  simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 943) (Or.inl ⟨by decide, by decide⟩) (by decide) b3
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide] at b4
  have b5 := bStep (v := 704) (y := 944) (Or.inl ⟨by decide, by decide⟩) (by decide) b4
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide] at b5
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := t0) (by decide) h0 b5
  simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := t1) (by decide) h1 i1
  simp only [Term.subst, ↓reduceIte, nf 941 t1 h0 (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := t2) (by decide) h2 i2
  simp only [Term.subst, ↓reduceIte, nf 942 t2 h0 (by omega), nf 942 t2 h1 (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide] at i3
  have i4 := iStep (v := 943) (s := t3) (by decide) h3 i3
  simp only [Term.subst, ↓reduceIte, nf 943 t3 h0 (by omega), nf 943 t3 h1 (by omega), nf 943 t3 h2 (by omega), show (944:Nat)≠943 by decide] at i4
  have i5 := iStep (v := 944) (s := t4) (by decide) h4 i4
  simp only [Term.subst, ↓reduceIte, nf 944 t4 h0 (by omega), nf 944 t4 h1 (by omega), nf 944 t4 h2 (by omega), nf 944 t4 h3 (by omega)] at i5
  exact lift_from_trace hTr i5

/-- Instantiate inner `.all 701..704` of `trace_nat_ind5` at any `CleanBelow` terms (safe via `941..944` bounce). -/
theorem inst_all4_clean {Γ : List Form} (G : Term → Term → Term → Term → Form)
    (hS : ∀ a b c d, SafeClean (G a b c d))
    (hFV : ∀ a b c d z, 8 ≤ z → z ∈ (G a b c d).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z = 700)
    (hSub : ∀ a b c d v, ((701 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (G a b c d).subst v s = G (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    {t1 t2 t3 t4 : Term} (h1 : CleanBelow t1) (h2 : CleanBelow t2) (h3 : CleanBelow t3) (h4 : CleanBelow t4)
    (hAll : Prov Γ (.all 701 (.all 702 (.all 703 (.all 704 (G (.var 701) (.var 702) (.var 703) (.var 704))))))) :
    Prov Γ (G t1 t2 t3 t4) := by
  let H := Form.all 701 (.all 702 (.all 703 (.all 704 (G (.var 701) (.var 702) (.var 703) (.var 704)))))
  have hFrH : ∀ u, 941 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
      rcases hFV _ _ _ _ u (by omega) h with h' | h' | h' | h' | h'
      · simp [Term.vars] at h'; omega
      · simp [Term.vars] at h'; omega
      · simp [Term.vars] at h'; omega
      · simp [Term.vars] at h'; omega
      · omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.all 941 (.all 942 (.all 943 (.all 944 (G (.var 941) (.var 942) (.var 943) (.var 944))))))) := by
    refine impI (allI 941 (hFrH 941 (by omega)) (allI 942 (hFrH 942 (by omega)) (allI 943 (hFrH 943 (by omega)) (allI 944 (hFrH 944 (by omega)) ?_))))
    have e1 := allE 701 (.var 941) (.all 702 (.all 703 (.all 704 (G (.var 701) (.var 702) (.var 703) (.var 704)))))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ 701 (.var 941) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩⟩⟩) (assumeHead : Prov [H] H)
    simp only [Form.subst, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide, ↓reduceIte,
      hSub _ _ _ _ 701 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE 702 (.var 942) (.all 703 (.all 704 (G (.var 941) (.var 702) (.var 703) (.var 704))))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ 702 (.var 942) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩⟩) e1
    simp only [Form.subst, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide, show (941:Nat)≠702 by decide, ↓reduceIte,
      hSub _ _ _ _ 702 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE 703 (.var 943) (.all 704 (G (.var 941) (.var 942) (.var 703) (.var 704)))
      (Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ 703 (.var 943) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩) e2
    simp only [Form.subst, show (704:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, ↓reduceIte,
      hSub _ _ _ _ 703 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE 704 (.var 944) (G (.var 941) (.var 942) (.var 943) (.var 704))
      (hS _ _ _ _ 704 (.var 944) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))) e3
    simpa only [hSub _ _ _ _ 704 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide, ↓reduceIte] using e4
  have hHi := impE (ofDerives (Γ := Γ) hBounce) hAll
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := allE 941 t1 (.all 942 (.all 943 (.all 944 (G (.var 941) (.var 942) (.var 943) (.var 944)))))
    (Or.inr ⟨termBelow_not_mem h1.2 (by omega), Or.inr ⟨termBelow_not_mem h1.2 (by omega),
      Or.inr ⟨termBelow_not_mem h1.2 (by omega), hS _ _ _ _ 941 t1 (Or.inr (by decide)) (cleanOutside_of_cb h1)⟩⟩⟩) hHi
  simp only [Form.subst, show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide, ↓reduceIte,
    hSub _ _ _ _ 941 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE 942 t2 (.all 943 (.all 944 (G t1 (.var 942) (.var 943) (.var 944))))
    (Or.inr ⟨termBelow_not_mem h2.2 (by omega), Or.inr ⟨termBelow_not_mem h2.2 (by omega),
      hS _ _ _ _ 942 t2 (Or.inr (by decide)) (cleanOutside_of_cb h2)⟩⟩) i1
  simp only [Form.subst, show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide, ↓reduceIte,
    hSub _ _ _ _ 942 (Or.inr (by decide)), Term.subst, nf 942 t2 h1 (by omega)] at i2
  have i3 := allE 943 t3 (.all 944 (G t1 t2 (.var 943) (.var 944)))
    (Or.inr ⟨termBelow_not_mem h3.2 (by omega),
      hS _ _ _ _ 943 t3 (Or.inr (by decide)) (cleanOutside_of_cb h3)⟩) i2
  simp only [Form.subst, show (944:Nat)≠943 by decide, ↓reduceIte,
    hSub _ _ _ _ 943 (Or.inr (by decide)), Term.subst, nf 943 t3 h1 (by omega), nf 943 t3 h2 (by omega)] at i3
  have i4 := allE 944 t4 (G t1 t2 t3 (.var 944)) (hS _ _ _ _ 944 t4 (Or.inr (by decide)) (cleanOutside_of_cb h4)) i3
  simpa only [hSub _ _ _ _ 944 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    nf 944 t4 h1 (by omega), nf 944 t4 h2 (by omega), nf 944 t4 h3 (by omega)] using i4

/-- Strong induction in `[guardTrace]` for a `SafeClean` formula `F` over `1` induction var (`700`) and `4` extra params (`701..704`). -/
theorem trace_strong_ind5 {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hS : ∀ a b c d e, SafeClean (F a b c d e))
    (hFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars)
    (hSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704)))))), guardTrace]
                  (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))
    {t0 t1 t2 t3 t4 : Term} (h0 : CleanBelow t0) (h1 : CleanBelow t1) (h2 : CleanBelow t2)
    (h3 : CleanBelow t3) (h4 : CleanBelow t4) (hTr : Prov Γ guardTrace) :
    Prov Γ (F t0 t1 t2 t3 t4) := by
  let P (x : Term) := Form.all 701 (.all 702 (.all 703 (.all 704 (F x (.var 701) (.var 702) (.var 703) (.var 704)))))
  have hPSub : ∀ x s, (P x).subst 700 s = P (x.subst 700 s) := fun x s => by
    simp only [P, Form.subst, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide,
      show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 700 (Or.inl ⟨by decide, by decide⟩), Term.subst]
  have hInd : Prov [guardTrace] (.all 700 (P (.var 700))) := by
    refine strongIndOn 700 709 (P (.var 700)) (by decide) (frTrace (by decide)) (frTrace (by decide))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ _ 700 (.var 709) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_of_cb (cbv 709))⟩⟩⟩⟩) ?_
    rw [hPSub]; simp only [Term.subst, ↓reduceIte]
    have hFrH : ∀ u, 701 ≤ u → u ≤ 704 → FreshInCtx u [.bAll 709 (.var 700) (P (.var 709)), guardTrace] := fun u hu1 hu2 =>
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, P, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
        · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
        · rcases hFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega))
    exact allI 701 (hFrH 701 (by omega) (by omega)) (allI 702 (hFrH 702 (by omega) (by omega))
      (allI 703 (hFrH 703 (by omega) (by omega)) (allI 704 (hFrH 704 (by omega) (by omega)) hStep)))
  have hBase : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)) :=
    allE_self 704 _ (allE_self 703 _ (allE_self 702 _ (allE_self 701 _ (allE_self 700 _ hInd))))
  have bStep : ∀ {v y : Nat} {a b c d e : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y)) (d.subst v (.var y)) (e.subst v (.var y))) := by
    intro v y a b c d e hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hS a b c d e v (.var y) hv (cleanOutside_var_ge hy)) h
    rwa [hSub a b c d e v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c d e : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s)) := by
    intro v s a b c d e hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hS a b c d e v s (Or.inr hv) (cleanOutside_of_cb hs)) h
    rwa [hSub a b c d e v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hBase
  simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 943) (Or.inl ⟨by decide, by decide⟩) (by decide) b3
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide] at b4
  have b5 := bStep (v := 704) (y := 944) (Or.inl ⟨by decide, by decide⟩) (by decide) b4
  simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide] at b5
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := t0) (by decide) h0 b5
  simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := t1) (by decide) h1 i1
  simp only [Term.subst, ↓reduceIte, nf 941 t1 h0 (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := t2) (by decide) h2 i2
  simp only [Term.subst, ↓reduceIte, nf 942 t2 h0 (by omega), nf 942 t2 h1 (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide] at i3
  have i4 := iStep (v := 943) (s := t3) (by decide) h3 i3
  simp only [Term.subst, ↓reduceIte, nf 943 t3 h0 (by omega), nf 943 t3 h1 (by omega), nf 943 t3 h2 (by omega), show (944:Nat)≠943 by decide] at i4
  have i5 := iStep (v := 944) (s := t4) (by decide) h4 i4
  simp only [Term.subst, ↓reduceIte, nf 944 t4 h0 (by omega), nf 944 t4 h1 (by omega), nf 944 t4 h2 (by omega), nf 944 t4 h3 (by omega)] at i5
  exact lift_from_trace hTr i5

/-- Instantiate bounded universal IH `.bAll 709 (.var 700) (.all 701..704 F)` at any `CleanBelow` terms. -/
theorem inst_ball4_clean {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hS : ∀ a b c d e, SafeClean (F a b c d e))
    (hFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars)
    (hSub : ∀ a b c d e v, ((701 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    {k t1 t2 t3 t4 : Term} (hk : CleanBelow k) (h1 : CleanBelow t1) (h2 : CleanBelow t2) (h3 : CleanBelow t3) (h4 : CleanBelow t4)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))))
    (hlt : Prov Γ (.lt k (.var 700))) :
    Prov Γ (F k t1 t2 t3 t4) := by
  let H := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
  have hFrH : ∀ u, 940 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 940 (.var 700) (.all 941 (.all 942 (.all 943 (.all 944 (F (.var 940) (.var 941) (.var 942) (.var 943) (.var 944)))))))) := by
    refine impI (bAllI 940 (.var 700) (hFrH 940 (by omega))
      (allI 941 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrH 941 (by omega)))
        (allI 942 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrH 942 (by omega)))
          (allI 943 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrH 943 (by omega)))
            (allI 944 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFrH 944 (by omega))) ?_)))))
    have e0 := bAllE 709 (.var 700) (.var 940) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704)))))) (by simp [Term.vars])
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ _ 709 (.var 940) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩⟩⟩⟩)
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (701:Nat)≠709 by decide, show (702:Nat)≠709 by decide, show (703:Nat)≠709 by decide, show (704:Nat)≠709 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e0
    have e1 := allE 701 (.var 941) (.all 702 (.all 703 (.all 704 (F (.var 940) (.var 701) (.var 702) (.var 703) (.var 704)))))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ _ 701 (.var 941) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩⟩⟩) e0
    simp only [Form.subst, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide, show (940:Nat)≠701 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 701 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE 702 (.var 942) (.all 703 (.all 704 (F (.var 940) (.var 941) (.var 702) (.var 703) (.var 704))))
      (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ _ 702 (.var 942) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩⟩) e1
    simp only [Form.subst, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 702 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE 703 (.var 943) (.all 704 (F (.var 940) (.var 941) (.var 942) (.var 703) (.var 704)))
      (Or.inr ⟨by simp [Term.vars],
        hS _ _ _ _ _ 703 (.var 943) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))⟩) e2
    simp only [Form.subst, show (704:Nat)≠703 by decide, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 703 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE 704 (.var 944) (F (.var 940) (.var 941) (.var 942) (.var 943) (.var 704))
      (hS _ _ _ _ _ 704 (.var 944) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))) e3
    simpa only [hSub _ _ _ _ _ 704 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide, ↓reduceIte] using e4
  have hHi := impE (ofDerives (Γ := Γ) hBounce) hIH
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i0 := bAllE 940 (.var 700) k (.all 941 (.all 942 (.all 943 (.all 944 (F (.var 940) (.var 941) (.var 942) (.var 943) (.var 944)))))) (by simp [Term.vars])
    (Or.inr ⟨termBelow_not_mem hk.2 (by omega), Or.inr ⟨termBelow_not_mem hk.2 (by omega),
      Or.inr ⟨termBelow_not_mem hk.2 (by omega), Or.inr ⟨termBelow_not_mem hk.2 (by omega),
        hS _ _ _ _ _ 940 k (Or.inr (by decide)) (cleanOutside_of_cb hk)⟩⟩⟩⟩) hHi hlt
  simp only [Form.subst, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE 941 t1 (.all 942 (.all 943 (.all 944 (F k (.var 941) (.var 942) (.var 943) (.var 944)))))
    (Or.inr ⟨termBelow_not_mem h1.2 (by omega), Or.inr ⟨termBelow_not_mem h1.2 (by omega),
      Or.inr ⟨termBelow_not_mem h1.2 (by omega), hS _ _ _ _ _ 941 t1 (Or.inr (by decide)) (cleanOutside_of_cb h1)⟩⟩⟩) i0
  simp only [Form.subst, show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst, nf 941 t1 hk (by omega)] at i1
  have i2 := allE 942 t2 (.all 943 (.all 944 (F k t1 (.var 942) (.var 943) (.var 944))))
    (Or.inr ⟨termBelow_not_mem h2.2 (by omega), Or.inr ⟨termBelow_not_mem h2.2 (by omega),
      hS _ _ _ _ _ 942 t2 (Or.inr (by decide)) (cleanOutside_of_cb h2)⟩⟩) i1
  simp only [Form.subst, show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst, nf 942 t2 hk (by omega), nf 942 t2 h1 (by omega)] at i2
  have i3 := allE 943 t3 (.all 944 (F k t1 t2 (.var 943) (.var 944)))
    (Or.inr ⟨termBelow_not_mem h3.2 (by omega),
      hS _ _ _ _ _ 943 t3 (Or.inr (by decide)) (cleanOutside_of_cb h3)⟩) i2
  simp only [Form.subst, show (944:Nat)≠943 by decide, ↓reduceIte,
    hSub _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst, nf 943 t3 hk (by omega), nf 943 t3 h1 (by omega), nf 943 t3 h2 (by omega)] at i3
  have i4 := allE 944 t4 (F k t1 t2 t3 (.var 944)) (hS _ _ _ _ _ 944 t4 (Or.inr (by decide)) (cleanOutside_of_cb h4)) i3
  simpa only [hSub _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    nf 944 t4 hk (by omega), nf 944 t4 h1 (by omega), nf 944 t4 h2 (by omega), nf 944 t4 h3 (by omega)] using i4

/-! ## 1. Primitive Guard Flights -/

/-- Generic right-moving constant-glyph scan (`rightRun` in `TwoProtectorCut.lean`):
    given `guardRightSpec q x q y`, scans `n` copies of `x` on the right into `n` copies of `y` on the left. -/
theorem rightRun_reach {Γ : List Form} {q x y : Nat}
    (hArm : Derives (guardRightSpec q x q y))
    {n l r lFull rFull : Term}
    (hn : CleanBelow n) (hl : CleanBelow l) (hr : CleanBelow r) (hlF : CleanBelow lFull) (hrF : CleanBelow rFull)
    (hTr : Prov Γ guardTrace)
    (hR : Prov Γ (PushRun (.num x) n r rFull)) (hL : Prov Γ (PushRun (.num y) n l lFull)) :
    Prov Γ (AtReach false false false (.num q) l rFull (.num q) lFull r) := by
  let F (n' l' r' lF' rF' : Term) : Form :=
    .imp (PushRun (.num x) n' r' rF') (.imp (PushRun (.num y) n' l' lF')
      (AtReach false false false (.num q) l' rF' (.num q) lF' r'))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _))
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2 | h3
    · rcases pushRun_freeVars _ _ _ _ z h1 with h' | h' | h' | h'
      · rw [term_vars_num] at h'; simp at h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · rcases pushRun_freeVars _ _ _ _ z h2 with h' | h' | h' | h'
      · rw [term_vars_num] at h'; simp at h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases atReach_freeVars hz h3 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z q h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
      · exact False.elim (not_mem_vars_num z q h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inl h'))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, pushRun_subst _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F n l r lFull rFull) := trace_nat_ind5 F hFS hFFV hFSub
    (by
      refine impI (impI ?_)
      let Δ := [PushRun (.num y) .zero (.var 701) (.var 703), PushRun (.num x) .zero (.var 702) (.var 704), guardTrace]
      have hFr : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u y) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (not_mem_vars_num u x) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (frTrace (by omega)))
      have eR : Prov Δ (.eq (.var 704) (.var 702)) := pushRun_elim_zero (termBelow_num 800 x) (tbv 702) (tbv 704) (weakHead assumeHead)
      have eL : Prov Δ (.eq (.var 703) (.var 701)) := pushRun_elim_zero (termBelow_num 800 y) (tbv 701) (tbv 703) assumeHead
      exact atReach_congr (hFr 850 (Or.inr rfl)) (hFr 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num q) (cbv 701).1 (cbv 702).1 (clean_num q) (cbv 701).1 (cbv 702).1
        (clean_num q) (cbv 701).1 (cbv 704).1 (clean_num q) (cbv 703).1 (cbv 702).1
        (eqRefl _) (eqRefl _) (eqSymm eR) (eqRefl _) (eqSymm eL) (eqRefl _)
        (atReach_refl (hFr 850 (Or.inr rfl)) (clean_num q) (cbv 701).1 (cbv 702).1))
    (by
      refine impI (impI ?_)
      let IH := Form.all 701 (.all 702 (.all 703 (.all 704 (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))))
      let Δ0 := [PushRun (.num y) (.succ (.var 700)) (.var 701) (.var 703),
        PushRun (.num x) (.succ (.var 700)) (.var 702) (.var 704), IH, guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 602) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u y) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (not_mem_vars_num u x) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hm with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                             rcases hFFV (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega))))
      have hGNF : ∀ u, 600 ≤ u → u ≤ 602 → u ∉ (AtReach false false false (.num q) (.var 701) (.var 704) (.num q) (.var 703) (.var 702)).freeVars :=
        fun u h1 h2 => atReach_not_free (by omega) (not_mem_vars_num u q) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u q) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      -- Split `PushRun x (succ n) r rFull` → `rFull = push7 x 600 ∧ PushRun x n r 600`
      have hER : Prov Δ0 (.ex 600 (.and (.eq (.var 704) (push7 x (.var 600))) (PushRun (.num x) (.var 700) (.var 702) (.var 600)))) :=
        pushRun_elim_succ 600 (by decide) (termBelow_num 800 x) (tbv 700) (tbv 702) (tbv 704)
          ⟨not_mem_vars_num 600 x, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
      refine exE 600 (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGNF 600 (by omega) (by omega)) hER ?_
      let Δ1 := Form.and (.eq (.var 704) (push7 x (.var 600))) (PushRun (.num x) (.var 700) (.var 702) (.var 600)) :: Δ0
      -- Get `601 = PushRun y n (push7 y l)` (equals `lFull` via `pushRun_snoc` + `pushRun_unique`!)
      have hExL : Prov Δ1 (.ex 601 (PushRun (.num y) (.var 700) (push7 y (.var 701)) (.var 601))) :=
        pushRun_total 601 (by decide) (termBelow_num 800 y) (tbv 700) (termBelow_push7 y (tbv 701))
          ⟨not_mem_vars_num 601 y, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (pushRun_not_free (not_mem_vars_num u x) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      refine exE 601 (hFr1 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hExL ?_
      let Δ2 := PushRun (.num y) (.var 700) (push7 y (.var 701)) (.var 601) :: Δ1
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u y) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr1 u (by omega))
      have hEqL : Prov Δ2 (.eq (.var 601) (.var 703)) :=
        pushRun_unique (termBelow_num 800 y) (termBelow_succ (tbv 700)) (tbv 701) (tbv 601) (tbv 703)
          (pushRun_snoc (termBelow_num 800 y) (tbv 700) (tbv 701) (tbv 601) assumeHead) (weakHead (weakHead assumeHead))
      have hStep1 : Prov Δ2 (AtReach true false false (.num q) (.var 701) (push7 x (.var 600)) (.num q) (push7 y (.var 701)) (.var 600)) :=
        atReach_stepR hArm (hFr2 850 (Or.inr rfl)) (cbv 701).1 (cbv 600).1 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hIH2 : Prov Δ2 (F (.var 700) (push7 y (.var 701)) (.var 702) (.var 601) (.var 600)) :=
        inst_all4_clean (fun b c d e => F (.var 700) b c d e) (fun _ _ _ _ => hFS _ _ _ _ _)
          (fun _ _ _ _ z hz h => by rcases hFFV _ _ _ _ _ z hz h with h' | h' | h' | h' | h'
                                    · simp [Term.vars] at h'; exact Or.inr (Or.inr (Or.inr (Or.inr h')))
                                    · exact Or.inl h'
                                    · exact Or.inr (Or.inl h')
                                    · exact Or.inr (Or.inr (Or.inl h'))
                                    · exact Or.inr (Or.inr (Or.inr (Or.inl h'))))
          (fun b c d e v hv s => by rw [hFSub (.var 700) b c d e v (by omega)]; simp [Term.subst, show (700:Nat)≠v by omega])
          (cb_push7 y (cbv 701)) (cbv 702) (cbv 601) (cbv 600) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hRest : Prov Δ2 (AtReach false false false (.num q) (push7 y (.var 701)) (.var 600) (.num q) (.var 601) (.var 702)) :=
        impE (impE hIH2 (andER (weakHead assumeHead))) assumeHead
      have hComb : Prov Δ2 (AtReach true false false (.num q) (.var 701) (push7 x (.var 600)) (.num q) (.var 601) (.var 702)) :=
        atReach_trans (hFr2 850 (Or.inr rfl)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num q) (cbv 701) (cb_push7 x (cbv 600)) (termBelow_num 800 q) (termBelow_push7 y (tbv 701)) (tbv 600)
          (termBelow_num 800 q) (tbv 601) (tbv 702) hStep1 hRest
      exact atReach_congr (hFr2 850 (Or.inr rfl)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num q) (cbv 701).1 (cb_push7 x (cbv 600)).1 (clean_num q) (cbv 601).1 (cbv 702).1
        (clean_num q) (cbv 701).1 (cbv 704).1 (clean_num q) (cbv 703).1 (cbv 702).1
        (eqRefl _) (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) hEqL (eqRefl _)
        (atReach_weaken_safe (hFr2 850 (Or.inr rfl)) (clean_num q) (cbv 701).1 (cb_push7 x (cbv 600)).1 (hFr2 37 (Or.inl ⟨by omega, by omega⟩)) hComb))
    hn hl hr hlF hrF hTr
  exact impE (impE hAll hR) hL

/-- `seek6`: scan `n` copies of `dX` in `qRESTORE`, then turn left on `dP` into `qFETCH` (strict). -/
theorem seek6_pa {Γ : List Form} {n l r lFull rFull : Term}
    (h850Γ : FreshInCtx 850 Γ) (h35Γ : FreshInCtx 35 Γ) (h36Γ : FreshInCtx 36 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hn : CleanBelow n) (hl : CleanBelow l) (hr : CleanBelow r) (hlF : CleanBelow lFull) (hrF : CleanBelow rFull)
    (hTr : Prov Γ guardTrace)
    (hR : Prov Γ (PushRun (.num dX) n (push7 dP r) rFull)) (hL : Prov Γ (PushRun (.num dX) n l lFull)) :
    Prov Γ (AtReach true false true (.num qRESTORE) l rFull (.num qFETCH) lFull (push7 dP r)) := by
  have h1 := rightRun_reach arm_5_X hn hl (cb_push7 dP hr) hlF hrF hTr hR hL
  have h2 := atReach_stepL arm_5_P h850Γ h35Γ h36Γ hlF.1 hr.1 hTr
  exact atReach_trans h850Γ h37Γ (cb_num qRESTORE) hl hrF
    (termBelow_num 800 qRESTORE) hlF.2 (termBelow_push7 dP hr.2)
    (termBelow_num 800 qFETCH) hlF.2 (termBelow_push7 dP hr.2) h1 h2

/-- `lender6`: scan `n` copies of `dX` into `dO` in `qSTRIP`, then cross `dP` into `qRESTORE` (strict). -/
theorem lender6_pa {Γ : List Form} {n l r lFull rFull : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hn : CleanBelow n) (hl : CleanBelow l) (hr : CleanBelow r) (hlF : CleanBelow lFull) (hrF : CleanBelow rFull)
    (hTr : Prov Γ guardTrace)
    (hR : Prov Γ (PushRun (.num dX) n (push7 dP r) rFull)) (hL : Prov Γ (PushRun (.num dO) n l lFull)) :
    Prov Γ (AtReach true false false (.num qSTRIP) l rFull (.num qRESTORE) (push7 dP lFull) r) := by
  have h1 := rightRun_reach arm_2_X hn hl (cb_push7 dP hr) hlF hrF hTr hR hL
  have h2 := atReach_stepR arm_2_P h850Γ hlF.1 hr.1 hTr
  exact atReach_trans h850Γ h37Γ (cb_num qSTRIP) hl hrF
    (termBelow_num 800 qSTRIP) hlF.2 (termBelow_push7 dP hr.2)
    (termBelow_num 800 qRESTORE) (termBelow_push7 dP hlF.2) hr.2 h1 h2

/-- `strip6`: genuine positive entry from `qFETCH` on `dG :: P^z ++ X^(c+1) ++ P :: r` to `qRESTORE` (strict). -/
theorem strip6_pa {Γ : List Form} {z c pad r rX rFull bPad oPad : Term}
    (h850Γ : FreshInCtx 850 Γ) (h37Γ : FreshInCtx 37 Γ)
    (hz : CleanBelow z) (hc : CleanBelow c) (hpad : CleanBelow pad) (hr : CleanBelow r)
    (hrX : CleanBelow rX) (hrF : CleanBelow rFull) (hbP : CleanBelow bPad) (hoP : CleanBelow oPad)
    (hTr : Prov Γ guardTrace)
    (hRX : Prov Γ (PushRun (.num dX) c (push7 dP r) rX))
    (hRP : Prov Γ (PushRun (.num dP) z (push7 dX rX) rFull))
    (hLB : Prov Γ (PushRun (.num dB) z (push7 dB pad) bPad))
    (hLO : Prov Γ (PushRun (.num dO) c (push7 dE bPad) oPad)) :
    Prov Γ (AtReach true false false (.num qFETCH) pad (push7 dG rFull) (.num qRESTORE) (push7 dP oPad) r) := by
  have h1 := atReach_stepR arm_0_G h850Γ hpad.1 hrF.1 hTr
  have h2 := rightRun_reach arm_1_P hz (cb_push7 dB hpad) (cb_push7 dX hrX) hbP hrF hTr hRP hLB
  have h3 := atReach_stepR arm_1_X h850Γ hbP.1 hrX.1 hTr
  have h4 := lender6_pa h850Γ h37Γ hc (cb_push7 dE hbP) hr hoP hrX hTr hRX hLO
  have h12 := atReach_trans h850Γ h37Γ (cb_num qFETCH) hpad (cb_push7 dG hrF)
    (termBelow_num 800 qSHELF) (termBelow_push7 dB hpad.2) hrF.2
    (termBelow_num 800 qSHELF) hbP.2 (termBelow_push7 dX hrX.2) h1 h2
  have h34 := atReach_trans h850Γ h37Γ (cb_num qSHELF) hbP (cb_push7 dX hrX)
    (termBelow_num 800 qSTRIP) (termBelow_push7 dE hbP.2) hrX.2
    (termBelow_num 800 qRESTORE) (termBelow_push7 dP hoP.2) hr.2 h3 h4
  exact atReach_trans h850Γ h37Γ (cb_num qFETCH) hpad (cb_push7 dG hrF)
    (termBelow_num 800 qSHELF) hbP.2 (termBelow_push7 dX hrX.2)
    (termBelow_num 800 qRESTORE) (termBelow_push7 dP hoP.2) hr.2 h12 h34

/-- Generic rightward repaint return (`paint_path` in `TwoProtectorFlights.lean`),
    parameterized by `qRet ∈ {qRESTORE, qSTRIP}` with arms `dO → dX` and `dE → dP`. -/
theorem paint_path_pa {Γ : List Form} {qRet : Nat}
    (hArmO : Derives (guardRightSpec qRet dO qRet dX))
    (hArmE : Derives (guardRightSpec qRet dE qRet dP))
    {D l r pr dl : Term}
    (hD : CleanBelow D) (hl : CleanBelow l) (hr : CleanBelow r) (hpr : CleanBelow pr) (hdl : CleanBelow dl)
    (hTr : Prov Γ guardTrace)
    (hData : Prov Γ (Data7 D)) (hPaint : Prov Γ (Paint7Rev D r pr)) (hPush : Prov Γ (Push7 D l dl)) :
    Prov Γ (AtReach false false false (.num qRet) l pr (.num qRet) dl r) := by
  let F (D' l' r' pr' dl' : Term) : Form :=
    .imp (Data7 D') (.imp (Paint7Rev D' r' pr') (.imp (Push7 D' l' dl')
      (AtReach false false false (.num qRet) l' pr' (.num qRet) dl' r')))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (paint7Rev_boundIn _ _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)))
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (data7_freeVars _ z h1)
    · rcases paint7Rev_freeVars _ _ _ z h2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases push7_freeVars _ _ _ z h3 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · rcases atReach_freeVars hz h4 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qRet h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact False.elim (not_mem_vars_num z qRet h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inl h'))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, data7_subst _ v (by omega), paint7Rev_subst _ _ _ v (by omega),
      push7_subst_form _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F D l r pr dl) := trace_strong_ind5 F hFS hFFV hFSub (by
    refine impI (impI (impI ?_))
    let IH := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
    let Δ0 := [Push7 (.var 700) (.var 701) (.var 704), Paint7Rev (.var 700) (.var 702) (.var 703), Data7 (.var 700), IH, guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 602) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                           rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                           · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
                           · rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))))
    have hGNF : ∀ u, 600 ≤ u → u ≤ 602 → u ∉ (AtReach false false false (.num qRet) (.var 701) (.var 703) (.num qRet) (.var 704) (.var 702)).freeVars :=
      fun u h1 h2 => atReach_not_free (by omega) (not_mem_vars_num u qRet) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qRet) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars])
      (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGNF 600 (by omega) (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hFrN : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δn := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFr0 u (by omega))
      have ePr : Prov Δn (.eq (.var 703) (.var 702)) :=
        paint7Rev_elim_nil (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 tb0) (to900v 702) (to900v 703) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have eDl : Prov Δn (.eq (.var 704) (.var 701)) :=
        push7_elim_nil (tbv 701) (tbv 704)
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 tb0) (to900v 701) (to900v 704) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact atReach_congr (hFrN 850 (Or.inr rfl)) (hFrN 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qRet) (cbv 701).1 (cbv 702).1 (clean_num qRet) (cbv 701).1 (cbv 702).1
        (clean_num qRet) (cbv 701).1 (cbv 703).1 (clean_num qRet) (cbv 704).1 (cbv 702).1
        (eqRefl _) (eqRefl _) (eqSymm ePr) (eqRefl _) (eqSymm eDl) (eqRefl _)
        (atReach_refl (hFrN 850 (Or.inr rfl)) (clean_num qRet) (cbv 701).1 (cbv 702).1)
    · -- `D = push7 dX 600`
      let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δx := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hEP : Prov Δx (.ex 601 (.and (.eq (.var 704) (push7 dX (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 dX) (tbv 600) (tbv 701) (tbv 704)
          ⟨not_mem_vars_num 601 dX, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 (termBelow_push7 dX (tbv 600))) (to900v 701) (to900v 704)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 601 (hFrX 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hEP ?_
      let Δx1 := Form.and (.eq (.var 704) (push7 dX (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)) :: Δx
      have hFrX1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δx1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrX u (by omega))
      have hlt : Prov Δx1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
      have hIH : Prov Δx1 (F (.var 600) (.var 701) (push7 dO (.var 702)) (.var 703) (.var 601)) :=
        inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 600) (cbv 701) (cb_push7 dO (cbv 702)) (cbv 703) (cbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
      have hP' : Prov Δx1 (Paint7Rev (.var 600) (push7 dO (.var 702)) (.var 703)) :=
        paint7Rev_elim_cons_X (tbv 600) (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 (termBelow_push7 dX (tbv 600))) (to900v 702) (to900v 703)
            (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub : Prov Δx1 (AtReach false false false (.num qRet) (.var 701) (.var 703) (.num qRet) (.var 601) (push7 dO (.var 702))) :=
        impE (impE (impE hIH (andER (weakHead assumeHead))) hP') (andER assumeHead)
      have hLast : Prov Δx1 (AtReach true false false (.num qRet) (.var 601) (push7 dO (.var 702)) (.num qRet) (push7 dX (.var 601)) (.var 702)) :=
        atReach_stepR hArmO (hFrX1 850 (Or.inr rfl)) (cbv 601).1 (cbv 702).1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hComb := atReach_trans (hFrX1 850 (Or.inr rfl)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qRet) (cbv 701) (cbv 703) (termBelow_num 800 qRet) (tbv 601) (termBelow_push7 dO (tbv 702))
        (termBelow_num 800 qRet) (termBelow_push7 dX (tbv 601)) (tbv 702) hSub hLast
      exact atReach_congr (hFrX1 850 (Or.inr rfl)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qRet) (cbv 701).1 (cbv 703).1 (clean_num qRet) (cb_push7 dX (cbv 601)).1 (cbv 702).1
        (clean_num qRet) (cbv 701).1 (cbv 703).1 (clean_num qRet) (cbv 704).1 (cbv 702).1
        (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _)
        (atReach_weaken_safe (hFrX1 850 (Or.inr rfl)) (clean_num qRet) (cbv 701).1 (cbv 703).1 (hFrX1 37 (Or.inl ⟨by omega, by omega⟩)) hComb)
    · -- `D = push7 dP 600`
      let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrP : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δp := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hEP : Prov Δp (.ex 601 (.and (.eq (.var 704) (push7 dP (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 dP) (tbv 600) (tbv 701) (tbv 704)
          ⟨not_mem_vars_num 601 dP, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 (termBelow_push7 dP (tbv 600))) (to900v 701) (to900v 704)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 601 (hFrP 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hEP ?_
      let Δp1 := Form.and (.eq (.var 704) (push7 dP (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)) :: Δp
      have hFrP1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δp1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrP u (by omega))
      have hlt : Prov Δp1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp1 (F (.var 600) (.var 701) (push7 dE (.var 702)) (.var 703) (.var 601)) :=
        inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 600) (cbv 701) (cb_push7 dE (cbv 702)) (cbv 703) (cbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
      have hP' : Prov Δp1 (Paint7Rev (.var 600) (push7 dE (.var 702)) (.var 703)) :=
        paint7Rev_elim_cons_P (tbv 600) (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 (termBelow_push7 dP (tbv 600))) (to900v 702) (to900v 703)
            (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub : Prov Δp1 (AtReach false false false (.num qRet) (.var 701) (.var 703) (.num qRet) (.var 601) (push7 dE (.var 702))) :=
        impE (impE (impE hIH (andER (weakHead assumeHead))) hP') (andER assumeHead)
      have hLast : Prov Δp1 (AtReach true false false (.num qRet) (.var 601) (push7 dE (.var 702)) (.num qRet) (push7 dP (.var 601)) (.var 702)) :=
        atReach_stepR hArmE (hFrP1 850 (Or.inr rfl)) (cbv 601).1 (cbv 702).1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hComb := atReach_trans (hFrP1 850 (Or.inr rfl)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qRet) (cbv 701) (cbv 703) (termBelow_num 800 qRet) (tbv 601) (termBelow_push7 dE (tbv 702))
        (termBelow_num 800 qRet) (termBelow_push7 dP (tbv 601)) (tbv 702) hSub hLast
      exact atReach_congr (hFrP1 850 (Or.inr rfl)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qRet) (cbv 701).1 (cbv 703).1 (clean_num qRet) (cb_push7 dP (cbv 601)).1 (cbv 702).1
        (clean_num qRet) (cbv 701).1 (cbv 703).1 (clean_num qRet) (cbv 704).1 (cbv 702).1
        (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _)
        (atReach_weaken_safe (hFrP1 850 (Or.inr rfl)) (clean_num qRet) (cbv 701).1 (cbv 703).1 (hFrP1 37 (Or.inl ⟨by omega, by omega⟩)) hComb)
  ) hD hl hr hpr hdl hTr
  exact impE (impE (impE hAll hData) hPaint) hPush

/-- Left scan across `Data7 D` in `qFX`, painting `dX ↦ dO`, `dP ↦ dE`. -/
theorem scanL_qFX_pa {Γ : List Form} {D l r pr dl : Term}
    (hD : CleanBelow D) (hl : CleanBelow l) (hr : CleanBelow r) (hpr : CleanBelow pr) (hdl : CleanBelow dl)
    (hTr : Prov Γ guardTrace)
    (hData : Prov Γ (Data7 D)) (hPaint : Prov Γ (Paint7Rev D r pr)) (hPush : Prov Γ (Push7 D l dl)) :
    Prov Γ (AtReach false true true (.num qFX) dl r (.num qFX) l pr) := by
  let F (D' l' r' pr' dl' : Term) : Form :=
    .imp (Data7 D') (.imp (Paint7Rev D' r' pr') (.imp (Push7 D' l' dl')
      (AtReach false true true (.num qFX) dl' r' (.num qFX) l' pr')))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (paint7Rev_boundIn _ _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)))
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (data7_freeVars _ z h1)
    · rcases paint7Rev_freeVars _ _ _ z h2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases push7_freeVars _ _ _ z h3 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · rcases atReach_freeVars hz h4 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFX h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFX h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, data7_subst _ v (by omega), paint7Rev_subst _ _ _ v (by omega),
      push7_subst_form _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F D l r pr dl) := trace_strong_ind5 F hFS hFFV hFSub (by
    refine impI (impI (impI ?_))
    let IH := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
    let Δ0 := [Push7 (.var 700) (.var 701) (.var 704), Paint7Rev (.var 700) (.var 702) (.var 703), Data7 (.var 700), IH, guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 602) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                           rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                           · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
                           · rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))))
    have hGNF : ∀ u, 600 ≤ u → u ≤ 602 → u ∉ (AtReach false true true (.num qFX) (.var 704) (.var 702) (.num qFX) (.var 701) (.var 703)).freeVars :=
      fun u h1 h2 => atReach_not_free (by omega) (not_mem_vars_num u qFX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine data7_cases 600 (by decide) (tbv 700) (by simp [Term.vars])
      (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGNF 600 (by omega) (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hFrN : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δn := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFr0 u (by omega))
      have ePr : Prov Δn (.eq (.var 703) (.var 702)) :=
        paint7Rev_elim_nil (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 tb0) (to900v 702) (to900v 703) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have eDl : Prov Δn (.eq (.var 704) (.var 701)) :=
        push7_elim_nil (tbv 701) (tbv 704)
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 tb0) (to900v 701) (to900v 704) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact atReach_congr (hFrN 850 (Or.inr rfl)) (hFrN 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFX) (cbv 701).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 702).1
        (clean_num qFX) (cbv 704).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 703).1
        (eqRefl _) (eqSymm eDl) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm ePr)
        (atReach_refl (hFrN 850 (Or.inr rfl)) (clean_num qFX) (cbv 701).1 (cbv 702).1)
    · -- `D = push7 dX 600`
      let Δx := Form.and (.eq (.var 700) (push7 dX (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrX : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δx := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hEP : Prov Δx (.ex 601 (.and (.eq (.var 704) (push7 dX (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 dX) (tbv 600) (tbv 701) (tbv 704)
          ⟨not_mem_vars_num 601 dX, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 (termBelow_push7 dX (tbv 600))) (to900v 701) (to900v 704)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 601 (hFrX 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hEP ?_
      let Δx1 := Form.and (.eq (.var 704) (push7 dX (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)) :: Δx
      have hFrX1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δx1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrX u (by omega))
      have hL2R := atReach_L_to_R_push7 (d := dX) (by decide) (hFrX1 850 (Or.inr rfl)) (hFrX1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrX1 36 (Or.inl ⟨by omega, by omega⟩)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFX) (cbv 601).1 (cbv 702).1
      have hSt := atReach_stepL arm_3_X (hFrX1 850 (Or.inr rfl)) (hFrX1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrX1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 601).1 (cbv 702).1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hlt : Prov Δx1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dX) (by decide) (.var 600))
      have hIH : Prov Δx1 (F (.var 600) (.var 701) (push7 dO (.var 702)) (.var 703) (.var 601)) :=
        inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 600) (cbv 701) (cb_push7 dO (cbv 702)) (cbv 703) (cbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
      have hP' : Prov Δx1 (Paint7Rev (.var 600) (push7 dO (.var 702)) (.var 703)) :=
        paint7Rev_elim_cons_X (tbv 600) (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 (termBelow_push7 dX (tbv 600))) (to900v 702) (to900v 703)
            (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub := impE (impE (impE hIH (andER (weakHead assumeHead))) hP') (andER assumeHead)
      have h12 := atReach_trans (hFrX1 850 (Or.inr rfl)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFX) (cb_push7 dX (cbv 601)) (cbv 702) (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dX (tbv 702))
        (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dO (tbv 702)) hL2R hSt
      have h123 := atReach_trans (hFrX1 850 (Or.inr rfl)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFX) (cb_push7 dX (cbv 601)) (cbv 702) (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dO (tbv 702))
        (termBelow_num 800 qFX) (tbv 701) (tbv 703) h12 hSub
      exact atReach_congr (hFrX1 850 (Or.inr rfl)) (hFrX1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFX) (cb_push7 dX (cbv 601)).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 703).1
        (clean_num qFX) (cbv 704).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 703).1
        (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_weaken_safe (hFrX1 850 (Or.inr rfl)) (clean_num qFX) (cb_push7 dX (cbv 601)).1 (cbv 702).1 (hFrX1 37 (Or.inl ⟨by omega, by omega⟩)) h123)
    · -- `D = push7 dP 600`
      let Δp := Form.and (.eq (.var 700) (push7 dP (.var 600))) (Data7 (.var 600)) :: Δ0
      have hFrP : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δp := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hEP : Prov Δp (.ex 601 (.and (.eq (.var 704) (push7 dP (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 dP) (tbv 600) (tbv 701) (tbv 704)
          ⟨not_mem_vars_num 601 dP, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 (termBelow_push7 dP (tbv 600))) (to900v 701) (to900v 704)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 601 (hFrP 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hEP ?_
      let Δp1 := Form.and (.eq (.var 704) (push7 dP (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)) :: Δp
      have hFrP1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δp1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrP u (by omega))
      have hL2R := atReach_L_to_R_push7 (d := dP) (by decide) (hFrP1 850 (Or.inr rfl)) (hFrP1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrP1 36 (Or.inl ⟨by omega, by omega⟩)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFX) (cbv 601).1 (cbv 702).1
      have hSt := atReach_stepL arm_3_P (hFrP1 850 (Or.inr rfl)) (hFrP1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrP1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 601).1 (cbv 702).1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hlt : Prov Δp1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dP) (by decide) (.var 600))
      have hIH : Prov Δp1 (F (.var 600) (.var 701) (push7 dE (.var 702)) (.var 703) (.var 601)) :=
        inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 600) (cbv 701) (cb_push7 dE (cbv 702)) (cbv 703) (cbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
      have hP' : Prov Δp1 (Paint7Rev (.var 600) (push7 dE (.var 702)) (.var 703)) :=
        paint7Rev_elim_cons_P (tbv 600) (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 (termBelow_push7 dP (tbv 600))) (to900v 702) (to900v 703)
            (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub := impE (impE (impE hIH (andER (weakHead assumeHead))) hP') (andER assumeHead)
      have h12 := atReach_trans (hFrP1 850 (Or.inr rfl)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFX) (cb_push7 dP (cbv 601)) (cbv 702) (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dP (tbv 702))
        (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dE (tbv 702)) hL2R hSt
      have h123 := atReach_trans (hFrP1 850 (Or.inr rfl)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFX) (cb_push7 dP (cbv 601)) (cbv 702) (termBelow_num 800 qFX) (tbv 601) (termBelow_push7 dE (tbv 702))
        (termBelow_num 800 qFX) (tbv 701) (tbv 703) h12 hSub
      exact atReach_congr (hFrP1 850 (Or.inr rfl)) (hFrP1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFX) (cb_push7 dP (cbv 601)).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 703).1
        (clean_num qFX) (cbv 704).1 (cbv 702).1 (clean_num qFX) (cbv 701).1 (cbv 703).1
        (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_weaken_safe (hFrP1 850 (Or.inr rfl)) (clean_num qFX) (cb_push7 dP (cbv 601)).1 (cbv 702).1 (hFrP1 37 (Or.inl ⟨by omega, by omega⟩)) h123)
  ) hD hl hr hpr hdl hTr
  exact impE (impE (impE hAll hData) hPaint) hPush

/-- Left scan across `PreData7 D` in `qFU`, painting `dX ↦ dO`, `dP ↦ dE`, `dO ↦ dO`. -/
theorem scanL_qFU_pa {Γ : List Form} {D l r pr dl : Term}
    (hD : CleanBelow D) (hl : CleanBelow l) (hr : CleanBelow r) (hpr : CleanBelow pr) (hdl : CleanBelow dl)
    (hTr : Prov Γ guardTrace)
    (hPre : Prov Γ (PreData7 D)) (hPaint : Prov Γ (Paint7Rev D r pr)) (hPush : Prov Γ (Push7 D l dl)) :
    Prov Γ (AtReach false true true (.num qFU) dl r (.num qFU) l pr) := by
  let F (D' l' r' pr' dl' : Term) : Form :=
    .imp (PreData7 D') (.imp (Paint7Rev D' r' pr') (.imp (Push7 D' l' dl')
      (AtReach false true true (.num qFU) dl' r' (.num qFU) l' pr')))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (preData7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (paint7Rev_boundIn _ _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)))
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (preData7_freeVars _ z h1)
    · rcases paint7Rev_freeVars _ _ _ z h2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases push7_freeVars _ _ _ z h3 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    · rcases atReach_freeVars hz h4 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFU h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFU h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, preData7_subst _ v (by omega), paint7Rev_subst _ _ _ v (by omega),
      push7_subst_form _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F D l r pr dl) := trace_strong_ind5 F hFS hFFV hFSub (by
    refine impI (impI (impI ?_))
    let IH := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
    let Δ0 := [Push7 (.var 700) (.var 701) (.var 704), Paint7Rev (.var 700) (.var 702) (.var 703), PreData7 (.var 700), IH, guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 602) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                           rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                           · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
                           · rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))))
    have hGNF : ∀ u, 600 ≤ u → u ≤ 602 → u ∉ (AtReach false true true (.num qFU) (.var 704) (.var 702) (.num qFU) (.var 701) (.var 703)).freeVars :=
      fun u h1 h2 => atReach_not_free (by omega) (not_mem_vars_num u qFU) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFU) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hStepDig : ∀ (d w : Nat) (h1 : 0 < d) (h2 : d < 7) (hArm : Derives (guardLeftSpec qFU d qFU w))
        (hElim : ∀ {Δ : List Form}, Prov Δ (Paint7Rev (push7 d (.var 600)) (.var 702) (.var 703)) → Prov Δ (Paint7Rev (.var 600) (push7 w (.var 702)) (.var 703))),
        Prov (.and (.eq (.var 700) (push7 d (.var 600))) (PreData7 (.var 600)) :: Δ0)
          (AtReach false true true (.num qFU) (.var 704) (.var 702) (.num qFU) (.var 701) (.var 703)) := fun d w h1 h2 hArm hElim => by
      let Δd := Form.and (.eq (.var 700) (push7 d (.var 600))) (PreData7 (.var 600)) :: Δ0
      have hFrD : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δd := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (preData7_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hEP : Prov Δd (.ex 601 (.and (.eq (.var 704) (push7 d (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)))) :=
        push7_elim_cons 601 (by decide) (termBelow_num 800 d) (tbv 600) (tbv 701) (tbv 704)
          ⟨not_mem_vars_num 601 d, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num h1) (num_lt_radix h2)
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 (termBelow_push7 d (tbv 600))) (to900v 701) (to900v 704)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 601 (hFrD 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hEP ?_
      let Δd1 := Form.and (.eq (.var 704) (push7 d (.var 601))) (Push7 (.var 600) (.var 701) (.var 601)) :: Δd
      have hFrD1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δd1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrD u (by omega))
      have hL2R := atReach_L_to_R_push7 (d := d) h2 (hFrD1 850 (Or.inr rfl)) (hFrD1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrD1 36 (Or.inl ⟨by omega, by omega⟩)) (hFrD1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFU) (cbv 601).1 (cbv 702).1
      have hSt := atReach_stepL hArm (hFrD1 850 (Or.inr rfl)) (hFrD1 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrD1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 601).1 (cbv 702).1 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hlt : Prov Δd1 (.lt (.var 600) (.var 700)) :=
        ltRwR (.var 600) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := d) h1 (.var 600))
      have hIH : Prov Δd1 (F (.var 600) (.var 701) (push7 w (.var 702)) (.var 703) (.var 601)) :=
        inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 600) (cbv 701) (cb_push7 w (cbv 702)) (cbv 703) (cbv 601)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt
      have hP' : Prov Δd1 (Paint7Rev (.var 600) (push7 w (.var 702)) (.var 703)) :=
        hElim (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 (termBelow_push7 d (tbv 600))) (to900v 702) (to900v 703)
          (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hSub := impE (impE (impE hIH (andER (weakHead assumeHead))) hP') (andER assumeHead)
      have h12 := atReach_trans (hFrD1 850 (Or.inr rfl)) (hFrD1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFU) (cb_push7 d (cbv 601)) (cbv 702) (termBelow_num 800 qFU) (tbv 601) (termBelow_push7 d (tbv 702))
        (termBelow_num 800 qFU) (tbv 601) (termBelow_push7 w (tbv 702)) hL2R hSt
      have h123 := atReach_trans (hFrD1 850 (Or.inr rfl)) (hFrD1 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFU) (cb_push7 d (cbv 601)) (cbv 702) (termBelow_num 800 qFU) (tbv 601) (termBelow_push7 w (tbv 702))
        (termBelow_num 800 qFU) (tbv 701) (tbv 703) h12 hSub
      exact atReach_congr (hFrD1 850 (Or.inr rfl)) (hFrD1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFU) (cb_push7 d (cbv 601)).1 (cbv 702).1 (clean_num qFU) (cbv 701).1 (cbv 703).1
        (clean_num qFU) (cbv 704).1 (cbv 702).1 (clean_num qFU) (cbv 701).1 (cbv 703).1
        (eqRefl _) (eqSymm (andEL assumeHead)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_weaken_safe (hFrD1 850 (Or.inr rfl)) (clean_num qFU) (cb_push7 d (cbv 601)).1 (cbv 702).1 (hFrD1 37 (Or.inl ⟨by omega, by omega⟩)) h123)
    refine preData7_cases 600 (by decide) (tbv 700) (by simp [Term.vars])
      (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGNF 600 (by omega) (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_ ?_ ?_
    · let Δn := Form.eq (.var 700) .zero :: Δ0
      have hFrN : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δn := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFr0 u (by omega))
      have ePr : Prov Δn (.eq (.var 703) (.var 702)) :=
        paint7Rev_elim_nil (tbv 702) (tbv 703)
          (paint7Rev_congr (to900v 700) (to900v 702) (to900v 703) (to900 tb0) (to900v 702) (to900v 703) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      have eDl : Prov Δn (.eq (.var 704) (.var 701)) :=
        push7_elim_nil (tbv 701) (tbv 704)
          (push7_form_congr (to900v 700) (to900v 701) (to900v 704) (to900 tb0) (to900v 701) (to900v 704) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact atReach_congr (hFrN 850 (Or.inr rfl)) (hFrN 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFU) (cbv 701).1 (cbv 702).1 (clean_num qFU) (cbv 701).1 (cbv 702).1
        (clean_num qFU) (cbv 704).1 (cbv 702).1 (clean_num qFU) (cbv 701).1 (cbv 703).1
        (eqRefl _) (eqSymm eDl) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm ePr)
        (atReach_refl (hFrN 850 (Or.inr rfl)) (clean_num qFU) (cbv 701).1 (cbv 702).1)
    · exact hStepDig dX dO (by decide) (by decide) arm_4_X (paint7Rev_elim_cons_X (tbv 600) (tbv 702) (tbv 703))
    · exact hStepDig dP dE (by decide) (by decide) arm_4_P (paint7Rev_elim_cons_P (tbv 600) (tbv 702) (tbv 703))
    · exact hStepDig dO dO (by decide) (by decide) arm_4_O (paint7Rev_elim_cons_O (tbv 600) (tbv 702) (tbv 703))
  ) hD hl hr hpr hdl hTr
  exact impE (impE (impE hAll hPre) hPaint) hPush

/-- Ordinary `dX`-triggered low return with a non-blank left stop (`stop ∈ {dB, dO}`, `emitted = dX`):
    covers both `funded6` for `dX` (`arm_3_B`) and `compare_pay6` (`arm_3_O`). -/
theorem low6_qFX_stop_pa {Γ : List Form} {stop emitted : Nat}
    (hStop : stop < 7) (hArmStop : Derives (guardRightSpec qFX stop qRESTORE emitted))
    {D bank r lStart lEnd : Term}
    (hD : CleanBelow D) (hbank : CleanBelow bank) (hr : CleanBelow r) (hlS : CleanBelow lStart) (hlE : CleanBelow lEnd)
    (hTr : Prov Γ guardTrace)
    (hData : Prov Γ (Data7 D)) (hPushS : Prov Γ (Push7 D (push7 stop bank) lStart))
    (hPushE : Prov Γ (Push7 D (push7 emitted bank) lEnd)) :
    Prov Γ (AtReach true false true (.num qFETCH) lStart (push7 dX r) (.num qFETCH) lEnd (push7 dX r)) := by
  let F (D' b' r' lS' lE' : Term) : Form :=
    .imp (Data7 D') (.imp (Push7 D' (push7 stop b') lS') (.imp (Push7 D' (push7 emitted b') lE')
      (AtReach true false true (.num qFETCH) lS' (push7 dX r') (.num qFETCH) lE' (push7 dX r'))))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, data7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega),
      push7_subst, atReach_subst _ _ _ v hv, term_subst_num]
  have hCore : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Push7 (.var 700) (push7 emitted (.var 701)) (.var 704),
      Push7 (.var 700) (push7 stop (.var 701)) (.var 703), Data7 (.var 700), guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 600 ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (frTrace (by omega))))
    have hExPr : Prov Δ0 (.ex 600 (Paint7Rev (.var 700) (push7 dB (.var 702)) (.var 600))) :=
      paint7Rev_total 600 (by decide) (tbv 700) (termBelow_push7 dB (tbv 702)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
        (data7_to_preData7 (tbv 700) (weakHead (weakHead assumeHead)))
    refine exE 600 (hFr0 600 (Or.inr (Or.inl rfl)))
      (atReach_not_free (by decide) (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))
        (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) hExPr ?_
    let Δ1 := Paint7Rev (.var 700) (push7 dB (.var 702)) (.var 600) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hTr1 : Prov Δ1 guardTrace := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have s1 := atReach_stepL arm_0_X (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 703).1 (cbv 702).1 hTr1
    have s2 := scanL_qFX_pa (cbv 700) (cb_push7 stop (cbv 701)) (cb_push7 dB (cbv 702)) (cbv 600) (cbv 703) hTr1 (weakHead (weakHead (weakHead assumeHead))) assumeHead (weakHead (weakHead assumeHead))
    have s3 := atReach_L_to_R_push7 hStop (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFX) (cbv 701).1 (cbv 600).1
    have s4 := atReach_stepR hArmStop (hFr1 850 (Or.inr rfl)) (cbv 701).1 (cbv 600).1 hTr1
    have s5 := paint_path_pa arm_5_O arm_5_E (cbv 700) (cb_push7 emitted (cbv 701)) (cb_push7 dB (cbv 702)) (cbv 600) (cbv 704) hTr1 (weakHead (weakHead (weakHead assumeHead))) assumeHead (weakHead assumeHead)
    have s6 := atReach_stepL arm_5_B (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 704).1 (cbv 702).1 hTr1
    have c12 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 703) (cb_push7 dX (cbv 702))
      (termBelow_num 800 qFX) (tbv 703) (termBelow_push7 dB (tbv 702)) (termBelow_num 800 qFX) (termBelow_push7 stop (tbv 701)) (tbv 600) s1 s2
    have c13 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 703) (cb_push7 dX (cbv 702))
      (termBelow_num 800 qFX) (termBelow_push7 stop (tbv 701)) (tbv 600) (termBelow_num 800 qFX) (tbv 701) (termBelow_push7 stop (tbv 600)) c12 s3
    have c14 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 703) (cb_push7 dX (cbv 702))
      (termBelow_num 800 qFX) (tbv 701) (termBelow_push7 stop (tbv 600)) (termBelow_num 800 qRESTORE) (termBelow_push7 emitted (tbv 701)) (tbv 600) c13 s4
    have c15 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 703) (cb_push7 dX (cbv 702))
      (termBelow_num 800 qRESTORE) (termBelow_push7 emitted (tbv 701)) (tbv 600) (termBelow_num 800 qRESTORE) (tbv 704) (termBelow_push7 dB (tbv 702)) c14 s5
    exact atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 703) (cb_push7 dX (cbv 702))
      (termBelow_num 800 qRESTORE) (tbv 704) (termBelow_push7 dB (tbv 702)) (termBelow_num 800 qFETCH) (tbv 704) (termBelow_push7 dX (tbv 702)) c15 s6
  -- Instantiate `700..704 ↦ 940..944 ↦ D, bank, r, lStart, lEnd`!
  have bStep : ∀ {v y : Nat} {a b c d e : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y)) (d.subst v (.var y)) (e.subst v (.var y))) := by
    intro v y a b c d e hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c d e v (.var y) hv (cleanOutside_var_ge hy)) h
    rwa [hFSub a b c d e v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c d e : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c d e) →
      Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s)) := by
    intro v s a b c d e hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c d e v s (Or.inr hv) (cleanOutside_of_cb hs)) h
    rwa [hFSub a b c d e v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hCore; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 943) (Or.inl ⟨by decide, by decide⟩) (by decide) b3; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide] at b4
  have b5 := bStep (v := 704) (y := 944) (Or.inl ⟨by decide, by decide⟩) (by decide) b4; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide] at b5
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := D) (by decide) hD b5; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := bank) (by decide) hbank i1; simp only [Term.subst, ↓reduceIte, nf 941 bank hD (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := r) (by decide) hr i2; simp only [Term.subst, ↓reduceIte, nf 942 r hD (by omega), nf 942 r hbank (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide] at i3
  have i4 := iStep (v := 943) (s := lStart) (by decide) hlS i3; simp only [Term.subst, ↓reduceIte, nf 943 lStart hD (by omega), nf 943 lStart hbank (by omega), nf 943 lStart hr (by omega), show (944:Nat)≠943 by decide] at i4
  have i5 := iStep (v := 944) (s := lEnd) (by decide) hlE i4; simp only [Term.subst, ↓reduceIte, nf 944 lEnd hD (by omega), nf 944 lEnd hbank (by omega), nf 944 lEnd hr (by omega), nf 944 lEnd hlS (by omega)] at i5
  exact impE (impE (impE (lift_from_trace hTr i5) hData) hPushS) hPushE

/-- Unfunded `dX`-triggered return against blank left bank (`stop = dG, bank = 0, emitted = dP`). -/
theorem low6_qFX_blank_pa {Γ : List Form} {D r lEnd : Term}
    (hD : CleanBelow D) (hr : CleanBelow r) (hlE : CleanBelow lEnd)
    (hTr : Prov Γ guardTrace)
    (hData : Prov Γ (Data7 D)) (hPushE : Prov Γ (Push7 D (push7 dP .zero) lEnd)) :
    Prov Γ (AtReach true false true (.num qFETCH) D (push7 dX r) (.num qFETCH) lEnd (push7 dX r)) := by
  let F (D' r' lE' : Term) : Form :=
    .imp (Data7 D') (.imp (Push7 D' (push7 dP .zero) lE')
      (AtReach true false true (.num qFETCH) D' (push7 dX r') (.num qFETCH) lE' (push7 dX r')))
  have hFS : ∀ a b c, SafeClean (F a b c) := fun _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _))
  have hFSub : ∀ a b c v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) := fun _ _ _ v hv s => by
    simp only [F, Form.subst, data7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega),
      push7_subst, atReach_subst _ _ _ v hv, term_subst_num, Term.subst]
  have hCore : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702)) := by
    refine impI (impI ?_)
    let Δ0 := [Push7 (.var 700) (push7 dP .zero) (.var 702), Data7 (.var 700), guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 600 ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (frTrace (by omega)))
    have hExPr : Prov Δ0 (.ex 600 (Paint7Rev (.var 700) (push7 dB (.var 701)) (.var 600))) :=
      paint7Rev_total 600 (by decide) (tbv 700) (termBelow_push7 dB (tbv 701)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
        (data7_to_preData7 (tbv 700) (weakHead assumeHead))
    refine exE 600 (hFr0 600 (Or.inr (Or.inl rfl)))
      (atReach_not_free (by decide) (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))
        (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) hExPr ?_
    let Δ1 := Paint7Rev (.var 700) (push7 dB (.var 701)) (.var 600) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hTr1 : Prov Δ1 guardTrace := weakHead (weakHead (weakHead assumeHead))
    have hD1 : Prov Δ1 (Data7 (.var 700)) := weakHead (weakHead assumeHead)
    have s1 := atReach_stepL arm_0_X (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 700).1 (cbv 701).1 hTr1
    have s2 := scanL_qFX_pa (cbv 700) cb_zero (cb_push7 dB (cbv 701)) (cbv 600) (cbv 700) hTr1 hD1 assumeHead (push7_zero_right (tbv 700) (data7_to_nz7 (tbv 700) hD1))
    have s3 := atReach_L_to_R_zero (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFX) (cbv 600).1
    have s4 := atReach_stepR arm_3_G (hFr1 850 (Or.inr rfl)) clean_zero (cbv 600).1 hTr1
    have s5 := paint_path_pa arm_5_O arm_5_E (cbv 700) (cb_push7 dP cb_zero) (cb_push7 dB (cbv 701)) (cbv 600) (cbv 702) hTr1 hD1 assumeHead (weakHead assumeHead)
    have s6 := atReach_stepL arm_5_B (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 702).1 (cbv 701).1 hTr1
    have c12 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dX (cbv 701))
      (termBelow_num 800 qFX) (tbv 700) (termBelow_push7 dB (tbv 701)) (termBelow_num 800 qFX) tb0 (tbv 600) s1 s2
    have c13 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dX (cbv 701))
      (termBelow_num 800 qFX) tb0 (tbv 600) (termBelow_num 800 qFX) tb0 (termBelow_push7 dG (tbv 600)) c12 s3
    have c14 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dX (cbv 701))
      (termBelow_num 800 qFX) tb0 (termBelow_push7 dG (tbv 600)) (termBelow_num 800 qRESTORE) (termBelow_push7 dP tb0) (tbv 600) c13 s4
    have c15 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dX (cbv 701))
      (termBelow_num 800 qRESTORE) (termBelow_push7 dP tb0) (tbv 600) (termBelow_num 800 qRESTORE) (tbv 702) (termBelow_push7 dB (tbv 701)) c14 s5
    exact atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dX (cbv 701))
      (termBelow_num 800 qRESTORE) (tbv 702) (termBelow_push7 dB (tbv 701)) (termBelow_num 800 qFETCH) (tbv 702) (termBelow_push7 dX (tbv 701)) c15 s6
  have bStep : ∀ {v y : Nat} {a b c : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c) → Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y))) := by
    intro v y a b c hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c v (.var y) hv (cleanOutside_var_ge hy)) h
    rwa [hFSub a b c v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c) → Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c.subst v s)) := by
    intro v s a b c hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c v s (Or.inr hv) (cleanOutside_of_cb hs)) h
    rwa [hFSub a b c v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hCore; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide] at b3
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := D) (by decide) hD b3; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := r) (by decide) hr i1; simp only [Term.subst, ↓reduceIte, nf 941 r hD (by omega), show (942:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := lEnd) (by decide) hlE i2; simp only [Term.subst, ↓reduceIte, nf 942 lEnd hD (by omega), nf 942 lEnd hr (by omega)] at i3
  exact impE (impE (lift_from_trace hTr i3) hData) hPushE

/-- Ordinary `dP`-triggered low return with a non-blank left stop (`stop ∈ {dB, dE}`, `emitted = dP`):
    covers both `funded6` for `dP` (`arm_4_B`, `S = D`) and `low_turn6` (`arm_4_E`, `S = Salvage7 D`). -/
theorem low6_qFU_stop_pa {Γ : List Form} {stop : Nat}
    (hStop : stop < 7) (hArmStop : Derives (guardRightSpec qFU stop qRESTORE dP))
    {D S bank r lStart lEnd : Term}
    (hD : CleanBelow D) (hS : CleanBelow S) (hbank : CleanBelow bank) (hr : CleanBelow r)
    (hlS : CleanBelow lStart) (hlE : CleanBelow lEnd)
    (hTr : Prov Γ guardTrace)
    (hPre : Prov Γ (PreData7 D)) (hSalv : Prov Γ (Salvage7 D S))
    (hPushS : Prov Γ (Push7 D (push7 stop bank) lStart))
    (hPushE : Prov Γ (Push7 S (push7 dP bank) lEnd)) :
    Prov Γ (AtReach true false true (.num qFETCH) lStart (push7 dP r) (.num qFETCH) lEnd (push7 dP r)) := by
  let F (D' S' b' r' lS' lE' : Term) : Form :=
    .imp (PreData7 D') (.imp (Salvage7 D' S') (.imp (Push7 D' (push7 stop b') lS') (.imp (Push7 S' (push7 dP b') lE')
      (AtReach true false true (.num qFETCH) lS' (push7 dP r') (.num qFETCH) lE' (push7 dP r')))))
  have hFS : ∀ a b c d e g, SafeClean (F a b c d e g) := fun _ _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (preData7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (salvage7_boundIn _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _))
          (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _))))
  have hFSub : ∀ a b c d e g v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e g).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (g.subst v s) :=
    fun _ _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega),
        push7_subst_form _ _ _ v (by omega), push7_subst, atReach_subst _ _ _ v hv, term_subst_num]
  have hCore : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705)) := by
    refine impI (impI (impI (impI ?_)))
    let Δ0 := [Push7 (.var 701) (push7 dP (.var 702)) (.var 705),
      Push7 (.var 700) (push7 stop (.var 702)) (.var 704),
      Salvage7 (.var 700) (.var 701), PreData7 (.var 700), guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 600 ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (frTrace (by omega)))))
    have hExPr : Prov Δ0 (.ex 600 (Paint7Rev (.var 700) (push7 dP (.var 703)) (.var 600))) :=
      paint7Rev_total 600 (by decide) (tbv 700) (termBelow_push7 dP (tbv 703)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
        (weakHead (weakHead (weakHead assumeHead)))
    refine exE 600 (hFr0 600 (Or.inr (Or.inl rfl)))
      (atReach_not_free (by decide) (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))
        (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) hExPr ?_
    let Δ1 := Paint7Rev (.var 700) (push7 dP (.var 703)) (.var 600) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hTr1 : Prov Δ1 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hPre1 : Prov Δ1 (PreData7 (.var 700)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hSal1 : Prov Δ1 (Salvage7 (.var 700) (.var 701)) := weakHead (weakHead (weakHead assumeHead))
    have hDataS : Prov Δ1 (Data7 (.var 701)) := salvage7_data7 (tbv 700) (tbv 701) hPre1 hSal1
    have hPaintS : Prov Δ1 (Paint7Rev (.var 701) (push7 dP (.var 703)) (.var 600)) :=
      paint7Rev_salvage (tbv 700) (tbv 701) (termBelow_push7 dP (tbv 703)) (tbv 600) hPre1 hSal1 assumeHead
    have s1 := atReach_stepL arm_0_P (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 704).1 (cbv 703).1 hTr1
    have s2 := scanL_qFU_pa (cbv 700) (cb_push7 stop (cbv 702)) (cb_push7 dP (cbv 703)) (cbv 600) (cbv 704) hTr1 hPre1 assumeHead (weakHead (weakHead assumeHead))
    have s3 := atReach_L_to_R_push7 hStop (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFU) (cbv 702).1 (cbv 600).1
    have s4 := atReach_stepR hArmStop (hFr1 850 (Or.inr rfl)) (cbv 702).1 (cbv 600).1 hTr1
    have s5 := paint_path_pa arm_5_O arm_5_E (cbv 701) (cb_push7 dP (cbv 702)) (cb_push7 dP (cbv 703)) (cbv 600) (cbv 705) hTr1 hDataS hPaintS (weakHead assumeHead)
    have s6 := atReach_stepL arm_5_P (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 705).1 (cbv 703).1 hTr1
    have c12 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 704) (cb_push7 dP (cbv 703))
      (termBelow_num 800 qFU) (tbv 704) (termBelow_push7 dP (tbv 703)) (termBelow_num 800 qFU) (termBelow_push7 stop (tbv 702)) (tbv 600) s1 s2
    have c13 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 704) (cb_push7 dP (cbv 703))
      (termBelow_num 800 qFU) (termBelow_push7 stop (tbv 702)) (tbv 600) (termBelow_num 800 qFU) (tbv 702) (termBelow_push7 stop (tbv 600)) c12 s3
    have c14 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 704) (cb_push7 dP (cbv 703))
      (termBelow_num 800 qFU) (tbv 702) (termBelow_push7 stop (tbv 600)) (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 702)) (tbv 600) c13 s4
    have c15 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 704) (cb_push7 dP (cbv 703))
      (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 702)) (tbv 600) (termBelow_num 800 qRESTORE) (tbv 705) (termBelow_push7 dP (tbv 703)) c14 s5
    exact atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 704) (cb_push7 dP (cbv 703))
      (termBelow_num 800 qRESTORE) (tbv 705) (termBelow_push7 dP (tbv 703)) (termBelow_num 800 qFETCH) (tbv 705) (termBelow_push7 dP (tbv 703)) c15 s6
  have bStep : ∀ {v y : Nat} {a b c d e g : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c d e g) →
      Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y)) (d.subst v (.var y)) (e.subst v (.var y)) (g.subst v (.var y))) := by
    intro v y a b c d e g hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c d e g v (.var y) hv (cleanOutside_var_ge hy)) h
    rwa [hFSub a b c d e g v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c d e g : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c d e g) →
      Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) (g.subst v s)) := by
    intro v s a b c d e g hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c d e g v s (Or.inr hv) (cleanOutside_of_cb hs)) h
    rwa [hFSub a b c d e g v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hCore; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide, show (705:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide, show (705:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide, show (705:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 943) (Or.inl ⟨by decide, by decide⟩) (by decide) b3; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide, show (705:Nat)≠703 by decide] at b4
  have b5 := bStep (v := 704) (y := 944) (Or.inl ⟨by decide, by decide⟩) (by decide) b4; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide, show (705:Nat)≠704 by decide] at b5
  have b6 := bStep (v := 705) (y := 945) (Or.inl ⟨by decide, by decide⟩) (by decide) b5; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠705 by decide, show (941:Nat)≠705 by decide, show (942:Nat)≠705 by decide, show (943:Nat)≠705 by decide, show (944:Nat)≠705 by decide] at b6
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := D) (by decide) hD b6; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide, show (945:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := S) (by decide) hS i1; simp only [Term.subst, ↓reduceIte, nf 941 S hD (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide, show (945:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := bank) (by decide) hbank i2; simp only [Term.subst, ↓reduceIte, nf 942 bank hD (by omega), nf 942 bank hS (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide, show (945:Nat)≠942 by decide] at i3
  have i4 := iStep (v := 943) (s := r) (by decide) hr i3; simp only [Term.subst, ↓reduceIte, nf 943 r hD (by omega), nf 943 r hS (by omega), nf 943 r hbank (by omega), show (944:Nat)≠943 by decide, show (945:Nat)≠943 by decide] at i4
  have i5 := iStep (v := 944) (s := lStart) (by decide) hlS i4; simp only [Term.subst, ↓reduceIte, nf 944 lStart hD (by omega), nf 944 lStart hS (by omega), nf 944 lStart hbank (by omega), nf 944 lStart hr (by omega), show (945:Nat)≠944 by decide] at i5
  have i6 := iStep (v := 945) (s := lEnd) (by decide) hlE i5; simp only [Term.subst, ↓reduceIte, nf 945 lEnd hD (by omega), nf 945 lEnd hS (by omega), nf 945 lEnd hbank (by omega), nf 945 lEnd hr (by omega), nf 945 lEnd hlS (by omega)] at i6
  exact impE (impE (impE (impE (lift_from_trace hTr i6) hPre) hSalv) hPushS) hPushE

/-- Unfunded `dP`-triggered return against blank left bank (`stop = dG, bank = 0, emitted = dG`):
    since `push7 dG 0 = 0`, the left tape returns cleanly to `D`. -/
theorem low6_qFU_blank_pa {Γ : List Form} {D r : Term}
    (hD : CleanBelow D) (hr : CleanBelow r) (hTr : Prov Γ guardTrace) (hData : Prov Γ (Data7 D)) :
    Prov Γ (AtReach true false true (.num qFETCH) D (push7 dP r) (.num qFETCH) D (push7 dP r)) := by
  let F (D' r' : Term) : Form :=
    .imp (Data7 D') (AtReach true false true (.num qFETCH) D' (push7 dP r') (.num qFETCH) D' (push7 dP r'))
  have hFS : ∀ a b, SafeClean (F a b) := fun _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)
  have hFSub : ∀ a b v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b).subst v s = F (a.subst v s) (b.subst v s) := fun _ _ v hv s => by
    simp only [F, Form.subst, data7_subst _ v (by omega), push7_subst, atReach_subst _ _ _ v hv, term_subst_num]
  have hCore : Prov [guardTrace] (F (.var 700) (.var 701)) := by
    refine impI ?_
    let Δ0 := [Data7 (.var 700), guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 600 ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (frTrace (by omega))
    have hExPr : Prov Δ0 (.ex 600 (Paint7Rev (.var 700) (push7 dP (.var 701)) (.var 600))) :=
      paint7Rev_total 600 (by decide) (tbv 700) (termBelow_push7 dP (tbv 701)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
        (data7_to_preData7 (tbv 700) assumeHead)
    refine exE 600 (hFr0 600 (Or.inr (Or.inl rfl)))
      (atReach_not_free (by decide) (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))
        (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) hExPr ?_
    let Δ1 := Paint7Rev (.var 700) (push7 dP (.var 701)) (.var 600) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hTr1 : Prov Δ1 guardTrace := weakHead (weakHead assumeHead)
    have hD1 : Prov Δ1 (Data7 (.var 700)) := weakHead assumeHead
    have hP0 : Prov Δ1 (Push7 (.var 700) .zero (.var 700)) := push7_zero_right (tbv 700) (data7_to_nz7 (tbv 700) hD1)
    have s1 := atReach_stepL arm_0_P (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 700).1 (cbv 701).1 hTr1
    have s2 := scanL_qFU_pa (cbv 700) cb_zero (cb_push7 dP (cbv 701)) (cbv 600) (cbv 700) hTr1 (data7_to_preData7 (tbv 700) hD1) assumeHead hP0
    have s3 := atReach_L_to_R_zero (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFU) (cbv 600).1
    have s4raw := atReach_stepR arm_4_G (hFr1 850 (Or.inr rfl)) clean_zero (cbv 600).1 hTr1
    have s4 : Prov Δ1 (AtReach true false false (.num qFU) .zero (push7 dG (.var 600)) (.num qRESTORE) .zero (.var 600)) :=
      atReach_congr (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFU) clean_zero (cb_push7 dG (cbv 600)).1 (clean_num qRESTORE) (cb_push7 dG cb_zero).1 (cbv 600).1
        (clean_num qFU) clean_zero (cb_push7 dG (cbv 600)).1 (clean_num qRESTORE) clean_zero (cbv 600).1
        (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (ofDerives zero_eq_push7_zero)) (eqRefl _) s4raw
    have s5 := paint_path_pa arm_5_O arm_5_E (cbv 700) cb_zero (cb_push7 dP (cbv 701)) (cbv 600) (cbv 700) hTr1 hD1 assumeHead hP0
    have s6 := atReach_stepL arm_5_P (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 700).1 (cbv 701).1 hTr1
    have c12 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dP (cbv 701))
      (termBelow_num 800 qFU) (tbv 700) (termBelow_push7 dP (tbv 701)) (termBelow_num 800 qFU) tb0 (tbv 600) s1 s2
    have c13 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dP (cbv 701))
      (termBelow_num 800 qFU) tb0 (tbv 600) (termBelow_num 800 qFU) tb0 (termBelow_push7 dG (tbv 600)) c12 s3
    have c14 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dP (cbv 701))
      (termBelow_num 800 qFU) tb0 (termBelow_push7 dG (tbv 600)) (termBelow_num 800 qRESTORE) tb0 (tbv 600) c13 s4
    have c15 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dP (cbv 701))
      (termBelow_num 800 qRESTORE) tb0 (tbv 600) (termBelow_num 800 qRESTORE) (tbv 700) (termBelow_push7 dP (tbv 701)) c14 s5
    exact atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 700) (cb_push7 dP (cbv 701))
      (termBelow_num 800 qRESTORE) (tbv 700) (termBelow_push7 dP (tbv 701)) (termBelow_num 800 qFETCH) (tbv 700) (termBelow_push7 dP (tbv 701)) c15 s6
  have b1 := inst_trace_var (x := 700) (by decide) (hFS _ _ 700 (.var 940) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))) hCore
  rw [hFSub _ _ 700 (Or.inl ⟨by decide, by decide⟩)] at b1; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide] at b1
  have b2 := inst_trace_var (x := 701) (by decide) (hFS _ _ 701 (.var 941) (Or.inl ⟨by decide, by decide⟩) (cleanOutside_var_ge (by decide))) b1
  rw [hFSub _ _ 701 (Or.inl ⟨by decide, by decide⟩)] at b2; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide] at b2
  have i1 := inst_trace_var (x := 940) (by decide) (hFS _ _ 940 D (Or.inr (by decide)) (cleanOutside_of_cb hD)) b2
  rw [hFSub _ _ 940 (Or.inr (by decide))] at i1; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide] at i1
  have i2 := inst_trace_var (x := 941) (by decide) (hFS _ _ 941 r (Or.inr (by decide)) (cleanOutside_of_cb hr)) i1
  rw [hFSub _ _ 941 (Or.inr (by decide))] at i2; simp only [Term.subst, ↓reduceIte, term_subst_of_not_free D 941 r (termBelow_not_mem hD.2 (by omega))] at i2
  exact impE (lift_from_trace hTr i2) hData

/-- High-promotion turn (`high6` / `high_turn6`): owns a real `dE` on the left,
    repays `dB ↦ dX` in `qSTRIP`, and runs `lender6` over `c` copies of `dX` into `qRESTORE`. -/
theorem high_turn6_pa {Γ : List Form} {c D bank r rX lStart lEnd : Term}
    (hc : CleanBelow c) (hD : CleanBelow D) (hbank : CleanBelow bank) (hr : CleanBelow r)
    (hrX : CleanBelow rX) (hlS : CleanBelow lStart) (hlE : CleanBelow lEnd)
    (hTr : Prov Γ guardTrace)
    (hData : Prov Γ (Data7 D)) (hPushS : Prov Γ (Push7 D (push7 dE bank) lStart))
    (hRX : Prov Γ (PushRun (.num dX) c (push7 dP r) rX))
    (hLO : Prov Γ (PushRun (.num dO) c (push7 dX lStart) lEnd)) :
    Prov Γ (AtReach true false false (.num qFETCH) lStart (push7 dX rX) (.num qRESTORE) (push7 dP lEnd) r) := by
  let F (c' D' b' r' rX' lS' lE' : Term) : Form :=
    .imp (Data7 D') (.imp (Push7 D' (push7 dE b') lS') (.imp (PushRun (.num dX) c' (push7 dP r') rX')
      (.imp (PushRun (.num dO) c' (push7 dX lS') lE')
        (AtReach true false false (.num qFETCH) lS' (push7 dX rX') (.num qRESTORE) (push7 dP lE') r'))))
  have hFS : ∀ a b c' d e g h, SafeClean (F a b c' d e g h) := fun _ _ _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (data7_boundIn _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (push7_boundIn _ _ _))
        (safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _))
          (safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _))))
  have hFSub : ∀ a b c' d e g h v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c' d e g h).subst v s =
      F (a.subst v s) (b.subst v s) (c'.subst v s) (d.subst v s) (e.subst v s) (g.subst v s) (h.subst v s) :=
    fun _ _ _ _ _ _ _ v hv s => by
      simp only [F, Form.subst, data7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega),
        pushRun_subst _ _ _ _ v (by omega), push7_subst, atReach_subst _ _ _ v hv, term_subst_num]
  have hCore : Prov [guardTrace] (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)) := by
    refine impI (impI (impI (impI ?_)))
    let Δ0 := [PushRun (.num dO) (.var 700) (push7 dX (.var 705)) (.var 706),
      PushRun (.num dX) (.var 700) (push7 dP (.var 703)) (.var 704),
      Push7 (.var 701) (push7 dE (.var 702)) (.var 705), Data7 (.var 701), guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 600 ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (frTrace (by omega)))))
    have hExPr : Prov Δ0 (.ex 600 (Paint7Rev (.var 701) (push7 dB (.var 704)) (.var 600))) :=
      paint7Rev_total 600 (by decide) (tbv 701) (termBelow_push7 dB (tbv 704)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
        (data7_to_preData7 (tbv 701) (weakHead (weakHead (weakHead assumeHead))))
    refine exE 600 (hFr0 600 (Or.inr (Or.inl rfl)))
      (atReach_not_free (by decide) (not_mem_vars_num 600 qFETCH) (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))
        (not_mem_vars_num 600 qRESTORE) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars])) hExPr ?_
    let Δ1 := Paint7Rev (.var 701) (push7 dB (.var 704)) (.var 600) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr0 u (by omega))
    have hTr1 : Prov Δ1 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hD1 : Prov Δ1 (Data7 (.var 701)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hPS1 : Prov Δ1 (Push7 (.var 701) (push7 dE (.var 702)) (.var 705)) := weakHead (weakHead (weakHead assumeHead))
    have s1 := atReach_stepL arm_0_X (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (cbv 705).1 (cbv 704).1 hTr1
    have s2 := scanL_qFX_pa (cbv 701) (cb_push7 dE (cbv 702)) (cb_push7 dB (cbv 704)) (cbv 600) (cbv 705) hTr1 hD1 assumeHead hPS1
    have s3 := atReach_L_to_R_push7 (d := dE) (by decide) (hFr1 850 (Or.inr rfl)) (hFr1 35 (Or.inl ⟨by omega, by omega⟩)) (hFr1 36 (Or.inl ⟨by omega, by omega⟩)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFX) (cbv 702).1 (cbv 600).1
    have s4 := atReach_stepR arm_3_E (hFr1 850 (Or.inr rfl)) (cbv 702).1 (cbv 600).1 hTr1
    have s5 := paint_path_pa arm_2_O arm_2_E (cbv 701) (cb_push7 dE (cbv 702)) (cb_push7 dB (cbv 704)) (cbv 600) (cbv 705) hTr1 hD1 assumeHead hPS1
    have s6 := atReach_stepR arm_2_B (hFr1 850 (Or.inr rfl)) (cbv 705).1 (cbv 704).1 hTr1
    have s7 := lender6_pa (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cbv 700) (cb_push7 dX (cbv 705)) (cbv 703) (cbv 706) (cbv 704) hTr1 (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    have c12 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qFX) (tbv 705) (termBelow_push7 dB (tbv 704)) (termBelow_num 800 qFX) (termBelow_push7 dE (tbv 702)) (tbv 600) s1 s2
    have c13 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qFX) (termBelow_push7 dE (tbv 702)) (tbv 600) (termBelow_num 800 qFX) (tbv 702) (termBelow_push7 dE (tbv 600)) c12 s3
    have c14 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qFX) (tbv 702) (termBelow_push7 dE (tbv 600)) (termBelow_num 800 qSTRIP) (termBelow_push7 dE (tbv 702)) (tbv 600) c13 s4
    have c15 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qSTRIP) (termBelow_push7 dE (tbv 702)) (tbv 600) (termBelow_num 800 qSTRIP) (tbv 705) (termBelow_push7 dB (tbv 704)) c14 s5
    have c16 := atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qSTRIP) (tbv 705) (termBelow_push7 dB (tbv 704)) (termBelow_num 800 qSTRIP) (termBelow_push7 dX (tbv 705)) (tbv 704) c15 s6
    exact atReach_trans (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩)) (cb_num qFETCH) (cbv 705) (cb_push7 dX (cbv 704))
      (termBelow_num 800 qSTRIP) (termBelow_push7 dX (tbv 705)) (tbv 704) (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 706)) (tbv 703) c16 s7
  have bStep : ∀ {v y : Nat} {a b c' d e g h : Term}, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → 937 ≤ y →
      Prov [guardTrace] (F a b c' d e g h) →
      Prov [guardTrace] (F (a.subst v (.var y)) (b.subst v (.var y)) (c'.subst v (.var y)) (d.subst v (.var y)) (e.subst v (.var y)) (g.subst v (.var y)) (h.subst v (.var y))) := by
    intro v y a b c' d e g h hv hy hp
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c' d e g h v (.var y) hv (cleanOutside_var_ge hy)) hp
    rwa [hFSub a b c' d e g h v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c' d e g h : Term}, 937 ≤ v → CleanBelow s →
      Prov [guardTrace] (F a b c' d e g h) →
      Prov [guardTrace] (F (a.subst v s) (b.subst v s) (c'.subst v s) (d.subst v s) (e.subst v s) (g.subst v s) (h.subst v s)) := by
    intro v s a b c' d e g h hv hs hp
    have h' := inst_trace_var (x := v) (by omega) (hFS a b c' d e g h v s (Or.inr hv) (cleanOutside_of_cb hs)) hp
    rwa [hFSub a b c' d e g h v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 940) (Or.inl ⟨by decide, by decide⟩) (by decide) hCore; simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide, show (704:Nat)≠700 by decide, show (705:Nat)≠700 by decide, show (706:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 941) (Or.inl ⟨by decide, by decide⟩) (by decide) b1; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide, show (704:Nat)≠701 by decide, show (705:Nat)≠701 by decide, show (706:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 942) (Or.inl ⟨by decide, by decide⟩) (by decide) b2; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠702 by decide, show (941:Nat)≠702 by decide, show (703:Nat)≠702 by decide, show (704:Nat)≠702 by decide, show (705:Nat)≠702 by decide, show (706:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 943) (Or.inl ⟨by decide, by decide⟩) (by decide) b3; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠703 by decide, show (941:Nat)≠703 by decide, show (942:Nat)≠703 by decide, show (704:Nat)≠703 by decide, show (705:Nat)≠703 by decide, show (706:Nat)≠703 by decide] at b4
  have b5 := bStep (v := 704) (y := 944) (Or.inl ⟨by decide, by decide⟩) (by decide) b4; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠704 by decide, show (941:Nat)≠704 by decide, show (942:Nat)≠704 by decide, show (943:Nat)≠704 by decide, show (705:Nat)≠704 by decide, show (706:Nat)≠704 by decide] at b5
  have b6 := bStep (v := 705) (y := 945) (Or.inl ⟨by decide, by decide⟩) (by decide) b5; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠705 by decide, show (941:Nat)≠705 by decide, show (942:Nat)≠705 by decide, show (943:Nat)≠705 by decide, show (944:Nat)≠705 by decide, show (706:Nat)≠705 by decide] at b6
  have b7 := bStep (v := 706) (y := 946) (Or.inl ⟨by decide, by decide⟩) (by decide) b6; simp only [Term.subst, ↓reduceIte, show (940:Nat)≠706 by decide, show (941:Nat)≠706 by decide, show (942:Nat)≠706 by decide, show (943:Nat)≠706 by decide, show (944:Nat)≠706 by decide, show (945:Nat)≠706 by decide] at b7
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : CleanBelow t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht.2 hv)
  have i1 := iStep (v := 940) (s := c) (by decide) hc b7; simp only [Term.subst, ↓reduceIte, show (941:Nat)≠940 by decide, show (942:Nat)≠940 by decide, show (943:Nat)≠940 by decide, show (944:Nat)≠940 by decide, show (945:Nat)≠940 by decide, show (946:Nat)≠940 by decide] at i1
  have i2 := iStep (v := 941) (s := D) (by decide) hD i1; simp only [Term.subst, ↓reduceIte, nf 941 D hc (by omega), show (942:Nat)≠941 by decide, show (943:Nat)≠941 by decide, show (944:Nat)≠941 by decide, show (945:Nat)≠941 by decide, show (946:Nat)≠941 by decide] at i2
  have i3 := iStep (v := 942) (s := bank) (by decide) hbank i2; simp only [Term.subst, ↓reduceIte, nf 942 bank hc (by omega), nf 942 bank hD (by omega), show (943:Nat)≠942 by decide, show (944:Nat)≠942 by decide, show (945:Nat)≠942 by decide, show (946:Nat)≠942 by decide] at i3
  have i4 := iStep (v := 943) (s := r) (by decide) hr i3; simp only [Term.subst, ↓reduceIte, nf 943 r hc (by omega), nf 943 r hD (by omega), nf 943 r hbank (by omega), show (944:Nat)≠943 by decide, show (945:Nat)≠943 by decide, show (946:Nat)≠943 by decide] at i4
  have i5 := iStep (v := 944) (s := rX) (by decide) hrX i4; simp only [Term.subst, ↓reduceIte, nf 944 rX hc (by omega), nf 944 rX hD (by omega), nf 944 rX hbank (by omega), nf 944 rX hr (by omega), show (945:Nat)≠944 by decide, show (946:Nat)≠944 by decide] at i5
  have i6 := iStep (v := 945) (s := lStart) (by decide) hlS i5; simp only [Term.subst, ↓reduceIte, nf 945 lStart hc (by omega), nf 945 lStart hD (by omega), nf 945 lStart hbank (by omega), nf 945 lStart hr (by omega), nf 945 lStart hrX (by omega), show (946:Nat)≠945 by decide] at i6
  have i7 := iStep (v := 946) (s := lEnd) (by decide) hlE i6; simp only [Term.subst, ↓reduceIte, nf 946 lEnd hc (by omega), nf 946 lEnd hD (by omega), nf 946 lEnd hbank (by omega), nf 946 lEnd hr (by omega), nf 946 lEnd hrX (by omega), nf 946 lEnd hlS (by omega)] at i7
  exact impE (impE (impE (impE (lift_from_trace hTr i7) hData) hPushS) hRX) hLO

/-! ## 2. Macro Guard Flights (`consume_zeros6`, `compare_batch6`, `paid_path6`, `unpaid_path6`, `plan_sound6`) -/

/-- If `base ≠ 0` and `Push7 xs base out` with `Nz7 xs`, then `out ≠ 0`. -/
theorem push7_ne_zero_right {Γ : List Form} {xs base out : Term}
    (hxs : TermBelow 800 xs) (hb : TermBelow 800 base) (ho : TermBelow 800 out)
    (hNz : Prov Γ (Nz7 xs)) (hbNe : Prov Γ (.neg (.eq base .zero))) (hP : Prov Γ (Push7 xs base out)) :
    Prov Γ (.neg (.eq out .zero)) := by
  have hClosed : Prov Γ (.imp (Nz7 xs) (.imp (.neg (.eq base .zero)) (.imp (Push7 xs base out) (.neg (.eq out .zero))))) := by
    refine close_inst6 (Γ := Γ)
      (fun a b c _ _ _ => .imp (Nz7 a) (.imp (.neg (.eq b .zero)) (.imp (Push7 a b c) (.neg (.eq c .zero)))))
      (fun _ _ _ _ _ _ => allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _)))))
      (fun _ _ _ _ _ _ v hv _ => by
        simp only [Form.subst, nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst])
      hxs hb ho tb0 tb0 tb0 ?_
    refine impI (impI (impI ?_))
    let Δ0 := [Push7 (.var 700) (.var 701) (.var 702), .neg (.eq (.var 701) .zero), Nz7 (.var 700)]
    have hFr : ∀ u, 600 ≤ u → u ≤ 602 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hG : ∀ u, 600 ≤ u → u ≤ 602 → u ∉ (Form.neg (.eq (.var 702) .zero)).freeVars := fun u _ _ =>
      not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
    refine nz7_cases 600 601 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 600 (by omega) (by omega)) (hFr 601 (by omega) (by omega)) (hG 600 (by omega) (by omega)) (hG 601 (by omega) (by omega))
      (weakHead (weakHead assumeHead)) ?_ ?_
    · have hE : Prov (Form.eq (.var 700) .zero :: Δ0) (.eq (.var 702) (.var 701)) :=
        push7_elim_nil (tbv 701) (tbv 702)
          (push7_form_congr (to900v 700) (to900v 701) (to900v 702) (to900 tb0) (to900v 701) (to900v 702)
            assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact negI (negE (weakHead (weakHead (weakHead assumeHead))) (eqTrans (eqSymm (weakHead hE)) assumeHead))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 600) (.var 601))) (.and (.lt .zero (.var 600)) (.lt (.var 600) radix))) (Nz7 (.var 601))
      let Δ1 := bC :: Δ0
      have hEP : Prov Δ1 (.ex 602 (.and (.eq (.var 702) (push7T (.var 600) (.var 602))) (Push7 (.var 601) (.var 701) (.var 602)))) :=
        push7_elim_cons 602 (by decide) (tbv 600) (tbv 601) (tbv 701) (tbv 702)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
          (push7_form_congr (to900v 700) (to900v 701) (to900v 702) (to900 (termBelow_push7T (tbv 600) (tbv 601))) (to900v 701) (to900v 702)
            (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      refine exE 602 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
        (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_lt (by simp [Term.vars]) (by rw [radix, term_vars_num]; simp))))
        (nz7_not_free (by simp [Term.vars]))) (hFr 602 (by omega) (by omega))) (hG 602 (by omega) (by omega)) hEP ?_
      exact negI (negE (push7T_ne_zero (andEL (andER (andEL (weakHead (weakHead assumeHead))))))
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) assumeHead))
  exact impE (impE (impE hClosed hNz) hbNe) hP

/-- Unpack `.ex x body` (`x ∈ [810, 849)`) directly into a fresh variable `y < 800` via `body.subst x (.var y) = body'`,
    avoiding intermediate `ex_eq_var` and `*_congr` boilerplate. -/
theorem exE_below_eq {Γ : List Form} (y x : Nat) {body body' G : Form}
    (hEx : Prov Γ (.ex x body))
    (hSafe : SafeSubst x (.var y) body) (hEq : body.subst x (.var y) = body')
    (hFrX : FreshInCtx x Γ) (hGX : x ∉ G.freeVars)
    (hFrY : FreshInCtx y Γ) (hFrBY : y ∉ body.freeVars) (hGY : y ∉ G.freeVars)
    (hxy : x ≠ y)
    (hCont : Prov (body' :: Γ) G) : Prov Γ G := by
  refine exE x hFrX hGX hEx ?_
  refine exE y (freshInCtx_cons hFrBY hFrY) hGY (ex_eq_var y (.var x) (by simp [Term.vars, Ne.symm hxy])) ?_
  have hSub : Prov (.eq (.var y) (.var x) :: body :: Γ) body' := by
    rw [← hEq]
    exact eqSubstCtx x (.var x) (.var y) body (safe_self x body) hSafe (eqSymm assumeHead)
      (by rw [BeeperPA.PAControls.form_subst_var_self]; exact weakHead assumeHead)
  exact cut hSub (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hCont)

/-- Consume a trailing run of `n` blank-backed `dP` symbols on the left tape (`consume_zeros6`). -/
theorem consume_zeros6_pa {Γ : List Form} {n r lFull rFull : Term}
    (hn : CleanBelow n) (hr : CleanBelow r) (hlF : CleanBelow lFull) (hrF : CleanBelow rFull)
    (hTr : Prov Γ guardTrace)
    (hL : Prov Γ (PushRun (.num dP) n .zero lFull))
    (hR : Prov Γ (PushRun (.num dP) n r rFull)) :
    Prov Γ (AtReach false true true (.num qFETCH) lFull r (.num qFETCH) .zero rFull) := by
  let F (n' r' lF' rF' _ : Term) : Form :=
    .imp (PushRun (.num dP) n' .zero lF') (.imp (PushRun (.num dP) n' r' rF')
      (AtReach false true true (.num qFETCH) lF' r' (.num qFETCH) .zero rF'))
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _))
      (safeClean_imp (safeClean_of_boundIn (by decide) (pushRun_boundIn _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _))
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2 | h3
    · rcases pushRun_freeVars _ _ _ _ z h1 with h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z dP h')
      · exact Or.inl h'
      · simp [Term.vars] at h'
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases pushRun_freeVars _ _ _ _ z h2 with h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z dP h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rcases atReach_freeVars hz h3 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inl h')
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · simp [Term.vars] at h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, pushRun_subst _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num, Term.subst]
  have hAll : Prov Γ (F n r lFull rFull .zero) := trace_nat_ind5 F hFS hFFV hFSub
    (by
      refine impI (impI ?_)
      let Δ := [PushRun (.num dP) .zero (.var 701) (.var 703), PushRun (.num dP) .zero .zero (.var 702), guardTrace]
      have hFr : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (frTrace (by omega)))
      have eL : Prov Δ (.eq (.var 702) .zero) := pushRun_elim_zero (termBelow_num 800 dP) tb0 (tbv 702) (weakHead assumeHead)
      have eR : Prov Δ (.eq (.var 703) (.var 701)) := pushRun_elim_zero (termBelow_num 800 dP) (tbv 701) (tbv 703) assumeHead
      exact atReach_congr (hFr 850 (Or.inr rfl)) (hFr 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) clean_zero (cbv 701).1 (clean_num qFETCH) clean_zero (cbv 701).1
        (clean_num qFETCH) (cbv 702).1 (cbv 701).1 (clean_num qFETCH) clean_zero (cbv 703).1
        (eqRefl _) (eqSymm eL) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm eR)
        (atReach_refl (hFr 850 (Or.inr rfl)) (clean_num qFETCH) clean_zero (cbv 701).1))
    (by
      refine impI (impI ?_)
      let IH := Form.all 701 (.all 702 (.all 703 (.all 704 (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))))
      let Δ0 := [PushRun (.num dP) (.succ (.var 700)) (.var 701) (.var 703),
        PushRun (.num dP) (.succ (.var 700)) .zero (.var 702), IH, guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 601) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hm with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                             rcases hFFV (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega))))
      have hGNF : ∀ u, 600 ≤ u → u ≤ 601 → u ∉ (AtReach false true true (.num qFETCH) (.var 702) (.var 701) (.num qFETCH) .zero (.var 703)).freeVars :=
        fun u h1 h2 => atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (by simp [Term.vars]; omega)
      have hEL : Prov Δ0 (.ex 600 (.and (.eq (.var 702) (push7 dP (.var 600))) (PushRun (.num dP) (.var 700) .zero (.var 600)))) :=
        pushRun_elim_succ 600 (by decide) (termBelow_num 800 dP) (tbv 700) tb0 (tbv 702)
          ⟨not_mem_vars_num 600 dP, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)
      refine exE 600 (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hGNF 600 (by omega) (by omega)) hEL ?_
      let Δ1 := Form.and (.eq (.var 702) (push7 dP (.var 600))) (PushRun (.num dP) (.var 700) .zero (.var 600)) :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 601 ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))) (hFr0 u (by omega))
      have hExR : Prov Δ1 (.ex 601 (PushRun (.num dP) (.var 700) (push7 dP (.var 701)) (.var 601))) :=
        pushRun_total 601 (by decide) (termBelow_num 800 dP) (tbv 700) (termBelow_push7 dP (tbv 701))
          ⟨not_mem_vars_num 601 dP, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
      refine exE 601 (hFr1 601 (Or.inr (Or.inl rfl))) (hGNF 601 (by omega) (by omega)) hExR ?_
      let Δ2 := PushRun (.num dP) (.var 700) (push7 dP (.var 701)) (.var 601) :: Δ1
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr1 u (by omega))
      have hTr2 : Prov Δ2 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hEqR : Prov Δ2 (.eq (.var 601) (.var 703)) :=
        pushRun_unique (termBelow_num 800 dP) (termBelow_succ (tbv 700)) (tbv 701) (tbv 601) (tbv 703)
          (pushRun_snoc (termBelow_num 800 dP) (tbv 700) (tbv 701) (tbv 601) assumeHead) (weakHead (weakHead assumeHead))
      have hD600 : Prov Δ2 (Data7 (.var 600)) :=
        pushRun_dP_data7 (tbv 700) tb0 (tbv 600) data7_nil (andER (weakHead assumeHead))
      have s1 := atReach_L_to_R_push7 (d := dP) (by decide) (hFr2 850 (Or.inr rfl)) (hFr2 35 (Or.inl ⟨by omega, by omega⟩))
        (hFr2 36 (Or.inl ⟨by omega, by omega⟩)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 600).1 (cbv 701).1
      have s2 := low6_qFU_blank_pa (cbv 600) (cbv 701) hTr2 hD600
      have hIH2 : Prov Δ2 (F (.var 700) (push7 dP (.var 701)) (.var 600) (.var 601) .zero) :=
        inst_all4_clean (fun b c d e => F (.var 700) b c d e) (fun b c d e => hFS (.var 700) b c d e)
          (fun b c d e z hz h => by rcases hFFV (.var 700) b c d e z hz h with h' | h' | h' | h' | h'
                                    · simp [Term.vars] at h'; exact Or.inr (Or.inr (Or.inr (Or.inr h')))
                                    · exact Or.inl h'
                                    · exact Or.inr (Or.inl h')
                                    · exact Or.inr (Or.inr (Or.inl h'))
                                    · exact Or.inr (Or.inr (Or.inr (Or.inl h'))))
          (fun b c d e v hv s => by rw [hFSub (.var 700) b c d e v (by omega)]; simp [Term.subst, show (700:Nat)≠v by omega])
          (cb_push7 dP (cbv 701)) (cbv 600) (cbv 601) cb_zero (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have s3 := impE (impE hIH2 (andER (weakHead assumeHead))) assumeHead
      have c12 := atReach_trans (hFr2 850 (Or.inr rfl)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dP (cbv 600)) (cbv 701) (termBelow_num 800 qFETCH) (tbv 600) (termBelow_push7 dP (tbv 701))
        (termBelow_num 800 qFETCH) (tbv 600) (termBelow_push7 dP (tbv 701)) s1 s2
      have c13 := atReach_trans (hFr2 850 (Or.inr rfl)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dP (cbv 600)) (cbv 701) (termBelow_num 800 qFETCH) (tbv 600) (termBelow_push7 dP (tbv 701))
        (termBelow_num 800 qFETCH) tb0 (tbv 601) c12 s3
      exact atReach_congr (hFr2 850 (Or.inr rfl)) (hFr2 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cb_push7 dP (cbv 600)).1 (cbv 701).1 (clean_num qFETCH) clean_zero (cbv 601).1
        (clean_num qFETCH) (cbv 702).1 (cbv 701).1 (clean_num qFETCH) clean_zero (cbv 703).1
        (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) (eqRefl _) (eqRefl _) hEqR
        (atReach_weaken_safe (hFr2 850 (Or.inr rfl)) (clean_num qFETCH) (cb_push7 dP (cbv 600)).1 (cbv 701).1 (hFr2 37 (Or.inl ⟨by omega, by omega⟩)) c13))
    hn hr hlF hrF cb_zero hTr
  exact impE (impE hAll hL) hR

private def cbBody (n lS r lE rE k u tO ro rk rkn : Term) : Form :=
  .and (PushRun (.num dO) n tO ro)
  (.and (PushRun (.num dX) k ro rk)
  (.and (PushRun (.num dX) (.add n u) (push7 dP rk) lS)
  (.and (PushRun (.num dX) (.add k n) tO rkn)
  (.and (PushRun (.num dX) u (push7 dP rkn) lE)
        (PushRun (.num dX) n r rE)))))

private def cbHyp (n lS r lE rE : Term) : Form :=
  .ex 810 (.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815
    (cbBody n lS r lE rE (.var 810) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815)))))))

private theorem cbBody_boundIn (n lS r lE rE k u tO ro rk rkn : Term) :
    AllBoundIn 800 906 (cbBody n lS r lE rE k u tO ro rk rkn) :=
  allBoundIn_and (pushRun_boundIn _ _ _ _) (allBoundIn_and (pushRun_boundIn _ _ _ _)
  (allBoundIn_and (pushRun_boundIn _ _ _ _) (allBoundIn_and (pushRun_boundIn _ _ _ _)
  (allBoundIn_and (pushRun_boundIn _ _ _ _) (pushRun_boundIn _ _ _ _)))))

private theorem cbHyp_boundIn (n lS r lE rE : Term) : AllBoundIn 800 906 (cbHyp n lS r lE rE) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _))))))

private theorem cbBody_subst (n lS r lE rE k u tO ro rk rkn : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (cbBody n lS r lE rE k u tO ro rk rkn).subst v s =
      cbBody (n.subst v s) (lS.subst v s) (r.subst v s) (lE.subst v s) (rE.subst v s)
        (k.subst v s) (u.subst v s) (tO.subst v s) (ro.subst v s) (rk.subst v s) (rkn.subst v s) := by
  simp only [cbBody, Form.and, Form.subst, pushRun_subst _ _ _ _ v hv, push7_subst, term_subst_num, Term.subst]

private theorem cbHyp_subst (n lS r lE rE : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (cbHyp n lS r lE rE).subst v s = cbHyp (n.subst v s) (lS.subst v s) (r.subst v s) (lE.subst v s) (rE.subst v s) := by
  simp only [cbHyp, Form.ex, Form.subst, show (810:Nat)≠v by omega, show (811:Nat)≠v by omega,
    show (812:Nat)≠v by omega, show (813:Nat)≠v by omega, show (814:Nat)≠v by omega, show (815:Nat)≠v by omega,
    ↓reduceIte, cbBody_subst _ _ _ _ _ _ _ _ _ _ _ v (by omega), Term.subst]

private theorem cbHyp_freeVars (n lS r lE rE : Term) (z : Nat) (h : z ∈ (cbHyp n lS r lE rE).freeVars) :
    z ∈ n.vars ∨ z ∈ lS.vars ∨ z ∈ r.vars ∨ z ∈ lE.vars ∨ z ∈ rE.vars := by
  simp only [cbHyp, cbBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6, h15⟩, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
  · rcases pushRun_freeVars _ _ _ _ z h1 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dO h')
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases pushRun_freeVars _ _ _ _ z h2 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases pushRun_freeVars _ _ _ _ z h3 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · simp only [Term.vars, List.mem_append] at h'; rcases h' with h' | h'; exact Or.inl h'; simp at h'; omega
    · exact False.elim (not_mem_push7 (by simp [Term.vars]; omega) h')
    · exact Or.inr (Or.inl h')
  · rcases pushRun_freeVars _ _ _ _ z h4 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · simp only [Term.vars, List.mem_append] at h'; rcases h' with h' | h'; simp at h'; omega; exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases pushRun_freeVars _ _ _ _ z h5 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · simp [Term.vars] at h'; omega
    · exact False.elim (not_mem_push7 (by simp [Term.vars]; omega) h')
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases pushRun_freeVars _ _ _ _ z h6 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

private theorem cbHyp_not_free {n lS r lE rE : Term} {z : Nat}
    (h1 : z ∉ n.vars) (h2 : z ∉ lS.vars) (h3 : z ∉ r.vars) (h4 : z ∉ lE.vars) (h5 : z ∉ rE.vars) :
    z ∉ (cbHyp n lS r lE rE).freeVars := fun hm => by
  rcases cbHyp_freeVars n lS r lE rE z hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

private theorem cbHyp_intro {Γ : List Form} {n lS r lE rE k u tO ro rk rkn : Term}
    (hn : TermBelow 800 n) (hlS : TermBelow 800 lS) (hr : TermBelow 800 r) (hlE : TermBelow 800 lE) (hrE : TermBelow 800 rE)
    (hk : TermBelow 800 k) (hu : TermBelow 800 u) (htO : TermBelow 800 tO) (hro : TermBelow 800 ro) (hrk : TermBelow 800 rk) (hrkn : TermBelow 800 rkn)
    (h : Prov Γ (cbBody n lS r lE rE k u tO ro rk rkn)) : Prov Γ (cbHyp n lS r lE rE) := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  refine exI_below 810 k _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _)))))) hk ?_
  simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide,
    show (814:Nat)≠810 by decide, show (815:Nat)≠810 by decide, ↓reduceIte, cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)),
    Term.subst, nf 810 k hn (by omega), nf 810 k hlS (by omega), nf 810 k hr (by omega), nf 810 k hlE (by omega), nf 810 k hrE (by omega)]
  refine exI_below 811 u _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _))))) hu ?_
  simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide,
    show (814:Nat)≠811 by decide, show (815:Nat)≠811 by decide, ↓reduceIte, cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)),
    Term.subst, nf 811 u hn (by omega), nf 811 u hlS (by omega), nf 811 u hr (by omega), nf 811 u hlE (by omega), nf 811 u hrE (by omega), nf 811 u hk (by omega)]
  refine exI_below 812 tO _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _)))) htO ?_
  simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, show (815:Nat)≠812 by decide, ↓reduceIte,
    cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 tO hn (by omega), nf 812 tO hlS (by omega),
    nf 812 tO hr (by omega), nf 812 tO hlE (by omega), nf 812 tO hrE (by omega), nf 812 tO hk (by omega), nf 812 tO hu (by omega)]
  refine exI_below 813 ro _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _))) hro ?_
  simp only [Form.subst, show (814:Nat)≠813 by decide, show (815:Nat)≠813 by decide, ↓reduceIte,
    cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, nf 813 ro hn (by omega), nf 813 ro hlS (by omega),
    nf 813 ro hr (by omega), nf 813 ro hlE (by omega), nf 813 ro hrE (by omega), nf 813 ro hk (by omega), nf 813 ro hu (by omega), nf 813 ro htO (by omega)]
  refine exI_below 814 rk _ (allBoundIn_ex (by omega) (by omega) (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _)) hrk ?_
  simp only [Form.subst, show (815:Nat)≠814 by decide, ↓reduceIte, cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)),
    Term.subst, nf 814 rk hn (by omega), nf 814 rk hlS (by omega), nf 814 rk hr (by omega), nf 814 rk hlE (by omega), nf 814 rk hrE (by omega),
    nf 814 rk hk (by omega), nf 814 rk hu (by omega), nf 814 rk htO (by omega), nf 814 rk hro (by omega)]
  refine exI_below 815 rkn _ (cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _) hrkn ?_
  simpa only [cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 815 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    nf 815 rkn hn (by omega), nf 815 rkn hlS (by omega), nf 815 rkn hr (by omega), nf 815 rkn hlE (by omega), nf 815 rkn hrE (by omega),
    nf 815 rkn hk (by omega), nf 815 rkn hu (by omega), nf 815 rkn htO (by omega), nf 815 rkn hro (by omega), nf 815 rkn hrk (by omega)] using h

private theorem cbHyp_elim {Γ : List Form} {n lS r lE rE : Term} {G : Form}
    (hn : TermBelow 800 n) (hlS : TermBelow 800 lS) (hr : TermBelow 800 r) (hlE : TermBelow 800 lE) (hrE : TermBelow 800 rE)
    (hFr : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (810 ≤ u ∧ u ≤ 815) → FreshInCtx u Γ)
    (hG : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (810 ≤ u ∧ u ≤ 815) → u ∉ G.freeVars)
    (hNotIn : ∀ u, 600 ≤ u → u ≤ 605 → u ∉ n.vars ∧ u ∉ lS.vars ∧ u ∉ r.vars ∧ u ∉ lE.vars ∧ u ∉ rE.vars)
    (hEx : Prov Γ (cbHyp n lS r lE rE))
    (hCont : Prov (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) :: Γ) G) :
    Prov Γ G := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  have hB0 : ∀ a b c d e g, AllBoundIn 800 906 (cbBody n lS r lE rE a b c d e g) := fun _ _ _ _ _ _ => cbBody_boundIn _ _ _ _ _ _ _ _ _ _ _
  have hNFBody : ∀ {a b c d e g : Term} {u : Nat}, u ∉ n.vars → u ∉ lS.vars → u ∉ r.vars → u ∉ lE.vars → u ∉ rE.vars →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars → u ∉ e.vars → u ∉ g.vars →
      u ∉ (cbBody n lS r lE rE a b c d e g).freeVars := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dO) h1 h8 h9)
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dX) h6 h9 h10)
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dX) (by intro hm; simp only [Term.vars, List.mem_append] at hm; rcases hm with hm | hm; exact h1 hm; exact h7 hm) (not_mem_push7 h10) h2)
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dX) (by intro hm; simp only [Term.vars, List.mem_append] at hm; rcases hm with hm | hm; exact h6 hm; exact h1 hm) h8 h11)
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dX) h7 (not_mem_push7 h11) h4)
      (pushRun_not_free (not_mem_vars_num _ dX) h1 h3 h5)))))
  have hNF0 : ∀ {a b c d e g : Term} {u : Nat}, 600 ≤ u → u ≤ 605 →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars → u ∉ e.vars → u ∉ g.vars →
      u ∉ (cbBody n lS r lE rE a b c d e g).freeVars := fun hu1 hu2 ha hb hc hd he hg =>
    hNFBody (hNotIn _ hu1 hu2).1 (hNotIn _ hu1 hu2).2.1 (hNotIn _ hu1 hu2).2.2.1 (hNotIn _ hu1 hu2).2.2.2.1 (hNotIn _ hu1 hu2).2.2.2.2 ha hb hc hd he hg
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  have h1_600 : 600 ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 810) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815))))))).freeVars :=
    nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))
  refine exE_below_eq 600 810 hEx
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))))) (tbv 600))
    (by simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide, show (814:Nat)≠810 by decide, show (815:Nat)≠810 by decide, ↓reduceIte,
          cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)), Term.subst, nf 810 _ hn (by omega), nf 810 _ hlS (by omega), nf 810 _ hr (by omega), nf 810 _ hlE (by omega), nf 810 _ hrE (by omega)]; rfl)
    (hFr 810 (Or.inr ⟨by omega, by omega⟩)) (hG 810 (Or.inr ⟨by omega, by omega⟩)) (hFr 600 (Or.inl ⟨by omega, by omega⟩)) h1_600 (hG 600 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h1_601 : ∀ u, 601 ≤ u → u ≤ 605 → u ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
  have h2_601 : 601 ∉ (Form.ex 812 (.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815)))))).freeVars :=
    nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
  refine exE_below_eq 601 811 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))))) (tbv 601))
    (by simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (814:Nat)≠811 by decide, show (815:Nat)≠811 by decide, show (600:Nat)≠811 by decide, ↓reduceIte,
          cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 _ hn (by omega), nf 811 _ hlS (by omega), nf 811 _ hr (by omega), nf 811 _ hlE (by omega), nf 811 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 811 _) (hFr 811 (Or.inr ⟨by omega, by omega⟩))) (hG 811 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h1_601 601 (by omega) (by omega)) (hFr 601 (Or.inl ⟨by omega, by omega⟩))) h2_601 (hG 601 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h2_602 : ∀ u, 602 ≤ u → u ≤ 605 → u ∉ (Form.ex 812 (.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 812) (.var 813) (.var 814) (.var 815)))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
  have h3_602 : 602 ∉ (Form.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 812) (.var 813) (.var 814) (.var 815))))).freeVars :=
    nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
  refine exE_below_eq 602 812 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))) (tbv 602))
    (by simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, show (815:Nat)≠812 by decide, show (600:Nat)≠812 by decide, show (601:Nat)≠812 by decide, ↓reduceIte,
          cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 _ hn (by omega), nf 812 _ hlS (by omega), nf 812 _ hr (by omega), nf 812 _ hlE (by omega), nf 812 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 812 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 812 _)) (hFr 812 (Or.inr ⟨by omega, by omega⟩)))) (hG 812 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h2_602 602 (by omega) (by omega)) (freshInCtx_cons (h1_601 602 (by omega) (by omega)) (hFr 602 (Or.inl ⟨by omega, by omega⟩)))) h3_602 (hG 602 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h3_603 : ∀ u, 603 ≤ u → u ≤ 605 → u ∉ (Form.ex 813 (.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 813) (.var 814) (.var 815))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
  have h4_603 : 603 ∉ (Form.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 813) (.var 814) (.var 815)))).freeVars :=
    nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
  refine exE_below_eq 603 813 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))) (tbv 603))
    (by simp only [Form.subst, show (814:Nat)≠813 by decide, show (815:Nat)≠813 by decide, show (600:Nat)≠813 by decide, show (601:Nat)≠813 by decide, show (602:Nat)≠813 by decide, ↓reduceIte,
          cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, nf 813 _ hn (by omega), nf 813 _ hlS (by omega), nf 813 _ hr (by omega), nf 813 _ hlE (by omega), nf 813 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 813 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 813 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 813 _))) (hFr 813 (Or.inr ⟨by omega, by omega⟩))))) (hG 813 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h3_603 603 (by omega) (by omega)) (freshInCtx_cons (h2_602 603 (by omega) (by omega)) (freshInCtx_cons (h1_601 603 (by omega) (by omega)) (hFr 603 (Or.inl ⟨by omega, by omega⟩))))) h4_603 (hG 603 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h4_604 : ∀ u, 604 ≤ u → u ≤ 605 → u ∉ (Form.ex 814 (.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 814) (.var 815)))).freeVars :=
    fun u h1 h2 => nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  have h5_604 : 604 ∉ (Form.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 814) (.var 815))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  refine exE_below_eq 604 814 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)) (tbv 604))
    (by simp only [Form.subst, show (815:Nat)≠814 by decide, show (600:Nat)≠814 by decide, show (601:Nat)≠814 by decide, show (602:Nat)≠814 by decide, show (603:Nat)≠814 by decide, ↓reduceIte,
          cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)), Term.subst, nf 814 _ hn (by omega), nf 814 _ hlS (by omega), nf 814 _ hr (by omega), nf 814 _ hlE (by omega), nf 814 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 814 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 814 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 814 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 814 _)))) (hFr 814 (Or.inr ⟨by omega, by omega⟩)))))) (hG 814 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h4_604 604 (by omega) (by omega)) (freshInCtx_cons (h3_603 604 (by omega) (by omega)) (freshInCtx_cons (h2_602 604 (by omega) (by omega)) (freshInCtx_cons (h1_601 604 (by omega) (by omega)) (hFr 604 (Or.inl ⟨by omega, by omega⟩)))))) h5_604 (hG 604 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h5_605 : 605 ∉ (Form.ex 815 (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 815))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  have h6_605 : 605 ∉ (cbBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 815)).freeVars :=
    hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
  refine exE_below_eq 605 815 assumeHead
    (safe_of_boundIn_below (hB0 _ _ _ _ _ _) (tbv 605))
    (by simp only [cbBody_subst _ _ _ _ _ _ _ _ _ _ _ 815 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (600:Nat)≠815 by decide, show (601:Nat)≠815 by decide, show (602:Nat)≠815 by decide, show (603:Nat)≠815 by decide, show (604:Nat)≠815 by decide,
          nf 815 _ hn (by omega), nf 815 _ hlS (by omega), nf 815 _ hr (by omega), nf 815 _ hlE (by omega), nf 815 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 815 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 815 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 815 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 815 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 815 _))))) (hFr 815 (Or.inr ⟨by omega, by omega⟩))))))) (hG 815 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons h5_605 (freshInCtx_cons (h4_604 605 (by omega) (by omega)) (freshInCtx_cons (h3_603 605 (by omega) (by omega)) (freshInCtx_cons (h2_602 605 (by omega) (by omega)) (freshInCtx_cons (h1_601 605 (by omega) (by omega)) (hFr 605 (Or.inl ⟨by omega, by omega⟩))))))) h6_605 (hG 605 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))) hCont

/-- Compare batch (`compare_batch6`): compares `n` copies of `dX` against `n` copies of `dO`,
    moving `n` `dX`s to the right and repainting the `n` `dO`s to `dX`. -/
theorem compare_batch6_pa {Γ : List Form} {n k u tailO r ro rk lStart rkn lEnd rEnd : Term}
    (hn : CleanBelow n) (hk : CleanBelow k) (hu : CleanBelow u) (htO : CleanBelow tailO) (hr : CleanBelow r)
    (hro : CleanBelow ro) (hrk : CleanBelow rk) (hlS : CleanBelow lStart)
    (hrkn : CleanBelow rkn) (hlE : CleanBelow lEnd) (hrE : CleanBelow rEnd)
    (hTr : Prov Γ guardTrace)
    (hRO : Prov Γ (PushRun (.num dO) n tailO ro))
    (hRK : Prov Γ (PushRun (.num dX) k ro rk))
    (hLS : Prov Γ (PushRun (.num dX) (.add n u) (push7 dP rk) lStart))
    (hRKN : Prov Γ (PushRun (.num dX) (.add k n) tailO rkn))
    (hLE : Prov Γ (PushRun (.num dX) u (push7 dP rkn) lEnd))
    (hRE : Prov Γ (PushRun (.num dX) n r rEnd)) :
    Prov Γ (AtReach false true true (.num qFETCH) lStart r (.num qFETCH) lEnd rEnd) := by
  let F (n' lS' r' lE' rE' : Term) : Form :=
    .imp (cbHyp n' lS' r' lE' rE') (AtReach false true true (.num qFETCH) lS' r' (.num qFETCH) lE' rE')
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (cbHyp_boundIn _ _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2
    · exact cbHyp_freeVars _ _ _ _ _ z h1
    · rcases atReach_freeVars hz h2 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, cbHyp_subst _ _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F n lStart r lEnd rEnd) := trace_nat_ind5 F hFS hFFV hFSub
    (by
      refine impI ?_
      let Δ0 := [cbHyp .zero (.var 701) (.var 702) (.var 703) (.var 704), guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 605) ∨ (810 ≤ u ∧ u ≤ 815) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (cbHyp_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (frTrace (by omega))
      have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 605) ∨ (810 ≤ u ∧ u ≤ 815) → u ∉ (AtReach false true true (.num qFETCH) (.var 701) (.var 702) (.num qFETCH) (.var 703) (.var 704)).freeVars := fun u hu =>
        atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine cbHyp_elim tb0 (tbv 701) (tbv 702) (tbv 703) (tbv 704)
        (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))) hG0
        (fun u h1 h2 => ⟨by simp [Term.vars], by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
        assumeHead ?_
      let Δ1 := cbBody .zero (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))) (hFr0 u (by omega))
      have hB : Prov Δ1 _ := assumeHead
      have hRO : Prov Δ1 (PushRun (.num dO) .zero (.var 602) (.var 603)) := andEL hB
      have hRK : Prov Δ1 (PushRun (.num dX) (.var 600) (.var 603) (.var 604)) := andEL (andER hB)
      have hLS : Prov Δ1 (PushRun (.num dX) (.add .zero (.var 601)) (push7 dP (.var 604)) (.var 701)) := andEL (andER (andER hB))
      have hRKN : Prov Δ1 (PushRun (.num dX) (.add (.var 600) .zero) (.var 602) (.var 605)) := andEL (andER (andER (andER hB)))
      have hLE : Prov Δ1 (PushRun (.num dX) (.var 601) (push7 dP (.var 605)) (.var 703)) := andEL (andER (andER (andER (andER hB))))
      have hRE : Prov Δ1 (PushRun (.num dX) .zero (.var 702) (.var 704)) := andER (andER (andER (andER (andER hB))))
      have eRo : Prov Δ1 (.eq (.var 603) (.var 602)) := pushRun_elim_zero (termBelow_num 800 dO) (tbv 602) (tbv 603) hRO
      have eRk : Prov Δ1 (.eq (.var 604) (.var 605)) :=
        pushRun_unique (termBelow_num 800 dX) (tbv 600) (tbv 602) (tbv 604) (tbv 605)
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 603) (to900v 604)
            (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 602) (to900v 604) (eqRefl _) (eqRefl _) eRo (eqRefl _) hRK)
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 600) tb0)) (to900v 602) (to900v 605)
            (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 602) (to900v 605) (eqRefl _) (addZero _) (eqRefl _) (eqRefl _) hRKN)
      have eL : Prov Δ1 (.eq (.var 701) (.var 703)) :=
        pushRun_unique (termBelow_num 800 dX) (tbv 601) (termBelow_push7 dP (tbv 605)) (tbv 701) (tbv 703)
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add tb0 (tbv 601))) (to900 (termBelow_push7 dP (tbv 604))) (to900v 701)
            (to900 (termBelow_num 800 dX)) (to900v 601) (to900 (termBelow_push7 dP (tbv 605))) (to900v 701) (eqRefl _) (zeroAdd _) (push7_congr dP eRk) (eqRefl _) hLS) hLE
      have eR : Prov Δ1 (.eq (.var 704) (.var 702)) := pushRun_elim_zero (termBelow_num 800 dX) (tbv 702) (tbv 704) hRE
      exact atReach_congr (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 701).1 (cbv 702).1
        (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 704).1
        (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) eL (eqSymm eR)
        (atReach_refl (hFr1 850 (Or.inr rfl)) (clean_num qFETCH) (cbv 701).1 (cbv 702).1))
    (by
      refine impI ?_
      let IH := Form.all 701 (.all 702 (.all 703 (.all 704 (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))))
      let Δ0 := [cbHyp (.succ (.var 700)) (.var 701) (.var 702) (.var 703) (.var 704), IH, guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 616) ∨ (810 ≤ u ∧ u ≤ 815) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (cbHyp_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hm with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                             rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))
      have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 616) ∨ (810 ≤ u ∧ u ≤ 815) → u ∉ (AtReach false true true (.num qFETCH) (.var 701) (.var 702) (.num qFETCH) (.var 703) (.var 704)).freeVars := fun u hu =>
        atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine cbHyp_elim (termBelow_succ (tbv 700)) (tbv 701) (tbv 702) (tbv 703) (tbv 704)
        (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inl h))))
        (fun u hu => hG0 u (by rcases hu with h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr h))
        (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
        assumeHead ?_
      -- `600=k, 601=u, 602=tO, 603=ro, 604=rk, 605=rkn`
      let Δ1 := cbBody (.succ (.var 700)) (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (610 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
        (hFr0 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inr h))))
      -- Unpack `610 = ro'`, `611 = lMid`, and allocate `612 = rk0`, `613 = D`, `614 = rkNext`, `615 = lNext`, `616 = rE'`
      have hEx610 : Prov Δ1 (.ex 610 (.and (.eq (.var 603) (push7 dO (.var 610))) (PushRun (.num dO) (.var 700) (.var 602) (.var 610)))) :=
        pushRun_elim_succ 610 (by decide) (termBelow_num 800 dO) (tbv 700) (tbv 602) (tbv 603)
          ⟨not_mem_vars_num 610 dO, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (andEL assumeHead)
      refine exE 610 (hFr1 610 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 610 (Or.inl ⟨by omega, by omega⟩)) hEx610 ?_
      let Δ2 := Form.and (.eq (.var 603) (push7 dO (.var 610))) (PushRun (.num dO) (.var 700) (.var 602) (.var 610)) :: Δ1
      have hLS_s : Prov Δ2 (PushRun (.num dX) (.succ (.add (.var 700) (.var 601))) (push7 dP (.var 604)) (.var 701)) :=
        pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (termBelow_succ (tbv 700)) (tbv 601))) (to900 (termBelow_push7 dP (tbv 604))) (to900v 701)
          (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (termBelow_add (tbv 700) (tbv 601)))) (to900 (termBelow_push7 dP (tbv 604))) (to900v 701)
          (eqRefl _) (succAdd _ _) (eqRefl _) (eqRefl _) (andEL (andER (andER (weakHead assumeHead))))
      have hEx611 : Prov Δ2 (.ex 611 (.and (.eq (.var 701) (push7 dX (.var 611))) (PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 604)) (.var 611)))) :=
        pushRun_elim_succ 611 (by decide) (termBelow_num 800 dX) (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 604)) (tbv 701)
          ⟨not_mem_vars_num 611 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars]), by simp [Term.vars]⟩ hLS_s
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (611 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr1 u (by omega))
      refine exE 611 (hFr2 611 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 611 (Or.inl ⟨by omega, by omega⟩)) hEx611 ?_
      let Δ3 := Form.and (.eq (.var 701) (push7 dX (.var 611))) (PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 604)) (.var 611)) :: Δ2
      have hFr3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (612 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ3 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFr2 u (by omega))
      refine exE 612 (hFr3 612 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 612 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 612 (by decide) (termBelow_num 800 dX) (tbv 600) tb0 ⟨not_mem_vars_num 612 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
      let Δ4 := PushRun (.num dX) (.var 600) .zero (.var 612) :: Δ3
      have hFr4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (613 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ4 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFr3 u (by omega))
      refine exE 613 (hFr4 613 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 613 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 613 (by decide) (termBelow_num 800 dX) (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 612))
          ⟨not_mem_vars_num 613 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ5 := PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 612)) (.var 613) :: Δ4
      have hFr5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (614 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ5 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr4 u (by omega))
      refine exE 614 (hFr5 614 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 614 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 614 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dX (tbv 610))
          ⟨not_mem_vars_num 614 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ6 := PushRun (.num dX) (.var 600) (push7 dX (.var 610)) (.var 614) :: Δ5
      have hFr6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (615 ≤ u ∧ u ≤ 616) ∨ u = 850 → FreshInCtx u Δ6 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr5 u (by omega))
      refine exE 615 (hFr6 615 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 615 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 615 (by decide) (termBelow_num 800 dX) (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 614))
          ⟨not_mem_vars_num 615 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ7 := PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 614)) (.var 615) :: Δ6
      have hFr7 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 616 ∨ u = 850 → FreshInCtx u Δ7 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr6 u (by omega))
      refine exE 616 (hFr7 616 (Or.inr (Or.inl rfl))) (hG0 616 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 616 (by decide) (termBelow_num 800 dX) (tbv 700) (termBelow_push7 dX (tbv 702))
          ⟨not_mem_vars_num 616 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ8 := PushRun (.num dX) (.var 700) (push7 dX (.var 702)) (.var 616) :: Δ7
      have hFr8 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ8 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr7 u (by omega))
      have f616 : Prov Δ8 (PushRun (.num dX) (.var 700) (push7 dX (.var 702)) (.var 616)) := assumeHead
      have f615 : Prov Δ8 (PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 614)) (.var 615)) := weakHead assumeHead
      have f614 : Prov Δ8 (PushRun (.num dX) (.var 600) (push7 dX (.var 610)) (.var 614)) := weakHead (weakHead assumeHead)
      have f613 : Prov Δ8 (PushRun (.num dX) (.add (.var 700) (.var 601)) (push7 dP (.var 612)) (.var 613)) := weakHead (weakHead (weakHead assumeHead))
      have f612 : Prov Δ8 (PushRun (.num dX) (.var 600) .zero (.var 612)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have f611 : Prov Δ8 _ := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have f610 : Prov Δ8 _ := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have fBody : Prov Δ8 _ := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have fIH : Prov Δ8 IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have fTr : Prov Δ8 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hD613 : Prov Δ8 (Data7 (.var 613)) :=
        pushRun_dX_data7 (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 612)) (tbv 613)
          (data7_cons_P (tbv 612) (pushRun_dX_data7 (tbv 600) tb0 (tbv 612) data7_nil f612)) f613
      have hRK_o : Prov Δ8 (PushRun (.num dX) (.var 600) (push7 dO (.var 610)) (.var 604)) :=
        pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 603) (to900v 604)
          (to900 (termBelow_num 800 dX)) (to900v 600) (to900 (termBelow_push7 dO (tbv 610))) (to900v 604)
          (eqRefl _) (eqRefl _) (andEL f610) (eqRefl _) (andEL (andER fBody))
      have hPushS : Prov Δ8 (Push7 (.var 613) (push7 dO (.var 610)) (.var 611)) :=
        push7_pushRun_left (termBelow_num 800 dX) (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 612)) (tbv 613)
          (termBelow_push7 dO (tbv 610)) (termBelow_push7 dP (tbv 604)) (tbv 611)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) f613
          (push7_cons_num (by decide) (by decide) (tbv 612) (termBelow_push7 dO (tbv 610)) (tbv 604)
            (push7_pushRun (termBelow_num 800 dX) (tbv 600) (tbv 612) (termBelow_push7 dO (tbv 610)) (tbv 604)
              (zero_lt_num (by decide)) (num_lt_radix (by decide)) f612 hRK_o)) (andER f611)
      have hPushE : Prov Δ8 (Push7 (.var 613) (push7 dX (.var 610)) (.var 615)) :=
        push7_pushRun_left (termBelow_num 800 dX) (termBelow_add (tbv 700) (tbv 601)) (termBelow_push7 dP (tbv 612)) (tbv 613)
          (termBelow_push7 dX (tbv 610)) (termBelow_push7 dP (tbv 614)) (tbv 615)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) f613
          (push7_cons_num (by decide) (by decide) (tbv 612) (termBelow_push7 dX (tbv 610)) (tbv 614)
            (push7_pushRun (termBelow_num 800 dX) (tbv 600) (tbv 612) (termBelow_push7 dX (tbv 610)) (tbv 614)
              (zero_lt_num (by decide)) (num_lt_radix (by decide)) f612 f614)) f615
      have hEqRE : Prov Δ8 (.eq (.var 616) (.var 704)) :=
        pushRun_unique (termBelow_num 800 dX) (termBelow_succ (tbv 700)) (tbv 702) (tbv 616) (tbv 704)
          (pushRun_snoc (termBelow_num 800 dX) (tbv 700) (tbv 702) (tbv 616) f616) (andER (andER (andER (andER (andER fBody)))))
      have s1 := atReach_L_to_R_push7 (d := dX) (by decide) (hFr8 850 (Or.inr rfl)) (hFr8 35 (Or.inl ⟨by omega, by omega⟩))
        (hFr8 36 (Or.inl ⟨by omega, by omega⟩)) (hFr8 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 611).1 (cbv 702).1
      have s2 := low6_qFX_stop_pa (stop := dO) (emitted := dX) (by decide) arm_3_O
        (cbv 613) (cbv 610) (cbv 702) (cbv 611) (cbv 615) fTr hD613 hPushS hPushE
      have hIH_inst : Prov Δ8 (F (.var 700) (.var 615) (push7 dX (.var 702)) (.var 703) (.var 616)) :=
        inst_all4_clean (fun b c d e => F (.var 700) b c d e) (fun _ _ _ _ => hFS _ _ _ _ _)
          (fun _ _ _ _ z hz h => by rcases hFFV _ _ _ _ _ z hz h with h' | h' | h' | h' | h'
                                    · simp [Term.vars] at h'; exact Or.inr (Or.inr (Or.inr (Or.inr h')))
                                    · exact Or.inl h'
                                    · exact Or.inr (Or.inl h')
                                    · exact Or.inr (Or.inr (Or.inl h'))
                                    · exact Or.inr (Or.inr (Or.inr (Or.inl h'))))
          (fun b c d e v hv s => by rw [hFSub (.var 700) b c d e v (by omega)]; simp [Term.subst, show (700:Nat)≠v by omega])
          (cbv 615) (cb_push7 dX (cbv 702)) (cbv 703) (cbv 616) fIH
      have hRKN' : Prov Δ8 (PushRun (.num dX) (.add (.succ (.var 600)) (.var 700)) (.var 602) (.var 605)) :=
        pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 600) (termBelow_succ (tbv 700)))) (to900v 602) (to900v 605)
          (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (termBelow_succ (tbv 600)) (tbv 700))) (to900v 602) (to900v 605)
          (eqRefl _) (eqTrans (addSucc _ _) (eqSymm (succAdd _ _))) (eqRefl _) (eqRefl _) (andEL (andER (andER (andER fBody))))
      have hNextHyp : Prov Δ8 (cbHyp (.var 700) (.var 615) (push7 dX (.var 702)) (.var 703) (.var 616)) :=
        cbHyp_intro (tbv 700) (tbv 615) (termBelow_push7 dX (tbv 702)) (tbv 703) (tbv 616)
          (termBelow_succ (tbv 600)) (tbv 601) (tbv 602) (tbv 610) (tbv 614) (tbv 605)
          (andI (andER f610) (andI (pushRun_snoc (termBelow_num 800 dX) (tbv 600) (tbv 610) (tbv 614) f614)
            (andI f615 (andI hRKN' (andI (andEL (andER (andER (andER (andER fBody))))) f616)))))
      have s3 := impE hIH_inst hNextHyp
      have c12 := atReach_trans (hFr8 850 (Or.inr rfl)) (hFr8 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dX (cbv 611)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 611) (termBelow_push7 dX (tbv 702))
        (termBelow_num 800 qFETCH) (tbv 615) (termBelow_push7 dX (tbv 702)) s1 s2
      have c13 := atReach_trans (hFr8 850 (Or.inr rfl)) (hFr8 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dX (cbv 611)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 615) (termBelow_push7 dX (tbv 702))
        (termBelow_num 800 qFETCH) (tbv 703) (tbv 616) c12 s3
      exact atReach_congr (hFr8 850 (Or.inr rfl)) (hFr8 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cb_push7 dX (cbv 611)).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 616).1
        (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 704).1
        (eqRefl _) (eqSymm (andEL f611)) (eqRefl _) (eqRefl _) (eqRefl _) hEqRE
        (atReach_weaken_safe (hFr8 850 (Or.inr rfl)) (clean_num qFETCH) (cb_push7 dX (cbv 611)).1 (cbv 702).1 (hFr8 37 (Or.inl ⟨by omega, by omega⟩)) c13))
    hn hlS hr hlE hrE hTr
  exact impE hAll (cbHyp_intro hn.2 hlS.2 hr.2 hlE.2 hrE.2 hk.2 hu.2 htO.2 hro.2 hrk.2 hrkn.2
    (andI hRO (andI hRK (andI hLS (andI hRKN (andI hLE hRE))))))

private def paidBody (n lS r lE rE q pad q1 q2 bn : Term) : Form :=
  .and (Data7 q)
  (.and (.neg (.eq q .zero))
  (.and (PushRun (.num dB) n pad bn)
  (.and (Push7 q bn lS)
  (.and (Paid7 n q q1 q2)
  (.and (Push7 q1 pad lE)
        (Push7 q2 r rE))))))

private def paidHyp (n lS r lE rE : Term) : Form :=
  .ex 810 (.ex 811 (.ex 812 (.ex 813 (.ex 814
    (paidBody n lS r lE rE (.var 810) (.var 811) (.var 812) (.var 813) (.var 814))))))

private theorem paidBody_boundIn (n lS r lE rE q pad q1 q2 bn : Term) :
    AllBoundIn 800 906 (paidBody n lS r lE rE q pad q1 q2 bn) :=
  allBoundIn_and (data7_boundIn _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _))
  (allBoundIn_and (pushRun_boundIn _ _ _ _) (allBoundIn_and (push7_boundIn _ _ _)
  (allBoundIn_and (paid7_boundIn _ _ _ _) (allBoundIn_and (push7_boundIn _ _ _) (push7_boundIn _ _ _))))))

private theorem paidHyp_boundIn (n lS r lE rE : Term) : AllBoundIn 800 906 (paidHyp n lS r lE rE) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (paidBody_boundIn _ _ _ _ _ _ _ _ _ _)))))

private theorem paidBody_subst (n lS r lE rE q pad q1 q2 bn : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (paidBody n lS r lE rE q pad q1 q2 bn).subst v s =
      paidBody (n.subst v s) (lS.subst v s) (r.subst v s) (lE.subst v s) (rE.subst v s)
        (q.subst v s) (pad.subst v s) (q1.subst v s) (q2.subst v s) (bn.subst v s) := by
  simp only [paidBody, Form.and, Form.subst, data7_subst _ v hv, pushRun_subst _ _ _ _ v hv,
    push7_subst_form _ _ _ v hv, paid7_subst _ _ _ _ v hv, term_subst_num, Term.subst]

private theorem paidHyp_subst (n lS r lE rE : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (paidHyp n lS r lE rE).subst v s = paidHyp (n.subst v s) (lS.subst v s) (r.subst v s) (lE.subst v s) (rE.subst v s) := by
  simp only [paidHyp, Form.ex, Form.subst, show (810:Nat)≠v by omega, show (811:Nat)≠v by omega,
    show (812:Nat)≠v by omega, show (813:Nat)≠v by omega, show (814:Nat)≠v by omega, ↓reduceIte,
    paidBody_subst _ _ _ _ _ _ _ _ _ _ v (by omega), Term.subst]

private theorem paidHyp_freeVars (n lS r lE rE : Term) (z : Nat) (h : z ∈ (paidHyp n lS r lE rE).freeVars) :
    z ∈ n.vars ∨ z ∈ lS.vars ∨ z ∈ r.vars ∨ z ∈ lE.vars ∨ z ∈ rE.vars := by
  simp only [paidHyp, paidBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
  · have := data7_freeVars _ z h1; simp [Term.vars] at this; omega
  · rcases h2 with h' | h'; simp [Term.vars] at h'; omega; simp [Term.vars] at h'
  · rcases pushRun_freeVars _ _ _ _ z h3 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dB h')
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ z h4 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inl h')
  · rcases paid7_freeVars _ _ _ _ z h5 with h' | h' | h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ z h6 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases push7_freeVars _ _ _ z h7 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

private theorem paidHyp_not_free {n lS r lE rE : Term} {z : Nat}
    (h1 : z ∉ n.vars) (h2 : z ∉ lS.vars) (h3 : z ∉ r.vars) (h4 : z ∉ lE.vars) (h5 : z ∉ rE.vars) :
    z ∉ (paidHyp n lS r lE rE).freeVars := fun hm => by
  rcases paidHyp_freeVars n lS r lE rE z hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

private theorem paidHyp_intro {Γ : List Form} {n lS r lE rE q pad q1 q2 bn : Term}
    (hn : TermBelow 800 n) (hlS : TermBelow 800 lS) (hr : TermBelow 800 r) (hlE : TermBelow 800 lE) (hrE : TermBelow 800 rE)
    (hq : TermBelow 800 q) (hpad : TermBelow 800 pad) (hq1 : TermBelow 800 q1) (hq2 : TermBelow 800 q2) (hbn : TermBelow 800 bn)
    (h : Prov Γ (paidBody n lS r lE rE q pad q1 q2 bn)) : Prov Γ (paidHyp n lS r lE rE) := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  refine exI_below 810 q _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (paidBody_boundIn _ _ _ _ _ _ _ _ _ _))))) hq ?_
  simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide,
    show (814:Nat)≠810 by decide, ↓reduceIte, paidBody_subst _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)),
    Term.subst, nf 810 q hn (by omega), nf 810 q hlS (by omega), nf 810 q hr (by omega), nf 810 q hlE (by omega), nf 810 q hrE (by omega)]
  refine exI_below 811 pad _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (paidBody_boundIn _ _ _ _ _ _ _ _ _ _)))) hpad ?_
  simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (814:Nat)≠811 by decide, ↓reduceIte,
    paidBody_subst _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 pad hn (by omega), nf 811 pad hlS (by omega),
    nf 811 pad hr (by omega), nf 811 pad hlE (by omega), nf 811 pad hrE (by omega), nf 811 pad hq (by omega)]
  refine exI_below 812 q1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (paidBody_boundIn _ _ _ _ _ _ _ _ _ _))) hq1 ?_
  simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, ↓reduceIte,
    paidBody_subst _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 q1 hn (by omega), nf 812 q1 hlS (by omega),
    nf 812 q1 hr (by omega), nf 812 q1 hlE (by omega), nf 812 q1 hrE (by omega), nf 812 q1 hq (by omega), nf 812 q1 hpad (by omega)]
  refine exI_below 813 q2 _ (allBoundIn_ex (by omega) (by omega) (paidBody_boundIn _ _ _ _ _ _ _ _ _ _)) hq2 ?_
  simp only [Form.subst, show (814:Nat)≠813 by decide, ↓reduceIte, paidBody_subst _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)),
    Term.subst, nf 813 q2 hn (by omega), nf 813 q2 hlS (by omega), nf 813 q2 hr (by omega), nf 813 q2 hlE (by omega), nf 813 q2 hrE (by omega),
    nf 813 q2 hq (by omega), nf 813 q2 hpad (by omega), nf 813 q2 hq1 (by omega)]
  refine exI_below 814 bn _ (paidBody_boundIn _ _ _ _ _ _ _ _ _ _) hbn ?_
  simpa only [paidBody_subst _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    nf 814 bn hn (by omega), nf 814 bn hlS (by omega), nf 814 bn hr (by omega), nf 814 bn hlE (by omega), nf 814 bn hrE (by omega),
    nf 814 bn hq (by omega), nf 814 bn hpad (by omega), nf 814 bn hq1 (by omega), nf 814 bn hq2 (by omega)] using h

private theorem paidHyp_elim {Γ : List Form} {n lS r lE rE : Term} {G : Form}
    (hn : TermBelow 800 n) (hlS : TermBelow 800 lS) (hr : TermBelow 800 r) (hlE : TermBelow 800 lE) (hrE : TermBelow 800 rE)
    (hFr : ∀ u, (600 ≤ u ∧ u ≤ 604) ∨ (810 ≤ u ∧ u ≤ 814) → FreshInCtx u Γ)
    (hG : ∀ u, (600 ≤ u ∧ u ≤ 604) ∨ (810 ≤ u ∧ u ≤ 814) → u ∉ G.freeVars)
    (hNotIn : ∀ u, 600 ≤ u → u ≤ 604 → u ∉ n.vars ∧ u ∉ lS.vars ∧ u ∉ r.vars ∧ u ∉ lE.vars ∧ u ∉ rE.vars)
    (hEx : Prov Γ (paidHyp n lS r lE rE))
    (hCont : Prov (paidBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) :: Γ) G) :
    Prov Γ G := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  have hB0 : ∀ a b c d e, AllBoundIn 800 906 (paidBody n lS r lE rE a b c d e) := fun _ _ _ _ _ => paidBody_boundIn _ _ _ _ _ _ _ _ _ _
  have hNFBody : ∀ {a b c d e : Term} {u : Nat}, u ∉ n.vars → u ∉ lS.vars → u ∉ r.vars → u ∉ lE.vars → u ∉ rE.vars →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars → u ∉ e.vars →
      u ∉ (paidBody n lS r lE rE a b c d e).freeVars := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    not_mem_freeVars_and (data7_not_free h6)
    (not_mem_freeVars_and (not_mem_freeVars_neg (not_mem_freeVars_eq_pair h6 (by simp [Term.vars])))
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dB) h1 h7 h10)
    (not_mem_freeVars_and (push7_not_free h6 h10 h2)
    (not_mem_freeVars_and (paid7_not_free h1 h6 h8 h9)
    (not_mem_freeVars_and (push7_not_free h8 h7 h4) (push7_not_free h9 h3 h5))))))
  have hNF0 : ∀ {a b c d e : Term} {u : Nat}, 600 ≤ u → u ≤ 604 →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars → u ∉ e.vars →
      u ∉ (paidBody n lS r lE rE a b c d e).freeVars := fun hu1 hu2 ha hb hc hd he =>
    hNFBody (hNotIn _ hu1 hu2).1 (hNotIn _ hu1 hu2).2.1 (hNotIn _ hu1 hu2).2.2.1 (hNotIn _ hu1 hu2).2.2.2.1 (hNotIn _ hu1 hu2).2.2.2.2 ha hb hc hd he
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  have h1_600 : 600 ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 810) (.var 811) (.var 812) (.var 813) (.var 814)))))).freeVars :=
    nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
  refine exE_below_eq 600 810 hEx
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _))))) (tbv 600))
    (by simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide, show (814:Nat)≠810 by decide, ↓reduceIte,
          paidBody_subst _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)), Term.subst, nf 810 _ hn (by omega), nf 810 _ hlS (by omega), nf 810 _ hr (by omega), nf 810 _ hlE (by omega), nf 810 _ hrE (by omega)]; rfl)
    (hFr 810 (Or.inr ⟨by omega, by omega⟩)) (hG 810 (Or.inr ⟨by omega, by omega⟩)) (hFr 600 (Or.inl ⟨by omega, by omega⟩)) h1_600 (hG 600 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h1_601 : ∀ u, 601 ≤ u → u ≤ 604 → u ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 600) (.var 811) (.var 812) (.var 813) (.var 814)))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
  have h2_601 : 601 ∉ (Form.ex 812 (.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 600) (.var 811) (.var 812) (.var 813) (.var 814))))).freeVars :=
    nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
  refine exE_below_eq 601 811 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _)))) (tbv 601))
    (by simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (814:Nat)≠811 by decide, show (600:Nat)≠811 by decide, ↓reduceIte,
          paidBody_subst _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 _ hn (by omega), nf 811 _ hlS (by omega), nf 811 _ hr (by omega), nf 811 _ hlE (by omega), nf 811 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 811 _) (hFr 811 (Or.inr ⟨by omega, by omega⟩))) (hG 811 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h1_601 601 (by omega) (by omega)) (hFr 601 (Or.inl ⟨by omega, by omega⟩))) h2_601 (hG 601 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h2_602 : ∀ u, 602 ≤ u → u ≤ 604 → u ∉ (Form.ex 812 (.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 600) (.var 601) (.var 812) (.var 813) (.var 814))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
  have h3_602 : 602 ∉ (Form.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 600) (.var 601) (.var 812) (.var 813) (.var 814)))).freeVars :=
    nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
  refine exE_below_eq 602 812 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _))) (tbv 602))
    (by simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, show (600:Nat)≠812 by decide, show (601:Nat)≠812 by decide, ↓reduceIte,
          paidBody_subst _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 _ hn (by omega), nf 812 _ hlS (by omega), nf 812 _ hr (by omega), nf 812 _ hlE (by omega), nf 812 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 812 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 812 _)) (hFr 812 (Or.inr ⟨by omega, by omega⟩)))) (hG 812 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h2_602 602 (by omega) (by omega)) (freshInCtx_cons (h1_601 602 (by omega) (by omega)) (hFr 602 (Or.inl ⟨by omega, by omega⟩)))) h3_602 (hG 602 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h3_603 : ∀ u, 603 ≤ u → u ≤ 604 → u ∉ (Form.ex 813 (.ex 814 (paidBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 813) (.var 814)))).freeVars :=
    fun u h1 h2 => nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  have h4_603 : 603 ∉ (Form.ex 814 (paidBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 813) (.var 814))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  refine exE_below_eq 603 813 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _)) (tbv 603))
    (by simp only [Form.subst, show (814:Nat)≠813 by decide, show (600:Nat)≠813 by decide, show (601:Nat)≠813 by decide, show (602:Nat)≠813 by decide, ↓reduceIte,
          paidBody_subst _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, nf 813 _ hn (by omega), nf 813 _ hlS (by omega), nf 813 _ hr (by omega), nf 813 _ hlE (by omega), nf 813 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 813 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 813 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 813 _))) (hFr 813 (Or.inr ⟨by omega, by omega⟩))))) (hG 813 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h3_603 603 (by omega) (by omega)) (freshInCtx_cons (h2_602 603 (by omega) (by omega)) (freshInCtx_cons (h1_601 603 (by omega) (by omega)) (hFr 603 (Or.inl ⟨by omega, by omega⟩))))) h4_603 (hG 603 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h4_604 : 604 ∉ (Form.ex 814 (paidBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 814))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  have h5_604 : 604 ∉ (paidBody n lS r lE rE (.var 600) (.var 601) (.var 602) (.var 603) (.var 814)).freeVars :=
    hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
  refine exE_below_eq 604 814 assumeHead
    (safe_of_boundIn_below (hB0 _ _ _ _ _) (tbv 604))
    (by simp only [paidBody_subst _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (600:Nat)≠814 by decide, show (601:Nat)≠814 by decide, show (602:Nat)≠814 by decide, show (603:Nat)≠814 by decide,
          nf 814 _ hn (by omega), nf 814 _ hlS (by omega), nf 814 _ hr (by omega), nf 814 _ hlE (by omega), nf 814 _ hrE (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 814 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 814 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 814 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 814 _)))) (hFr 814 (Or.inr ⟨by omega, by omega⟩)))))) (hG 814 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons h4_604 (freshInCtx_cons (h3_603 604 (by omega) (by omega)) (freshInCtx_cons (h2_602 604 (by omega) (by omega)) (freshInCtx_cons (h1_601 604 (by omega) (by omega)) (hFr 604 (Or.inl ⟨by omega, by omega⟩)))))) h5_604 (hG 604 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))) hCont

/-- Paid rotation flight (`paid_path6`): rotates a nonempty `Data7` queue `q` against `n` `dB` cells,
    emitting `q2` onto `r` and leaving `q1 ++ pad` on the left where `Paid7 n q q1 q2`. -/
theorem paid_path6_pa {Γ : List Form} {n q pad r q1 q2 bn lStart lEnd rEnd : Term}
    (hn : CleanBelow n) (hq : CleanBelow q) (hpad : CleanBelow pad) (hr : CleanBelow r)
    (hq1 : CleanBelow q1) (hq2 : CleanBelow q2) (hbn : CleanBelow bn)
    (hlS : CleanBelow lStart) (hlE : CleanBelow lEnd) (hrE : CleanBelow rEnd)
    (hTr : Prov Γ guardTrace)
    (hDq : Prov Γ (Data7 q)) (hNe : Prov Γ (.neg (.eq q .zero)))
    (hBn : Prov Γ (PushRun (.num dB) n pad bn)) (hLS : Prov Γ (Push7 q bn lStart))
    (hPaid : Prov Γ (Paid7 n q q1 q2)) (hLE : Prov Γ (Push7 q1 pad lEnd)) (hRE : Prov Γ (Push7 q2 r rEnd)) :
    Prov Γ (AtReach false true true (.num qFETCH) lStart r (.num qFETCH) lEnd rEnd) := by
  let F (n' lS' r' lE' rE' : Term) : Form :=
    .imp (paidHyp n' lS' r' lE' rE') (AtReach false true true (.num qFETCH) lS' r' (.num qFETCH) lE' rE')
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (paidHyp_boundIn _ _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2
    · exact paidHyp_freeVars _ _ _ _ _ z h1
    · rcases atReach_freeVars hz h2 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, paidHyp_subst _ _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num]
  have hAll : Prov Γ (F n lStart r lEnd rEnd) := trace_nat_ind5 F hFS hFFV hFSub
    (by
      refine impI ?_
      let Δ0 := [paidHyp .zero (.var 701) (.var 702) (.var 703) (.var 704), guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 604) ∨ (810 ≤ u ∧ u ≤ 814) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (paidHyp_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (frTrace (by omega))
      have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 604) ∨ (810 ≤ u ∧ u ≤ 814) → u ∉ (AtReach false true true (.num qFETCH) (.var 701) (.var 702) (.num qFETCH) (.var 703) (.var 704)).freeVars := fun u hu =>
        atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine paidHyp_elim tb0 (tbv 701) (tbv 702) (tbv 703) (tbv 704)
        (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))) hG0
        (fun u h1 h2 => ⟨by simp [Term.vars], by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
        assumeHead ?_
      let Δ1 := paidBody .zero (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (data7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dB) (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))) (hFr0 u (by omega))
      have hB : Prov Δ1 _ := assumeHead
      have hNzQ : Prov Δ1 (Nz7 (.var 600)) := data7_to_nz7 (tbv 600) (andEL hB)
      have eBn : Prov Δ1 (.eq (.var 604) (.var 601)) := pushRun_elim_zero (termBelow_num 800 dB) (tbv 601) (tbv 604) (andEL (andER (andER hB)))
      have hP0 : Prov Δ1 (.and (.eq (.var 602) (.var 600)) (.eq (.var 603) .zero)) :=
        paid7_elim_zero (tbv 600) (tbv 602) (tbv 603) (andEL (andER (andER (andER (andER hB)))))
      have eL : Prov Δ1 (.eq (.var 701) (.var 703)) :=
        push7_unique (tbv 600) (tbv 601) (tbv 701) (tbv 703) hNzQ
          (push7_form_congr (to900v 600) (to900v 604) (to900v 701) (to900v 600) (to900v 601) (to900v 701) (eqRefl _) eBn (eqRefl _) (andEL (andER (andER (andER hB)))))
          (push7_form_congr (to900v 602) (to900v 601) (to900v 703) (to900v 600) (to900v 601) (to900v 703) (andEL hP0) (eqRefl _) (eqRefl _) (andEL (andER (andER (andER (andER (andER hB)))))))
      have eR : Prov Δ1 (.eq (.var 704) (.var 702)) :=
        push7_elim_nil (tbv 702) (tbv 704)
          (push7_form_congr (to900v 603) (to900v 702) (to900v 704) (to900 tb0) (to900v 702) (to900v 704) (andER hP0) (eqRefl _) (eqRefl _) (andER (andER (andER (andER (andER (andER hB)))))))
      exact atReach_congr (hFr1 850 (Or.inr rfl)) (hFr1 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 701).1 (cbv 702).1
        (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 704).1
        (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) eL (eqSymm eR)
        (atReach_refl (hFr1 850 (Or.inr rfl)) (clean_num qFETCH) (cbv 701).1 (cbv 702).1))
    (by
      refine impI ?_
      let IH := Form.all 701 (.all 702 (.all 703 (.all 704 (F (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))))
      let Δ0 := [paidHyp (.succ (.var 700)) (.var 701) (.var 702) (.var 703) (.var 704), IH, guardTrace]
      have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 610) ∨ (810 ≤ u ∧ u ≤ 814) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
        freshInCtx_cons (paidHyp_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp only [IH, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
                             rcases hm with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                             rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))
      have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 610) ∨ (810 ≤ u ∧ u ≤ 814) → u ∉ (AtReach false true true (.num qFETCH) (.var 701) (.var 702) (.num qFETCH) (.var 703) (.var 704)).freeVars := fun u hu =>
        atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine paidHyp_elim (termBelow_succ (tbv 700)) (tbv 701) (tbv 702) (tbv 703) (tbv 704)
        (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inl h))))
        (fun u hu => hG0 u (by rcases hu with h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr h))
        (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
        assumeHead ?_
      -- `600=q, 601=pad, 602=q1, 603=q2, 604=bn`
      let Δ1 := paidBody (.succ (.var 700)) (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (605 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (data7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (not_mem_freeVars_neg (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dB) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
        (hFr0 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inr h))))
      -- Unpack `606 = bn'` (`bn = push7 dB 606`)
      have hEx606 : Prov Δ1 (.ex 606 (.and (.eq (.var 604) (push7 dB (.var 606))) (PushRun (.num dB) (.var 700) (.var 601) (.var 606)))) :=
        pushRun_elim_succ 606 (by decide) (termBelow_num 800 dB) (tbv 700) (tbv 601) (tbv 604)
          ⟨not_mem_vars_num 606 dB, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (andEL (andER (andER assumeHead)))
      refine exE 606 (hFr1 606 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 606 (Or.inl ⟨by omega, by omega⟩)) hEx606 ?_
      let Δ2 := Form.and (.eq (.var 604) (push7 dB (.var 606))) (PushRun (.num dB) (.var 700) (.var 601) (.var 606)) :: Δ1
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 605 ∨ (607 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (pushRun_not_free (not_mem_vars_num u dB) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (hFr1 u (by rcases hu with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
      -- Helper handling both `d = dX` and `d = dP`!
      have hDig : ∀ (d : Nat) (h1 : 0 < d) (h2 : d < 7)
          (hStep : ∀ {Δ : List Form}, Prov Δ guardTrace → Prov Δ (Data7 (.var 605)) →
            Prov Δ (Push7 (.var 605) (push7 dB (.var 606)) (.var 607)) →
            Prov Δ (Push7 (.var 605) (push7 d (.var 606)) (.var 610)) →
            Prov Δ (AtReach true false true (.num qFETCH) (.var 607) (push7 d (.var 702)) (.num qFETCH) (.var 610) (push7 d (.var 702))))
          (hD1 : ∀ {Δ : List Form}, Prov Δ (Data7 (push7 d .zero))),
          Prov (.and (.eq (.var 600) (push7 d (.var 605))) (Data7 (.var 605)) :: Δ2)
            (AtReach false true true (.num qFETCH) (.var 701) (.var 702) (.num qFETCH) (.var 703) (.var 704)) := fun d h1 h2 hStep hD1 => by
        let Δd := Form.and (.eq (.var 600) (push7 d (.var 605))) (Data7 (.var 605)) :: Δ2
        have hFrD : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (607 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δd := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
            (data7_not_free (by simp [Term.vars]; omega))) (hFr2 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))))
        have fB : Prov Δd _ := weakHead (weakHead assumeHead)
        have hP701 : Prov Δd (Push7 (push7 d (.var 605)) (push7 dB (.var 606)) (.var 701)) :=
          push7_form_congr (to900v 600) (to900v 604) (to900v 701) (to900 (termBelow_push7 d (tbv 605))) (to900 (termBelow_push7 dB (tbv 606))) (to900v 701)
            (andEL assumeHead) (andEL (weakHead assumeHead)) (eqRefl _) (andEL (andER (andER (andER fB))))
        have hEx607 : Prov Δd (.ex 607 (.and (.eq (.var 701) (push7 d (.var 607))) (Push7 (.var 605) (push7 dB (.var 606)) (.var 607)))) :=
          push7_elim_cons 607 (by decide) (termBelow_num 800 d) (tbv 605) (termBelow_push7 dB (tbv 606)) (tbv 701)
            ⟨not_mem_vars_num 607 d, by simp [Term.vars], not_mem_push7 (by simp [Term.vars]), by simp [Term.vars]⟩
            (zero_lt_num h1) (num_lt_radix h2) hP701
        refine exE 607 (hFrD 607 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 607 (Or.inl ⟨by omega, by omega⟩)) hEx607 ?_
        let Δd1 := Form.and (.eq (.var 701) (push7 d (.var 607))) (Push7 (.var 605) (push7 dB (.var 606)) (.var 607)) :: Δd
        have hFrD1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (608 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δd1 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
            (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFrD u (by omega))
        have hPaidC : Prov Δd1 (Paid7 (.succ (.var 700)) (push7 d (.var 605)) (.var 602) (.var 603)) :=
          paid7_congr (to900 (termBelow_succ (tbv 700))) (to900v 600) (to900v 602) (to900v 603)
            (to900 (termBelow_succ (tbv 700))) (to900 (termBelow_push7 d (tbv 605))) (to900v 602) (to900v 603)
            (eqRefl _) (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (andEL (andER (andER (andER (andER (weakHead fB))))))
        have hEx608 : Prov Δd1 (.ex 608 (.ex 609 (.and (Push7 (.var 605) (push7 d .zero) (.var 608))
            (.and (Paid7 (.var 700) (.var 608) (.var 602) (.var 609)) (Push7 (.var 609) (push7 d .zero) (.var 603)))))) :=
          paid7_elim_succ_cons 608 609 (by decide) (by decide) (by decide)
            (tbv 700) (termBelow_num 800 d) (tbv 605) (tbv 602) (tbv 603)
            ⟨by simp [Term.vars], not_mem_vars_num 608 d, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            ⟨by simp [Term.vars], not_mem_vars_num 609 d, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
            (zero_lt_num h1) (num_lt_radix h2) (data7_to_nz7 (tbv 605) (andER (weakHead assumeHead))) hPaidC
        refine exE2 608 609 (hFrD1 608 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFrD1 609 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (hG0 608 (Or.inl ⟨by omega, by omega⟩)) (hG0 609 (Or.inl ⟨by omega, by omega⟩)) hEx608 ?_
        let Δd2 := Form.and (Push7 (.var 605) (push7 d .zero) (.var 608))
          (.and (Paid7 (.var 700) (.var 608) (.var 602) (.var 609)) (Push7 (.var 609) (push7 d .zero) (.var 603))) :: Δd1
        have hFrD2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 610 ∨ u = 850 → FreshInCtx u Δd2 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))))
            (hFrD1 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
        refine exE 610 (hFrD2 610 (Or.inr (Or.inl rfl))) (hG0 610 (Or.inl ⟨by omega, by omega⟩))
          (push7_total 610 (by decide) (tbv 605) (termBelow_push7 d (tbv 606)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
            (data7_to_nz7 (tbv 605) (andER (weakHead (weakHead assumeHead))))) ?_
        let Δd3 := Push7 (.var 605) (push7 d (.var 606)) (.var 610) :: Δd2
        have hFrD3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δd3 := fun u hu =>
          freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrD2 u (by omega))
        have f610 : Prov Δd3 (Push7 (.var 605) (push7 d (.var 606)) (.var 610)) := assumeHead
        have f608 : Prov Δd3 _ := weakHead assumeHead
        have f607 : Prov Δd3 _ := weakHead (weakHead assumeHead)
        have f605 : Prov Δd3 _ := weakHead (weakHead (weakHead assumeHead))
        have f606 : Prov Δd3 _ := weakHead (weakHead (weakHead (weakHead assumeHead)))
        have fB3 : Prov Δd3 _ := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have fIH3 : Prov Δd3 IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have fTr3 : Prov Δd3 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have hD605 : Prov Δd3 (Data7 (.var 605)) := andER f605
        have hNz605 : Prov Δd3 (Nz7 (.var 605)) := data7_to_nz7 (tbv 605) hD605
        have hD608 : Prov Δd3 (Data7 (.var 608)) := push7_data7 (tbv 605) (termBelow_push7 d tb0) (tbv 608) hD605 hD1 (andEL f608)
        have hNe608 : Prov Δd3 (.neg (.eq (.var 608) .zero)) :=
          push7_ne_zero_right (tbv 605) (termBelow_push7 d tb0) (tbv 608) hNz605 (push7T_ne_zero (zero_lt_num h1)) (andEL f608)
        have hNz609 : Prov Δd3 (Nz7 (.var 609)) :=
          andER (paid7_nz7 (tbv 700) (tbv 608) (tbv 602) (tbv 609) (data7_to_nz7 (tbv 608) hD608) (andEL (andER f608)))
        have hP608_610 : Prov Δd3 (Push7 (.var 608) (.var 606) (.var 610)) :=
          push7_assoc (tbv 605) (termBelow_push7 d tb0) (tbv 606) (tbv 608) (termBelow_push7 d (tbv 606)) (tbv 610)
            hNz605 (andEL f608) (push7_cons_num h1 h2 tb0 (tbv 606) (tbv 606) (push7_nil (tbv 606))) f610
        have hP609_704 : Prov Δd3 (Push7 (.var 609) (push7 d (.var 702)) (.var 704)) :=
          push7_assoc_rev (tbv 609) (termBelow_push7 d tb0) (tbv 702) (tbv 603) (termBelow_push7 d (tbv 702)) (tbv 704)
            hNz609 (nz7_cons (termBelow_num 800 d) tb0 (zero_lt_num h1) (num_lt_radix h2) nz7_nil)
            (andER (andER f608)) (push7_cons_num h1 h2 tb0 (tbv 702) (tbv 702) (push7_nil (tbv 702)))
            (andER (andER (andER (andER (andER (andER fB3))))))
        have s1 := atReach_L_to_R_push7 h2 (hFrD3 850 (Or.inr rfl)) (hFrD3 35 (Or.inl ⟨by omega, by omega⟩))
          (hFrD3 36 (Or.inl ⟨by omega, by omega⟩)) (hFrD3 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 607).1 (cbv 702).1
        have s2 := hStep fTr3 hD605 (andER f607) f610
        have hIH_inst : Prov Δd3 (F (.var 700) (.var 610) (push7 d (.var 702)) (.var 703) (.var 704)) :=
          inst_all4_clean (fun b c d' e => F (.var 700) b c d' e) (fun _ _ _ _ => hFS _ _ _ _ _)
            (fun _ _ _ _ z hz h => by rcases hFFV _ _ _ _ _ z hz h with h' | h' | h' | h' | h'
                                      · simp [Term.vars] at h'; exact Or.inr (Or.inr (Or.inr (Or.inr h')))
                                      · exact Or.inl h'
                                      · exact Or.inr (Or.inl h')
                                      · exact Or.inr (Or.inr (Or.inl h'))
                                      · exact Or.inr (Or.inr (Or.inr (Or.inl h'))))
            (fun b c d e v hv s => by rw [hFSub (.var 700) b c d e v (by omega)]; simp [Term.subst, show (700:Nat)≠v by omega])
            (cbv 610) (cb_push7 d (cbv 702)) (cbv 703) (cbv 704) fIH3
        have s3 := impE hIH_inst (paidHyp_intro (tbv 700) (tbv 610) (termBelow_push7 d (tbv 702)) (tbv 703) (tbv 704)
          (tbv 608) (tbv 601) (tbv 602) (tbv 609) (tbv 606)
          (andI hD608 (andI hNe608 (andI (andER f606) (andI hP608_610 (andI (andEL (andER f608))
            (andI (andEL (andER (andER (andER (andER (andER fB3)))))) hP609_704)))))))
        have c12 := atReach_trans (hFrD3 850 (Or.inr rfl)) (hFrD3 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qFETCH) (cb_push7 d (cbv 607)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 607) (termBelow_push7 d (tbv 702))
          (termBelow_num 800 qFETCH) (tbv 610) (termBelow_push7 d (tbv 702)) s1 s2
        have c13 := atReach_trans (hFrD3 850 (Or.inr rfl)) (hFrD3 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qFETCH) (cb_push7 d (cbv 607)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 610) (termBelow_push7 d (tbv 702))
          (termBelow_num 800 qFETCH) (tbv 703) (tbv 704) c12 s3
        exact atReach_congr (hFrD3 850 (Or.inr rfl)) (hFrD3 37 (Or.inl ⟨by omega, by omega⟩))
          (clean_num qFETCH) (cb_push7 d (cbv 607)).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 704).1
          (clean_num qFETCH) (cbv 701).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cbv 704).1
          (eqRefl _) (eqSymm (andEL f607)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
          (atReach_weaken_safe (hFrD3 850 (Or.inr rfl)) (clean_num qFETCH) (cb_push7 d (cbv 607)).1 (cbv 702).1 (hFrD3 37 (Or.inl ⟨by omega, by omega⟩)) c13)
      refine data7_cases 605 (by decide) (tbv 600) (by simp [Term.vars])
        (hFr2 605 (Or.inr (Or.inl rfl))) (hG0 605 (Or.inl ⟨by omega, by omega⟩)) (andEL (weakHead assumeHead)) ?_ ?_ ?_
      · exact botE (negE (andEL (andER (weakHead (weakHead assumeHead)))) assumeHead)
      · exact hDig dX (by decide) (by decide)
          (fun hTr' hD' hPS' hPE' => low6_qFX_stop_pa (stop := dB) (emitted := dX) (by decide) arm_3_B
            (cbv 605) (cbv 606) (cbv 702) (cbv 607) (cbv 610) hTr' hD' hPS' hPE')
          (data7_cons_X tb0 data7_nil)
      · exact hDig dP (by decide) (by decide)
          (fun hTr' hD' hPS' hPE' => low6_qFU_stop_pa (stop := dB) (by decide) arm_4_B
            (cbv 605) (cbv 605) (cbv 606) (cbv 702) (cbv 607) (cbv 610) hTr'
            (data7_to_preData7 (tbv 605) hD') (salvage7_data7_id (tbv 605) hD') hPS' hPE')
          (data7_cons_P tb0 data7_nil))
    hn hlS hr hlE hrE hTr
  exact impE hAll (paidHyp_intro hn.2 hlS.2 hr.2 hlE.2 hrE.2 hq.2 hpad.2 hq1.2 hq2.2 hbn.2
    (andI hDq (andI hNe (andI hBn (andI hLS (andI hPaid (andI hLE hRE)))))))

private def unpaidBody (q m r qm out pm rq xc rqr : Term) : Form :=
  .and (Data7 q)
  (.and (PushRun (.num dP) m .zero pm)
  (.and (Push7 q pm qm)
  (.and (Rev7 q rq)
  (.and (XCount7 q xc)
  (.and (Push7 rq r rqr)
        (PushRun (.num dP) (.add m xc) rqr out))))))

private def unpaidHyp (q m r qm out : Term) : Form :=
  .ex 810 (.ex 811 (.ex 812 (.ex 813
    (unpaidBody q m r qm out (.var 810) (.var 811) (.var 812) (.var 813)))))

private theorem unpaidBody_boundIn (q m r qm out pm rq xc rqr : Term) :
    AllBoundIn 800 906 (unpaidBody q m r qm out pm rq xc rqr) :=
  allBoundIn_and (data7_boundIn _) (allBoundIn_and (pushRun_boundIn _ _ _ _)
  (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (rev7_boundIn _ _)
  (allBoundIn_and (xCount7_boundIn _ _) (allBoundIn_and (push7_boundIn _ _ _) (pushRun_boundIn _ _ _ _))))))

private theorem unpaidHyp_boundIn (q m r qm out : Term) : AllBoundIn 800 906 (unpaidHyp q m r qm out) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (unpaidBody_boundIn _ _ _ _ _ _ _ _ _))))

private theorem unpaidBody_subst (q m r qm out pm rq xc rqr : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (unpaidBody q m r qm out pm rq xc rqr).subst v s =
      unpaidBody (q.subst v s) (m.subst v s) (r.subst v s) (qm.subst v s) (out.subst v s)
        (pm.subst v s) (rq.subst v s) (xc.subst v s) (rqr.subst v s) := by
  simp only [unpaidBody, Form.and, Form.subst, data7_subst _ v hv, pushRun_subst _ _ _ _ v hv,
    push7_subst_form _ _ _ v hv, rev7_subst _ _ v hv, xCount7_subst _ _ v hv, term_subst_num, Term.subst]

private theorem unpaidHyp_subst (q m r qm out : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (unpaidHyp q m r qm out).subst v s = unpaidHyp (q.subst v s) (m.subst v s) (r.subst v s) (qm.subst v s) (out.subst v s) := by
  simp only [unpaidHyp, Form.ex, Form.subst, show (810:Nat)≠v by omega, show (811:Nat)≠v by omega,
    show (812:Nat)≠v by omega, show (813:Nat)≠v by omega, ↓reduceIte,
    unpaidBody_subst _ _ _ _ _ _ _ _ _ v (by omega), Term.subst]

private theorem unpaidHyp_freeVars (q m r qm out : Term) (z : Nat) (h : z ∈ (unpaidHyp q m r qm out).freeVars) :
    z ∈ q.vars ∨ z ∈ m.vars ∨ z ∈ r.vars ∨ z ∈ qm.vars ∨ z ∈ out.vars := by
  simp only [unpaidHyp, unpaidBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7, h13⟩, h12⟩, h11⟩, h10⟩
  · exact Or.inl (data7_freeVars _ z h1)
  · rcases pushRun_freeVars _ _ _ _ z h2 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dP h')
    · exact Or.inr (Or.inl h')
    · simp [Term.vars] at h'
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ z h3 with h' | h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases rev7_freeVars _ _ z h4 with h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
  · rcases xCount7_freeVars _ _ z h5 with h' | h'
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ z h6 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inl h'))
    · simp [Term.vars] at h'; omega
  · rcases pushRun_freeVars _ _ _ _ z h7 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dP h')
    · simp only [Term.vars, List.mem_append] at h'; rcases h' with h' | h'; exact Or.inr (Or.inl h'); simp at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

private theorem unpaidHyp_not_free {q m r qm out : Term} {z : Nat}
    (h1 : z ∉ q.vars) (h2 : z ∉ m.vars) (h3 : z ∉ r.vars) (h4 : z ∉ qm.vars) (h5 : z ∉ out.vars) :
    z ∉ (unpaidHyp q m r qm out).freeVars := fun hm => by
  rcases unpaidHyp_freeVars q m r qm out z hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

private theorem unpaidHyp_intro {Γ : List Form} {q m r qm out pm rq xc rqr : Term}
    (hq : TermBelow 800 q) (hm : TermBelow 800 m) (hr : TermBelow 800 r) (hqm : TermBelow 800 qm) (ho : TermBelow 800 out)
    (hpm : TermBelow 800 pm) (hrq : TermBelow 800 rq) (hxc : TermBelow 800 xc) (hrqr : TermBelow 800 rqr)
    (h : Prov Γ (unpaidBody q m r qm out pm rq xc rqr)) : Prov Γ (unpaidHyp q m r qm out) := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  refine exI_below 810 pm _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (unpaidBody_boundIn _ _ _ _ _ _ _ _ _)))) hpm ?_
  simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide, ↓reduceIte,
    unpaidBody_subst _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)), Term.subst, nf 810 pm hq (by omega), nf 810 pm hm (by omega),
    nf 810 pm hr (by omega), nf 810 pm hqm (by omega), nf 810 pm ho (by omega)]
  refine exI_below 811 rq _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (unpaidBody_boundIn _ _ _ _ _ _ _ _ _))) hrq ?_
  simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, ↓reduceIte,
    unpaidBody_subst _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 rq hq (by omega), nf 811 rq hm (by omega),
    nf 811 rq hr (by omega), nf 811 rq hqm (by omega), nf 811 rq ho (by omega), nf 811 rq hpm (by omega)]
  refine exI_below 812 xc _ (allBoundIn_ex (by omega) (by omega) (unpaidBody_boundIn _ _ _ _ _ _ _ _ _)) hxc ?_
  simp only [Form.subst, show (813:Nat)≠812 by decide, ↓reduceIte, unpaidBody_subst _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)),
    Term.subst, nf 812 xc hq (by omega), nf 812 xc hm (by omega), nf 812 xc hr (by omega), nf 812 xc hqm (by omega),
    nf 812 xc ho (by omega), nf 812 xc hpm (by omega), nf 812 xc hrq (by omega)]
  refine exI_below 813 rqr _ (unpaidBody_boundIn _ _ _ _ _ _ _ _ _) hrqr ?_
  simpa only [unpaidBody_subst _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    nf 813 rqr hq (by omega), nf 813 rqr hm (by omega), nf 813 rqr hr (by omega), nf 813 rqr hqm (by omega),
    nf 813 rqr ho (by omega), nf 813 rqr hpm (by omega), nf 813 rqr hrq (by omega), nf 813 rqr hxc (by omega)] using h

private theorem unpaidHyp_elim {Γ : List Form} {q m r qm out : Term} {G : Form}
    (hq : TermBelow 800 q) (hm : TermBelow 800 m) (hr : TermBelow 800 r) (hqm : TermBelow 800 qm) (ho : TermBelow 800 out)
    (hFr : ∀ u, (600 ≤ u ∧ u ≤ 603) ∨ (810 ≤ u ∧ u ≤ 813) → FreshInCtx u Γ)
    (hG : ∀ u, (600 ≤ u ∧ u ≤ 603) ∨ (810 ≤ u ∧ u ≤ 813) → u ∉ G.freeVars)
    (hNotIn : ∀ u, 600 ≤ u → u ≤ 603 → u ∉ q.vars ∧ u ∉ m.vars ∧ u ∉ r.vars ∧ u ∉ qm.vars ∧ u ∉ out.vars)
    (hEx : Prov Γ (unpaidHyp q m r qm out))
    (hCont : Prov (unpaidBody q m r qm out (.var 600) (.var 601) (.var 602) (.var 603) :: Γ) G) :
    Prov Γ G := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  have hB0 : ∀ a b c d, AllBoundIn 800 906 (unpaidBody q m r qm out a b c d) := fun _ _ _ _ => unpaidBody_boundIn _ _ _ _ _ _ _ _ _
  have hNFBody : ∀ {a b c d : Term} {u : Nat}, u ∉ q.vars → u ∉ m.vars → u ∉ r.vars → u ∉ qm.vars → u ∉ out.vars →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars →
      u ∉ (unpaidBody q m r qm out a b c d).freeVars := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    not_mem_freeVars_and (data7_not_free h1)
    (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num _ dP) h2 (by simp [Term.vars]) h6)
    (not_mem_freeVars_and (push7_not_free h1 h6 h4)
    (not_mem_freeVars_and (rev7_not_free h1 h7)
    (not_mem_freeVars_and (xCount7_not_free h1 h8)
    (not_mem_freeVars_and (push7_not_free h7 h3 h9)
      (pushRun_not_free (not_mem_vars_num _ dP) (by intro h'; simp only [Term.vars, List.mem_append] at h'; rcases h' with h' | h'; exact h2 h'; exact h8 h') h9 h5))))))
  have hNF0 : ∀ {a b c d : Term} {u : Nat}, 600 ≤ u → u ≤ 603 →
      u ∉ a.vars → u ∉ b.vars → u ∉ c.vars → u ∉ d.vars →
      u ∉ (unpaidBody q m r qm out a b c d).freeVars := fun hu1 hu2 ha hb hc hd =>
    hNFBody (hNotIn _ hu1 hu2).1 (hNotIn _ hu1 hu2).2.1 (hNotIn _ hu1 hu2).2.2.1 (hNotIn _ hu1 hu2).2.2.2.1 (hNotIn _ hu1 hu2).2.2.2.2 ha hb hc hd
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  have h1_600 : 600 ∉ (Form.ex 811 (.ex 812 (.ex 813 (unpaidBody q m r qm out (.var 810) (.var 811) (.var 812) (.var 813))))).freeVars :=
    nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
  refine exE_below_eq 600 810 hEx
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _)))) (tbv 600))
    (by simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide, ↓reduceIte,
          unpaidBody_subst _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)), Term.subst, nf 810 _ hq (by omega), nf 810 _ hm (by omega), nf 810 _ hr (by omega), nf 810 _ hqm (by omega), nf 810 _ ho (by omega)]; rfl)
    (hFr 810 (Or.inr ⟨by omega, by omega⟩)) (hG 810 (Or.inr ⟨by omega, by omega⟩)) (hFr 600 (Or.inl ⟨by omega, by omega⟩)) h1_600 (hG 600 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h1_601 : ∀ u, 601 ≤ u → u ≤ 603 → u ∉ (Form.ex 811 (.ex 812 (.ex 813 (unpaidBody q m r qm out (.var 600) (.var 811) (.var 812) (.var 813))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
  have h2_601 : 601 ∉ (Form.ex 812 (.ex 813 (unpaidBody q m r qm out (.var 600) (.var 811) (.var 812) (.var 813)))).freeVars :=
    nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
  refine exE_below_eq 601 811 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _))) (tbv 601))
    (by simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (600:Nat)≠811 by decide, ↓reduceIte,
          unpaidBody_subst _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 _ hq (by omega), nf 811 _ hm (by omega), nf 811 _ hr (by omega), nf 811 _ hqm (by omega), nf 811 _ ho (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 811 _) (hFr 811 (Or.inr ⟨by omega, by omega⟩))) (hG 811 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h1_601 601 (by omega) (by omega)) (hFr 601 (Or.inl ⟨by omega, by omega⟩))) h2_601 (hG 601 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h2_602 : ∀ u, 602 ≤ u → u ≤ 603 → u ∉ (Form.ex 812 (.ex 813 (unpaidBody q m r qm out (.var 600) (.var 601) (.var 812) (.var 813)))).freeVars :=
    fun u h1 h2 => nEx (nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  have h3_602 : 602 ∉ (Form.ex 813 (unpaidBody q m r qm out (.var 600) (.var 601) (.var 812) (.var 813))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  refine exE_below_eq 602 812 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _)) (tbv 602))
    (by simp only [Form.subst, show (813:Nat)≠812 by decide, show (600:Nat)≠812 by decide, show (601:Nat)≠812 by decide, ↓reduceIte,
          unpaidBody_subst _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 _ hq (by omega), nf 812 _ hm (by omega), nf 812 _ hr (by omega), nf 812 _ hqm (by omega), nf 812 _ ho (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 812 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 812 _)) (hFr 812 (Or.inr ⟨by omega, by omega⟩)))) (hG 812 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (h2_602 602 (by omega) (by omega)) (freshInCtx_cons (h1_601 602 (by omega) (by omega)) (hFr 602 (Or.inl ⟨by omega, by omega⟩)))) h3_602 (hG 602 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have h3_603 : 603 ∉ (Form.ex 813 (unpaidBody q m r qm out (.var 600) (.var 601) (.var 602) (.var 813))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
  have h4_603 : 603 ∉ (unpaidBody q m r qm out (.var 600) (.var 601) (.var 602) (.var 813)).freeVars :=
    hNF0 (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
  refine exE_below_eq 603 813 assumeHead
    (safe_of_boundIn_below (hB0 _ _ _ _) (tbv 603))
    (by simp only [unpaidBody_subst _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (600:Nat)≠813 by decide, show (601:Nat)≠813 by decide, show (602:Nat)≠813 by decide,
          nf 813 _ hq (by omega), nf 813 _ hm (by omega), nf 813 _ hr (by omega), nf 813 _ hqm (by omega), nf 813 _ ho (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 813 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 813 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 813 _))) (hFr 813 (Or.inr ⟨by omega, by omega⟩))))) (hG 813 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons h3_603 (freshInCtx_cons (h2_602 603 (by omega) (by omega)) (freshInCtx_cons (h1_601 603 (by omega) (by omega)) (hFr 603 (Or.inl ⟨by omega, by omega⟩))))) h4_603 (hG 603 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))) hCont

/-- Unpaid retirement flight (`unpaid_path6`): retires `q ++ run P m` against a blank left bank,
    leaving left tape `.zero` and right tape `run P (m + xcount q) ++ q.reverse ++ r`. -/
theorem unpaid_path6_pa {Γ : List Form} {q m r pm qm rq xc rqr out : Term}
    (hq : CleanBelow q) (hm : CleanBelow m) (hr : CleanBelow r) (hpm : CleanBelow pm)
    (hqm : CleanBelow qm) (hrq : CleanBelow rq) (hxc : CleanBelow xc) (hrqr : CleanBelow rqr) (ho : CleanBelow out)
    (hTr : Prov Γ guardTrace)
    (hDq : Prov Γ (Data7 q)) (hPm : Prov Γ (PushRun (.num dP) m .zero pm)) (hQm : Prov Γ (Push7 q pm qm))
    (hRev : Prov Γ (Rev7 q rq)) (hXc : Prov Γ (XCount7 q xc))
    (hRqr : Prov Γ (Push7 rq r rqr)) (hOut : Prov Γ (PushRun (.num dP) (.add m xc) rqr out)) :
    Prov Γ (AtReach false true true (.num qFETCH) qm r (.num qFETCH) .zero out) := by
  let F (q' m' r' qm' out' : Term) : Form :=
    .imp (unpaidHyp q' m' r' qm' out') (AtReach false true true (.num qFETCH) qm' r' (.num qFETCH) .zero out')
  have hFS : ∀ a b c d e, SafeClean (F a b c d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (unpaidHyp_boundIn _ _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)
  have hFFV : ∀ a b c d e z, 8 ≤ z → z ∈ (F a b c d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2
    · exact unpaidHyp_freeVars _ _ _ _ _ z h1
    · rcases atReach_freeVars hz h2 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · simp [Term.vars] at h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  have hFSub : ∀ a b c d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c d e).subst v s = F (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, unpaidHyp_subst _ _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, term_subst_num, Term.subst]
  have hAll : Prov Γ (F q m r qm out) := trace_strong_ind5 F hFS hFFV hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
    let Δ0 := [unpaidHyp (.var 700) (.var 701) (.var 702) (.var 703) (.var 704), IH, guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 615) ∨ (810 ≤ u ∧ u ≤ 813) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (unpaidHyp_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                           rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                           · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
                           · rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))
    have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 615) ∨ (810 ≤ u ∧ u ≤ 813) → u ∉ (AtReach false true true (.num qFETCH) (.var 703) (.var 702) (.num qFETCH) .zero (.var 704)).freeVars := fun u hu =>
      atReach_not_free (by omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (by simp [Term.vars]; omega)
    refine unpaidHyp_elim (tbv 700) (tbv 701) (tbv 702) (tbv 703) (tbv 704)
      (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inl h))))
      (fun u hu => hG0 u (by rcases hu with h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr h))
      (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
      assumeHead ?_
    -- `600=pm, 601=rq, 602=xc, 603=rqr`
    let Δ1 := unpaidBody (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (604 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_and (data7_not_free (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
      (hFr0 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inr h))))
    refine data7_cases 604 (by decide) (tbv 700) (by simp [Term.vars])
      (hFr1 604 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 604 (Or.inl ⟨by omega, by omega⟩)) (andEL assumeHead) ?_ ?_ ?_
    · -- `q = 0` → `consume_zeros6_pa`!
      let Δn := Form.eq (.var 700) .zero :: Δ1
      have fB : Prov Δn _ := weakHead assumeHead
      have fTr : Prov Δn guardTrace := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have eQm : Prov Δn (.eq (.var 703) (.var 600)) :=
        push7_elim_nil (tbv 600) (tbv 703)
          (push7_form_congr (to900v 700) (to900v 600) (to900v 703) (to900 tb0) (to900v 600) (to900v 703) assumeHead (eqRefl _) (eqRefl _) (andEL (andER (andER fB))))
      have eRq : Prov Δn (.eq (.var 601) .zero) :=
        rev7_unique tb0 (tbv 601) tb0 nz7_nil
          (rev7_congr (to900v 700) (to900v 601) (to900 tb0) (to900v 601) assumeHead (eqRefl _) (andEL (andER (andER (andER fB))))) rev7_nil
      have eXc : Prov Δn (.eq (.var 602) .zero) :=
        xCount7_unique tb0 (tbv 602) tb0 data7_nil
          (xCount7_congr (to900v 700) (to900v 602) (to900 tb0) (to900v 602) assumeHead (eqRefl _) (andEL (andER (andER (andER (andER fB)))))) xCount7_nil
      have eRqr : Prov Δn (.eq (.var 603) (.var 702)) :=
        push7_elim_nil (tbv 702) (tbv 603)
          (push7_form_congr (to900v 601) (to900v 702) (to900v 603) (to900 tb0) (to900v 702) (to900v 603) eRq (eqRefl _) (eqRefl _) (andEL (andER (andER (andER (andER (andER fB)))))))
      have hL : Prov Δn (PushRun (.num dP) (.var 701) .zero (.var 703)) :=
        pushRun_congr (to900 (termBelow_num 800 dP)) (to900v 701) (to900 tb0) (to900v 600)
          (to900 (termBelow_num 800 dP)) (to900v 701) (to900 tb0) (to900v 703) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm eQm) (andEL (andER fB))
      have hR : Prov Δn (PushRun (.num dP) (.var 701) (.var 702) (.var 704)) :=
        pushRun_congr (to900 (termBelow_num 800 dP)) (to900 (termBelow_add (tbv 701) (tbv 602))) (to900v 603) (to900v 704)
          (to900 (termBelow_num 800 dP)) (to900v 701) (to900v 702) (to900v 704)
          (eqRefl _) (eqTrans (congrAddR (.var 701) eXc) (addZero _)) eRqr (eqRefl _) (andER (andER (andER (andER (andER (andER fB))))))
      exact consume_zeros6_pa (cbv 701) (cbv 702) (cbv 703) (cbv 704) fTr hL hR
    · -- `q = push7 dX 604`
      let Δx := Form.and (.eq (.var 700) (push7 dX (.var 604))) (Data7 (.var 604)) :: Δ1
      have hFrX : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (605 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δx := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega))
      -- `605=lMid`, `606=pm1`, `607=lNext`, `608=rt`, `609=rq_dX`, `610=xct`
      have hEP : Prov Δx (.ex 605 (.and (.eq (.var 703) (push7 dX (.var 605))) (Push7 (.var 604) (.var 600) (.var 605)))) :=
        push7_elim_cons 605 (by decide) (termBelow_num 800 dX) (tbv 604) (tbv 600) (tbv 703)
          ⟨not_mem_vars_num 605 dX, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 600) (to900v 703) (to900 (termBelow_push7 dX (tbv 604))) (to900v 600) (to900v 703)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (andEL (andER (andER (weakHead assumeHead)))))
      refine exE 605 (hFrX 605 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 605 (Or.inl ⟨by omega, by omega⟩)) hEP ?_
      let Δx1 := Form.and (.eq (.var 703) (push7 dX (.var 605))) (Push7 (.var 604) (.var 600) (.var 605)) :: Δx
      have hFrX1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (606 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δx1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFrX u (by omega))
      refine exE 606 (hFrX1 606 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 606 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 606 (by decide) (termBelow_num 800 dP) (tbv 701) (termBelow_push7 dP tb0)
          ⟨not_mem_vars_num 606 dP, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δx2 := PushRun (.num dP) (.var 701) (push7 dP .zero) (.var 606) :: Δx1
      have hFrX2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (607 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δx2 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFrX1 u (by omega))
      have hD605_2 : Prov Δx2 (Data7 (.var 605)) :=
        push7_data7 (tbv 604) (tbv 600) (tbv 605) (andER (weakHead (weakHead assumeHead)))
          (pushRun_dP_data7 (tbv 701) tb0 (tbv 600) data7_nil (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))) (andER (weakHead assumeHead))
      refine exE 607 (hFrX2 607 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 607 (Or.inl ⟨by omega, by omega⟩))
        (push7_total 607 (by decide) (tbv 605) (termBelow_push7 dP tb0) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩
          (data7_to_nz7 (tbv 605) hD605_2)) ?_
      let Δx3 := Push7 (.var 605) (push7 dP .zero) (.var 607) :: Δx2
      have hFrX3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (608 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δx3 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFrX2 u (by omega))
      refine exE 608 (hFrX3 608 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 608 (Or.inl ⟨by omega, by omega⟩))
        (rev7_total 608 (by decide) (tbv 604) (by simp [Term.vars]) (data7_to_nz7 (tbv 604) (andER (weakHead (weakHead (weakHead assumeHead)))))) ?_
      let Δx4 := Rev7 (.var 604) (.var 608) :: Δx3
      have hFrX4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (609 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δx4 := fun u hu =>
        freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrX3 u (by omega))
      have hNz608_4 : Prov Δx4 (Nz7 (.var 608)) :=
        rev7_nz7 (tbv 604) (tbv 608) (data7_to_nz7 (tbv 604) (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead
      refine exE 609 (hFrX4 609 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 609 (Or.inl ⟨by omega, by omega⟩))
        (push7_total 609 (by decide) (tbv 608) (termBelow_push7 dX tb0) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ hNz608_4) ?_
      let Δx5 := Push7 (.var 608) (push7 dX .zero) (.var 609) :: Δx4
      have hFrX5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 610 ∨ u = 850 → FreshInCtx u Δx5 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (hFrX4 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
      refine exE 610 (hFrX5 610 (Or.inr (Or.inl rfl))) (hG0 610 (Or.inl ⟨by omega, by omega⟩))
        (xCount7_total 610 (by decide) (tbv 604) (by simp [Term.vars]) (andER (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
      let Δx6 := XCount7 (.var 604) (.var 610) :: Δx5
      have hFrX6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δx6 := fun u hu =>
        freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrX5 u (by omega))
      have f610 : Prov Δx6 (XCount7 (.var 604) (.var 610)) := assumeHead
      have f609 : Prov Δx6 (Push7 (.var 608) (push7 dX .zero) (.var 609)) := weakHead assumeHead
      have f608 : Prov Δx6 (Rev7 (.var 604) (.var 608)) := weakHead (weakHead assumeHead)
      have f607 : Prov Δx6 (Push7 (.var 605) (push7 dP .zero) (.var 607)) := weakHead (weakHead (weakHead assumeHead))
      have f606 : Prov Δx6 (PushRun (.num dP) (.var 701) (push7 dP .zero) (.var 606)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have f605 : Prov Δx6 _ := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have f604 : Prov Δx6 _ := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have fB : Prov Δx6 _ := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have fIH : Prov Δx6 IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have fTr : Prov Δx6 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hD605 : Prov Δx6 (Data7 (.var 605)) := weakHead (weakHead (weakHead (weakHead hD605_2)))
      have hNz608 : Prov Δx6 (Nz7 (.var 608)) := weakHead (weakHead hNz608_4)
      have hPm606 : Prov Δx6 (PushRun (.num dP) (.succ (.var 701)) .zero (.var 606)) :=
        pushRun_snoc (termBelow_num 800 dP) (tbv 701) tb0 (tbv 606) f606
      have hP600_606 : Prov Δx6 (Push7 (.var 600) (push7 dP .zero) (.var 606)) :=
        push7_pushRun (termBelow_num 800 dP) (tbv 701) (tbv 600) (termBelow_push7 dP tb0) (tbv 606)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) (andEL (andER fB)) f606
      have hP604_607 : Prov Δx6 (Push7 (.var 604) (.var 606) (.var 607)) :=
        push7_assoc_rev (tbv 604) (tbv 600) (termBelow_push7 dP tb0) (tbv 605) (tbv 606) (tbv 607)
          (data7_to_nz7 (tbv 604) (andER f604)) (pushRun_nz7 (termBelow_num 800 dP) (tbv 701) tb0 (tbv 600) (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil (andEL (andER fB)))
          (andER f605) hP600_606 f607
      have hRevEq : Prov Δx6 (.eq (.var 609) (.var 601)) :=
        rev7_unique (termBelow_push7 dX (tbv 604)) (tbv 609) (tbv 601)
          (nz7_cons (termBelow_num 800 dX) (tbv 604) (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 604) (andER f604)))
          (rev7_cons_push7 (termBelow_num 800 dX) (tbv 604) (tbv 608) (tbv 609) (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 604) (andER f604)) f608 f609)
          (rev7_congr (to900v 700) (to900v 601) (to900 (termBelow_push7 dX (tbv 604))) (to900v 601) (andEL f604) (eqRefl _) (andEL (andER (andER (andER fB)))))
      have hP608_603 : Prov Δx6 (Push7 (.var 608) (push7 dX (.var 702)) (.var 603)) :=
        push7_assoc_rev (tbv 608) (termBelow_push7 dX tb0) (tbv 702) (tbv 601) (termBelow_push7 dX (tbv 702)) (tbv 603)
          hNz608 (nz7_cons (termBelow_num 800 dX) tb0 (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil)
          (push7_form_congr (to900v 608) (to900 (termBelow_push7 dX tb0)) (to900v 609) (to900v 608) (to900 (termBelow_push7 dX tb0)) (to900v 601) (eqRefl _) (eqRefl _) hRevEq f609)
          (push7_cons_num (by decide) (by decide) tb0 (tbv 702) (tbv 702) (push7_nil (tbv 702))) (andEL (andER (andER (andER (andER (andER fB))))))
      have hXcEq : Prov Δx6 (.eq (.succ (.var 610)) (.var 602)) :=
        xCount7_unique (termBelow_push7 dX (tbv 604)) (termBelow_succ (tbv 610)) (tbv 602) (data7_cons_X (tbv 604) (andER f604))
          (xCount7_cons_X (tbv 604) (tbv 610) f610)
          (xCount7_congr (to900v 700) (to900v 602) (to900 (termBelow_push7 dX (tbv 604))) (to900v 602) (andEL f604) (eqRefl _) (andEL (andER (andER (andER (andER fB))))))
      have hOut' : Prov Δx6 (PushRun (.num dP) (.add (.succ (.var 701)) (.var 610)) (.var 603) (.var 704)) :=
        pushRun_congr (to900 (termBelow_num 800 dP)) (to900 (termBelow_add (tbv 701) (tbv 602))) (to900v 603) (to900v 704)
          (to900 (termBelow_num 800 dP)) (to900 (termBelow_add (termBelow_succ (tbv 701)) (tbv 610))) (to900v 603) (to900v 704)
          (eqRefl _) (eqTrans (congrAddR (.var 701) (eqSymm hXcEq)) (eqTrans (addSucc _ _) (eqSymm (succAdd _ _)))) (eqRefl _) (eqRefl _)
          (andER (andER (andER (andER (andER (andER fB))))))
      have s1 := atReach_L_to_R_push7 (d := dX) (by decide) (hFrX6 850 (Or.inr rfl)) (hFrX6 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrX6 36 (Or.inl ⟨by omega, by omega⟩)) (hFrX6 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 605).1 (cbv 702).1
      have s2 := low6_qFX_blank_pa (cbv 605) (cbv 702) (cbv 607) fTr hD605 f607
      have hlt : Prov Δx6 (.lt (.var 604) (.var 700)) :=
        ltRwR (.var 604) (eqSymm (andEL f604)) (tail_lt_push7 (d := dX) (by decide) (.var 604))
      have hIH_inst := inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
        (cbv 604) (cb_succ (cbv 701)) (cb_push7 dX (cbv 702)) (cbv 607) (cbv 704) fIH hlt
      have s3 := impE hIH_inst (unpaidHyp_intro (tbv 604) (termBelow_succ (tbv 701)) (termBelow_push7 dX (tbv 702)) (tbv 607) (tbv 704)
        (tbv 606) (tbv 608) (tbv 610) (tbv 603) (andI (andER f604) (andI hPm606 (andI hP604_607 (andI f608 (andI f610 (andI hP608_603 hOut')))))))
      have c12 := atReach_trans (hFrX6 850 (Or.inr rfl)) (hFrX6 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dX (cbv 605)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 605) (termBelow_push7 dX (tbv 702))
        (termBelow_num 800 qFETCH) (tbv 607) (termBelow_push7 dX (tbv 702)) s1 s2
      have c13 := atReach_trans (hFrX6 850 (Or.inr rfl)) (hFrX6 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dX (cbv 605)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 607) (termBelow_push7 dX (tbv 702))
        (termBelow_num 800 qFETCH) tb0 (tbv 704) c12 s3
      exact atReach_congr (hFrX6 850 (Or.inr rfl)) (hFrX6 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cb_push7 dX (cbv 605)).1 (cbv 702).1 (clean_num qFETCH) clean_zero (cbv 704).1
        (clean_num qFETCH) (cbv 703).1 (cbv 702).1 (clean_num qFETCH) clean_zero (cbv 704).1
        (eqRefl _) (eqSymm (andEL f605)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_weaken_safe (hFrX6 850 (Or.inr rfl)) (clean_num qFETCH) (cb_push7 dX (cbv 605)).1 (cbv 702).1 (hFrX6 37 (Or.inl ⟨by omega, by omega⟩)) c13)
    · -- `q = push7 dP 604`
      let Δp := Form.and (.eq (.var 700) (push7 dP (.var 604))) (Data7 (.var 604)) :: Δ1
      have hFrP : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (605 ≤ u ∧ u ≤ 615) ∨ u = 850 → FreshInCtx u Δp := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (data7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega))
      -- `605=lMid`, `608=rt`, `609=rq_dP`, `610=xct`
      have hEP : Prov Δp (.ex 605 (.and (.eq (.var 703) (push7 dP (.var 605))) (Push7 (.var 604) (.var 600) (.var 605)))) :=
        push7_elim_cons 605 (by decide) (termBelow_num 800 dP) (tbv 604) (tbv 600) (tbv 703)
          ⟨not_mem_vars_num 605 dP, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (zero_lt_num (by decide)) (num_lt_radix (by decide))
          (push7_form_congr (to900v 700) (to900v 600) (to900v 703) (to900 (termBelow_push7 dP (tbv 604))) (to900v 600) (to900v 703)
            (andEL assumeHead) (eqRefl _) (eqRefl _) (andEL (andER (andER (weakHead assumeHead)))))
      refine exE 605 (hFrP 605 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 605 (Or.inl ⟨by omega, by omega⟩)) hEP ?_
      let Δp1 := Form.and (.eq (.var 703) (push7 dP (.var 605))) (Push7 (.var 604) (.var 600) (.var 605)) :: Δp
      have hFrP1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (608 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δp1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (hFrP u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
      refine exE 608 (hFrP1 608 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 608 (Or.inl ⟨by omega, by omega⟩))
        (rev7_total 608 (by decide) (tbv 604) (by simp [Term.vars]) (data7_to_nz7 (tbv 604) (andER (weakHead assumeHead)))) ?_
      let Δp2 := Rev7 (.var 604) (.var 608) :: Δp1
      have hFrP2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (609 ≤ u ∧ u ≤ 610) ∨ u = 850 → FreshInCtx u Δp2 := fun u hu =>
        freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrP1 u (by omega))
      have hNz608_2 : Prov Δp2 (Nz7 (.var 608)) :=
        rev7_nz7 (tbv 604) (tbv 608) (data7_to_nz7 (tbv 604) (andER (weakHead (weakHead assumeHead)))) assumeHead
      refine exE 609 (hFrP2 609 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 609 (Or.inl ⟨by omega, by omega⟩))
        (push7_total 609 (by decide) (tbv 608) (termBelow_push7 dP tb0) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ hNz608_2) ?_
      let Δp3 := Push7 (.var 608) (push7 dP .zero) (.var 609) :: Δp2
      have hFrP3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 610 ∨ u = 850 → FreshInCtx u Δp3 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (hFrP2 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
      refine exE 610 (hFrP3 610 (Or.inr (Or.inl rfl))) (hG0 610 (Or.inl ⟨by omega, by omega⟩))
        (xCount7_total 610 (by decide) (tbv 604) (by simp [Term.vars]) (andER (weakHead (weakHead (weakHead assumeHead))))) ?_
      let Δp4 := XCount7 (.var 604) (.var 610) :: Δp3
      have hFrP4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u Δp4 := fun u hu =>
        freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrP3 u (by omega))
      have f610 : Prov Δp4 (XCount7 (.var 604) (.var 610)) := assumeHead
      have f609 : Prov Δp4 (Push7 (.var 608) (push7 dP .zero) (.var 609)) := weakHead assumeHead
      have f608 : Prov Δp4 (Rev7 (.var 604) (.var 608)) := weakHead (weakHead assumeHead)
      have f605 : Prov Δp4 _ := weakHead (weakHead (weakHead assumeHead))
      have f604 : Prov Δp4 _ := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have fB : Prov Δp4 _ := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have fIH : Prov Δp4 IH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have fTr : Prov Δp4 guardTrace := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hD605 : Prov Δp4 (Data7 (.var 605)) :=
        push7_data7 (tbv 604) (tbv 600) (tbv 605) (andER f604)
          (pushRun_dP_data7 (tbv 701) tb0 (tbv 600) data7_nil (andEL (andER fB))) (andER f605)
      have hNz608 : Prov Δp4 (Nz7 (.var 608)) := weakHead (weakHead hNz608_2)
      have hRevEq : Prov Δp4 (.eq (.var 609) (.var 601)) :=
        rev7_unique (termBelow_push7 dP (tbv 604)) (tbv 609) (tbv 601)
          (nz7_cons (termBelow_num 800 dP) (tbv 604) (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 604) (andER f604)))
          (rev7_cons_push7 (termBelow_num 800 dP) (tbv 604) (tbv 608) (tbv 609) (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 604) (andER f604)) f608 f609)
          (rev7_congr (to900v 700) (to900v 601) (to900 (termBelow_push7 dP (tbv 604))) (to900v 601) (andEL f604) (eqRefl _) (andEL (andER (andER (andER fB)))))
      have hP608_603 : Prov Δp4 (Push7 (.var 608) (push7 dP (.var 702)) (.var 603)) :=
        push7_assoc_rev (tbv 608) (termBelow_push7 dP tb0) (tbv 702) (tbv 601) (termBelow_push7 dP (tbv 702)) (tbv 603)
          hNz608 (nz7_cons (termBelow_num 800 dP) tb0 (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil)
          (push7_form_congr (to900v 608) (to900 (termBelow_push7 dP tb0)) (to900v 609) (to900v 608) (to900 (termBelow_push7 dP tb0)) (to900v 601) (eqRefl _) (eqRefl _) hRevEq f609)
          (push7_cons_num (by decide) (by decide) tb0 (tbv 702) (tbv 702) (push7_nil (tbv 702))) (andEL (andER (andER (andER (andER (andER fB))))))
      have hXcEq : Prov Δp4 (.eq (.var 610) (.var 602)) :=
        xCount7_unique (termBelow_push7 dP (tbv 604)) (tbv 610) (tbv 602) (data7_cons_P (tbv 604) (andER f604))
          (xCount7_cons_P (tbv 604) (tbv 610) f610)
          (xCount7_congr (to900v 700) (to900v 602) (to900 (termBelow_push7 dP (tbv 604))) (to900v 602) (andEL f604) (eqRefl _) (andEL (andER (andER (andER (andER fB))))))
      have hOut' : Prov Δp4 (PushRun (.num dP) (.add (.var 701) (.var 610)) (.var 603) (.var 704)) :=
        pushRun_congr (to900 (termBelow_num 800 dP)) (to900 (termBelow_add (tbv 701) (tbv 602))) (to900v 603) (to900v 704)
          (to900 (termBelow_num 800 dP)) (to900 (termBelow_add (tbv 701) (tbv 610))) (to900v 603) (to900v 704)
          (eqRefl _) (congrAddR (.var 701) (eqSymm hXcEq)) (eqRefl _) (eqRefl _)
          (andER (andER (andER (andER (andER (andER fB))))))
      have s1 := atReach_L_to_R_push7 (d := dP) (by decide) (hFrP4 850 (Or.inr rfl)) (hFrP4 35 (Or.inl ⟨by omega, by omega⟩))
        (hFrP4 36 (Or.inl ⟨by omega, by omega⟩)) (hFrP4 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 605).1 (cbv 702).1
      have s2 := low6_qFU_blank_pa (cbv 605) (cbv 702) fTr hD605
      have hlt : Prov Δp4 (.lt (.var 604) (.var 700)) :=
        ltRwR (.var 604) (eqSymm (andEL f604)) (tail_lt_push7 (d := dP) (by decide) (.var 604))
      have hIH_inst := inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
        (cbv 604) (cbv 701) (cb_push7 dP (cbv 702)) (cbv 605) (cbv 704) fIH hlt
      have s3 := impE hIH_inst (unpaidHyp_intro (tbv 604) (tbv 701) (termBelow_push7 dP (tbv 702)) (tbv 605) (tbv 704)
        (tbv 600) (tbv 608) (tbv 610) (tbv 603) (andI (andER f604) (andI (andEL (andER fB)) (andI (andER f605) (andI f608 (andI f610 (andI hP608_603 hOut')))))))
      have c12 := atReach_trans (hFrP4 850 (Or.inr rfl)) (hFrP4 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dP (cbv 605)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 605) (termBelow_push7 dP (tbv 702))
        (termBelow_num 800 qFETCH) (tbv 605) (termBelow_push7 dP (tbv 702)) s1 s2
      have c13 := atReach_trans (hFrP4 850 (Or.inr rfl)) (hFrP4 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) (cb_push7 dP (cbv 605)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 605) (termBelow_push7 dP (tbv 702))
        (termBelow_num 800 qFETCH) tb0 (tbv 704) c12 s3
      exact atReach_congr (hFrP4 850 (Or.inr rfl)) (hFrP4 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) (cb_push7 dP (cbv 605)).1 (cbv 702).1 (clean_num qFETCH) clean_zero (cbv 704).1
        (clean_num qFETCH) (cbv 703).1 (cbv 702).1 (clean_num qFETCH) clean_zero (cbv 704).1
        (eqRefl _) (eqSymm (andEL f605)) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_weaken_safe (hFrP4 850 (Or.inr rfl)) (clean_num qFETCH) (cb_push7 dP (cbv 605)).1 (cbv 702).1 (hFrP4 37 (Or.inl ⟨by omega, by omega⟩)) c13)
  ) hq hm hr hqm ho hTr
  exact impE hAll (unpaidHyp_intro hq.2 hm.2 hr.2 hqm.2 ho.2 hpm.2 hrq.2 hxc.2 hrqr.2
    (andI hDq (andI hPm (andI hQm (andI hRev (andI hXc (andI hRqr hOut)))))))

private def planBody (ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc : Term) : Form :=
  .and (IsWord ds)
  (.and (IsWord accum)
  (.and (Data7 past)
  (.and (Push7 past (push7 dE bank) oPad0)
  (.and (PushRun (.num dO) c oPad0 oPad)
  (.and (PushRun (.num dX) c past sAcc)
  (.and (Push7 sAcc (push7 dP .zero) bAcc)
  (.and (Blocks7 accum bAcc)
  (.and (Blocks7 ds r)
  (.and (Plan c accum ds B rem)
  (.and (Blocks7 B bB)
  (.and (Blocks7 rem bRem)
        (Push7 bB bank lEnd))))))))))))

private def planHyp (ds oPad r lEnd bRem : Term) : Form :=
  .ex 810 (.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
    (planBody ds oPad r lEnd bRem (.var 810) (.var 811) (.var 812) (.var 813) (.var 814)
      (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))))))))

private theorem planBody_boundIn (ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc : Term) :
    AllBoundIn 800 906 (planBody ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc) :=
  allBoundIn_and (isWord_boundIn _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (data7_boundIn _)
  (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (pushRun_boundIn _ _ _ _) (allBoundIn_and (pushRun_boundIn _ _ _ _)
  (allBoundIn_and (push7_boundIn _ _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
  (allBoundIn_and (plan_boundIn _ _ _ _ _) (allBoundIn_and (blocks7_boundIn _ _) (allBoundIn_and (blocks7_boundIn _ _)
    (push7_boundIn _ _ _))))))))))))

private theorem planHyp_boundIn (ds oPad r lEnd bRem : Term) : AllBoundIn 800 906 (planHyp ds oPad r lEnd bRem) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
  (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))))))))

private theorem planBody_subst (ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc : Term)
    (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (planBody ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc).subst v s =
      planBody (ds.subst v s) (oPad.subst v s) (r.subst v s) (lEnd.subst v s) (bRem.subst v s)
        (c.subst v s) (accum.subst v s) (past.subst v s) (bank.subst v s) (B.subst v s)
        (rem.subst v s) (bAcc.subst v s) (bB.subst v s) (oPad0.subst v s) (sAcc.subst v s) := by
  simp only [planBody, Form.and, Form.subst, isWord_subst _ v hv, data7_subst _ v hv, push7_subst_form _ _ _ v hv,
    pushRun_subst _ _ _ _ v hv, blocks7_subst _ _ v hv, plan_subst _ _ _ _ _ v hv, push7_subst, term_subst_num, Term.subst]

private theorem planHyp_subst (ds oPad r lEnd bRem : Term) (v : Nat) (hv : v < 800 ∨ 906 ≤ v) (s : Term) :
    (planHyp ds oPad r lEnd bRem).subst v s =
      planHyp (ds.subst v s) (oPad.subst v s) (r.subst v s) (lEnd.subst v s) (bRem.subst v s) := by
  simp only [planHyp, Form.ex, Form.subst, show (810:Nat)≠v by omega, show (811:Nat)≠v by omega,
    show (812:Nat)≠v by omega, show (813:Nat)≠v by omega, show (814:Nat)≠v by omega,
    show (815:Nat)≠v by omega, show (816:Nat)≠v by omega, show (817:Nat)≠v by omega,
    show (818:Nat)≠v by omega, show (819:Nat)≠v by omega, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v (by omega), Term.subst]

private theorem planHyp_freeVars (ds oPad r lEnd bRem : Term) (z : Nat) (h : z ∈ (planHyp ds oPad r lEnd bRem).freeVars) :
    z ∈ ds.vars ∨ z ∈ oPad.vars ∨ z ∈ r.vars ∨ z ∈ lEnd.vars ∨ z ∈ bRem.vars := by
  simp only [planHyp, planBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13, h19⟩, h18⟩, h17⟩, h16⟩, h15⟩, h14⟩, h13'⟩, h12'⟩, h11'⟩, h10'⟩
  · exact Or.inl (isWord_freeVars _ z h1)
  · have := isWord_freeVars _ z h2; simp [Term.vars] at this; omega
  · have := data7_freeVars _ z h3; simp [Term.vars] at this; omega
  · rcases push7_freeVars _ _ _ z h4 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exact False.elim (not_mem_push7 (by simp [Term.vars]; omega) h')
    · simp [Term.vars] at h'; omega
  · rcases pushRun_freeVars _ _ _ _ z h5 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dO h')
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inl h')
  · rcases pushRun_freeVars _ _ _ _ z h6 with h' | h' | h' | h'
    · exact False.elim (not_mem_vars_num z dX h')
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases push7_freeVars _ _ _ z h7 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · exact False.elim (not_mem_push7 (by simp [Term.vars]) h')
    · simp [Term.vars] at h'; omega
  · rcases blocks7_freeVars _ _ z h8 with h' | h' <;> (simp [Term.vars] at h'; omega)
  · rcases blocks7_freeVars _ _ z h9 with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases plan_freeVars _ _ _ _ _ z h10 with h' | h' | h' | h' | h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inl h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
  · rcases blocks7_freeVars _ _ z h11 with h' | h' <;> (simp [Term.vars] at h'; omega)
  · rcases blocks7_freeVars _ _ z h12 with h' | h'
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rcases push7_freeVars _ _ _ z h13 with h' | h' | h'
    · simp [Term.vars] at h'; omega
    · simp [Term.vars] at h'; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))

private theorem planHyp_not_free {ds oPad r lEnd bRem : Term} {z : Nat}
    (h1 : z ∉ ds.vars) (h2 : z ∉ oPad.vars) (h3 : z ∉ r.vars) (h4 : z ∉ lEnd.vars) (h5 : z ∉ bRem.vars) :
    z ∉ (planHyp ds oPad r lEnd bRem).freeVars := fun hm => by
  rcases planHyp_freeVars ds oPad r lEnd bRem z hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

private theorem planHyp_intro {Γ : List Form} {ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc : Term}
    (hds : TermBelow 800 ds) (hoP : TermBelow 800 oPad) (hr : TermBelow 800 r) (hlE : TermBelow 800 lEnd) (hbR : TermBelow 800 bRem)
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hp : TermBelow 800 past) (hbk : TermBelow 800 bank) (hB : TermBelow 800 B)
    (hrm : TermBelow 800 rem) (hbA : TermBelow 800 bAcc) (hbB : TermBelow 800 bB) (ho0 : TermBelow 800 oPad0) (hsA : TermBelow 800 sAcc)
    (h : Prov Γ (planBody ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc)) :
    Prov Γ (planHyp ds oPad r lEnd bRem) := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  refine exI_below 810 c _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))))))) hc ?_
  simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide,
    show (814:Nat)≠810 by decide, show (815:Nat)≠810 by decide, show (816:Nat)≠810 by decide, show (817:Nat)≠810 by decide,
    show (818:Nat)≠810 by decide, show (819:Nat)≠810 by decide, ↓reduceIte, planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)),
    Term.subst, nf 810 c hds (by omega), nf 810 c hoP (by omega), nf 810 c hr (by omega), nf 810 c hlE (by omega), nf 810 c hbR (by omega)]
  refine exI_below 811 accum _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))))))) ha ?_
  simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (814:Nat)≠811 by decide,
    show (815:Nat)≠811 by decide, show (816:Nat)≠811 by decide, show (817:Nat)≠811 by decide, show (818:Nat)≠811 by decide,
    show (819:Nat)≠811 by decide, ↓reduceIte, planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)),
    Term.subst, nf 811 accum hds (by omega), nf 811 accum hoP (by omega), nf 811 accum hr (by omega), nf 811 accum hlE (by omega),
    nf 811 accum hbR (by omega), nf 811 accum hc (by omega)]
  refine exI_below 812 past _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))))) hp ?_
  simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, show (815:Nat)≠812 by decide,
    show (816:Nat)≠812 by decide, show (817:Nat)≠812 by decide, show (818:Nat)≠812 by decide, show (819:Nat)≠812 by decide, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 past hds (by omega), nf 812 past hoP (by omega),
    nf 812 past hr (by omega), nf 812 past hlE (by omega), nf 812 past hbR (by omega), nf 812 past hc (by omega), nf 812 past ha (by omega)]
  refine exI_below 813 bank _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))))) hbk ?_
  simp only [Form.subst, show (814:Nat)≠813 by decide, show (815:Nat)≠813 by decide, show (816:Nat)≠813 by decide,
    show (817:Nat)≠813 by decide, show (818:Nat)≠813 by decide, show (819:Nat)≠813 by decide, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, nf 813 bank hds (by omega), nf 813 bank hoP (by omega),
    nf 813 bank hr (by omega), nf 813 bank hlE (by omega), nf 813 bank hbR (by omega), nf 813 bank hc (by omega), nf 813 bank ha (by omega), nf 813 bank hp (by omega)]
  refine exI_below 814 B _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))))) hB ?_
  simp only [Form.subst, show (815:Nat)≠814 by decide, show (816:Nat)≠814 by decide, show (817:Nat)≠814 by decide,
    show (818:Nat)≠814 by decide, show (819:Nat)≠814 by decide, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)), Term.subst, nf 814 B hds (by omega), nf 814 B hoP (by omega),
    nf 814 B hr (by omega), nf 814 B hlE (by omega), nf 814 B hbR (by omega), nf 814 B hc (by omega), nf 814 B ha (by omega), nf 814 B hp (by omega), nf 814 B hbk (by omega)]
  refine exI_below 815 rem _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))) hrm ?_
  simp only [Form.subst, show (816:Nat)≠815 by decide, show (817:Nat)≠815 by decide, show (818:Nat)≠815 by decide,
    show (819:Nat)≠815 by decide, ↓reduceIte, planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 815 (Or.inl (by decide)),
    Term.subst, nf 815 rem hds (by omega), nf 815 rem hoP (by omega), nf 815 rem hr (by omega), nf 815 rem hlE (by omega),
    nf 815 rem hbR (by omega), nf 815 rem hc (by omega), nf 815 rem ha (by omega), nf 815 rem hp (by omega), nf 815 rem hbk (by omega), nf 815 rem hB (by omega)]
  refine exI_below 816 bAcc _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))) hbA ?_
  simp only [Form.subst, show (817:Nat)≠816 by decide, show (818:Nat)≠816 by decide, show (819:Nat)≠816 by decide, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 816 (Or.inl (by decide)), Term.subst, nf 816 bAcc hds (by omega), nf 816 bAcc hoP (by omega),
    nf 816 bAcc hr (by omega), nf 816 bAcc hlE (by omega), nf 816 bAcc hbR (by omega), nf 816 bAcc hc (by omega), nf 816 bAcc ha (by omega),
    nf 816 bAcc hp (by omega), nf 816 bAcc hbk (by omega), nf 816 bAcc hB (by omega), nf 816 bAcc hrm (by omega)]
  refine exI_below 817 bB _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))) hbB ?_
  simp only [Form.subst, show (818:Nat)≠817 by decide, show (819:Nat)≠817 by decide, ↓reduceIte,
    planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 817 (Or.inl (by decide)), Term.subst, nf 817 bB hds (by omega), nf 817 bB hoP (by omega),
    nf 817 bB hr (by omega), nf 817 bB hlE (by omega), nf 817 bB hbR (by omega), nf 817 bB hc (by omega), nf 817 bB ha (by omega),
    nf 817 bB hp (by omega), nf 817 bB hbk (by omega), nf 817 bB hB (by omega), nf 817 bB hrm (by omega), nf 817 bB hbA (by omega)]
  refine exI_below 818 oPad0 _ (allBoundIn_ex (by omega) (by omega) (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ho0 ?_
  simp only [Form.subst, show (819:Nat)≠818 by decide, ↓reduceIte, planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 818 (Or.inl (by decide)),
    Term.subst, nf 818 oPad0 hds (by omega), nf 818 oPad0 hoP (by omega), nf 818 oPad0 hr (by omega), nf 818 oPad0 hlE (by omega),
    nf 818 oPad0 hbR (by omega), nf 818 oPad0 hc (by omega), nf 818 oPad0 ha (by omega), nf 818 oPad0 hp (by omega), nf 818 oPad0 hbk (by omega),
    nf 818 oPad0 hB (by omega), nf 818 oPad0 hrm (by omega), nf 818 oPad0 hbA (by omega), nf 818 oPad0 hbB (by omega)]
  refine exI_below 819 sAcc _ (planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hsA ?_
  simpa only [planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 819 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    nf 819 sAcc hds (by omega), nf 819 sAcc hoP (by omega), nf 819 sAcc hr (by omega), nf 819 sAcc hlE (by omega), nf 819 sAcc hbR (by omega),
    nf 819 sAcc hc (by omega), nf 819 sAcc ha (by omega), nf 819 sAcc hp (by omega), nf 819 sAcc hbk (by omega), nf 819 sAcc hB (by omega),
    nf 819 sAcc hrm (by omega), nf 819 sAcc hbA (by omega), nf 819 sAcc hbB (by omega), nf 819 sAcc ho0 (by omega)] using h

private theorem planHyp_elim {Γ : List Form} {ds oPad r lEnd bRem : Term} {G : Form}
    (hds : TermBelow 800 ds) (hoP : TermBelow 800 oPad) (hr : TermBelow 800 r) (hlE : TermBelow 800 lEnd) (hbR : TermBelow 800 bRem)
    (hFr : ∀ u, (600 ≤ u ∧ u ≤ 609) ∨ (810 ≤ u ∧ u ≤ 819) → FreshInCtx u Γ)
    (hG : ∀ u, (600 ≤ u ∧ u ≤ 609) ∨ (810 ≤ u ∧ u ≤ 819) → u ∉ G.freeVars)
    (hNotIn : ∀ u, 600 ≤ u → u ≤ 609 → u ∉ ds.vars ∧ u ∉ oPad.vars ∧ u ∉ r.vars ∧ u ∉ lEnd.vars ∧ u ∉ bRem.vars)
    (hEx : Prov Γ (planHyp ds oPad r lEnd bRem))
    (hCont : Prov (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604)
      (.var 605) (.var 606) (.var 607) (.var 608) (.var 609) :: Γ) G) :
    Prov Γ G := by
  have nf : ∀ {t : Term} (v : Nat) (s : Term) (ht : TermBelow 800 t) (hv : 800 ≤ v), t.subst v s = t :=
    fun v s ht hv => term_subst_of_not_free _ v s (termBelow_not_mem ht hv)
  have hB0 : ∀ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9, AllBoundIn 800 906 (planBody ds oPad r lEnd bRem t0 t1 t2 t3 t4 t5 t6 t7 t8 t9) :=
    fun _ _ _ _ _ _ _ _ _ _ => planBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hNF0 : ∀ {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Term} {u : Nat}, 600 ≤ u → u ≤ 609 →
      u ∉ t0.vars → u ∉ t1.vars → u ∉ t2.vars → u ∉ t3.vars → u ∉ t4.vars →
      u ∉ t5.vars → u ∉ t6.vars → u ∉ t7.vars → u ∉ t8.vars → u ∉ t9.vars →
      u ∉ (planBody ds oPad r lEnd bRem t0 t1 t2 t3 t4 t5 t6 t7 t8 t9).freeVars := by
    intro _ _ _ _ _ _ _ _ _ _ u hu1 hu2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have hn := hNotIn u hu1 hu2
    exact not_mem_freeVars_and (isWord_not_free hn.1)
      (not_mem_freeVars_and (isWord_not_free a1)
      (not_mem_freeVars_and (data7_not_free a2)
      (not_mem_freeVars_and (push7_not_free a2 (not_mem_push7 a3) a8)
      (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dO) a0 a8 hn.2.1)
      (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) a0 a2 a9)
      (not_mem_freeVars_and (push7_not_free a9 (not_mem_push7 (by simp [Term.vars])) a6)
      (not_mem_freeVars_and (blocks7_not_free a1 a6)
      (not_mem_freeVars_and (blocks7_not_free hn.1 hn.2.2.1)
      (not_mem_freeVars_and (plan_not_free a0 a1 hn.1 a4 a5)
      (not_mem_freeVars_and (blocks7_not_free a4 a7)
      (not_mem_freeVars_and (blocks7_not_free a5 hn.2.2.2.2) (push7_not_free a7 a3 hn.2.2.2.1))))))))))))
  have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
  have nv : ∀ {a u : Nat}, a ≠ u → u ∉ (Term.var a).vars := fun h => by simp [Term.vars, Ne.symm h]
  have e0 : ∀ u, 600 ≤ u → u ≤ 609 → u ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 810) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 h1 h2 (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))))))
  refine exE_below_eq 600 810 hEx
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _)))))))))) (tbv 600))
    (by simp only [Form.ex, Form.subst, show (811:Nat)≠810 by decide, show (812:Nat)≠810 by decide, show (813:Nat)≠810 by decide, show (814:Nat)≠810 by decide, show (815:Nat)≠810 by decide,
          show (816:Nat)≠810 by decide, show (817:Nat)≠810 by decide, show (818:Nat)≠810 by decide, show (819:Nat)≠810 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 810 (Or.inl (by decide)), Term.subst, nf 810 _ hds (by omega), nf 810 _ hoP (by omega), nf 810 _ hr (by omega), nf 810 _ hlE (by omega), nf 810 _ hbR (by omega)]; rfl)
    (hFr 810 (Or.inr ⟨by omega, by omega⟩)) (hG 810 (Or.inr ⟨by omega, by omega⟩)) (hFr 600 (Or.inl ⟨by omega, by omega⟩)) (e0 600 (by omega) (by omega)) (hG 600 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e1 : ∀ u, 601 ≤ u → u ≤ 609 → u ∉ (Form.ex 811 (.ex 812 (.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))))))
  have f1 : 601 ∉ (Form.ex 812 (.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 811) (.var 812) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))))))).freeVars :=
    nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))))
  refine exE_below_eq 601 811 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _))))))))) (tbv 601))
    (by simp only [Form.subst, show (812:Nat)≠811 by decide, show (813:Nat)≠811 by decide, show (814:Nat)≠811 by decide, show (815:Nat)≠811 by decide,
          show (816:Nat)≠811 by decide, show (817:Nat)≠811 by decide, show (818:Nat)≠811 by decide, show (819:Nat)≠811 by decide, show (600:Nat)≠811 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 811 (Or.inl (by decide)), Term.subst, nf 811 _ hds (by omega), nf 811 _ hoP (by omega), nf 811 _ hr (by omega), nf 811 _ hlE (by omega), nf 811 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 811 _) (hFr 811 (Or.inr ⟨by omega, by omega⟩))) (hG 811 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e1 601 (by omega) (by omega)) (hFr 601 (Or.inl ⟨by omega, by omega⟩))) f1 (hG 601 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e2 : ∀ u, 602 ≤ u → u ≤ 609 → u ∉ (Form.ex 812 (.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 812) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))))
  have f2 : 602 ∉ (Form.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 812) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))))).freeVars :=
    nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))))
  refine exE_below_eq 602 812 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _)))))))) (tbv 602))
    (by simp only [Form.subst, show (813:Nat)≠812 by decide, show (814:Nat)≠812 by decide, show (815:Nat)≠812 by decide, show (816:Nat)≠812 by decide,
          show (817:Nat)≠812 by decide, show (818:Nat)≠812 by decide, show (819:Nat)≠812 by decide, show (600:Nat)≠812 by decide, show (601:Nat)≠812 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 812 (Or.inl (by decide)), Term.subst, nf 812 _ hds (by omega), nf 812 _ hoP (by omega), nf 812 _ hr (by omega), nf 812 _ hlE (by omega), nf 812 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 812 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 812 _)) (hFr 812 (Or.inr ⟨by omega, by omega⟩)))) (hG 812 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e2 602 (by omega) (by omega)) (freshInCtx_cons (e1 602 (by omega) (by omega)) (hFr 602 (Or.inl ⟨by omega, by omega⟩)))) f2 (hG 602 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e3 : ∀ u, 603 ≤ u → u ≤ 609 → u ∉ (Form.ex 813 (.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))))
  have f3 : 603 ∉ (Form.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 813) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))))).freeVars :=
    nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))
  refine exE_below_eq 603 813 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _))))))) (tbv 603))
    (by simp only [Form.subst, show (814:Nat)≠813 by decide, show (815:Nat)≠813 by decide, show (816:Nat)≠813 by decide, show (817:Nat)≠813 by decide,
          show (818:Nat)≠813 by decide, show (819:Nat)≠813 by decide, show (600:Nat)≠813 by decide, show (601:Nat)≠813 by decide, show (602:Nat)≠813 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 813 (Or.inl (by decide)), Term.subst, nf 813 _ hds (by omega), nf 813 _ hoP (by omega), nf 813 _ hr (by omega), nf 813 _ hlE (by omega), nf 813 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 813 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 813 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 813 _))) (hFr 813 (Or.inr ⟨by omega, by omega⟩))))) (hG 813 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e3 603 (by omega) (by omega)) (freshInCtx_cons (e2 603 (by omega) (by omega)) (freshInCtx_cons (e1 603 (by omega) (by omega)) (hFr 603 (Or.inl ⟨by omega, by omega⟩))))) f3 (hG 603 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e4 : ∀ u, 604 ≤ u → u ≤ 609 → u ∉ (Form.ex 814 (.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))))
  have f4 : 604 ∉ (Form.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 814) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))).freeVars :=
    nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
  refine exE_below_eq 604 814 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _)))))) (tbv 604))
    (by simp only [Form.subst, show (815:Nat)≠814 by decide, show (816:Nat)≠814 by decide, show (817:Nat)≠814 by decide, show (818:Nat)≠814 by decide, show (819:Nat)≠814 by decide,
          show (600:Nat)≠814 by decide, show (601:Nat)≠814 by decide, show (602:Nat)≠814 by decide, show (603:Nat)≠814 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 814 (Or.inl (by decide)), Term.subst, nf 814 _ hds (by omega), nf 814 _ hoP (by omega), nf 814 _ hr (by omega), nf 814 _ hlE (by omega), nf 814 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 814 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 814 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 814 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 814 _)))) (hFr 814 (Or.inr ⟨by omega, by omega⟩)))))) (hG 814 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e4 604 (by omega) (by omega)) (freshInCtx_cons (e3 604 (by omega) (by omega)) (freshInCtx_cons (e2 604 (by omega) (by omega)) (freshInCtx_cons (e1 604 (by omega) (by omega)) (hFr 604 (Or.inl ⟨by omega, by omega⟩)))))) f4 (hG 604 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e5 : ∀ u, 605 ≤ u → u ≤ 609 → u ∉ (Form.ex 815 (.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819))))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
  have f5 : 605 ∉ (Form.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 815) (.var 816) (.var 817) (.var 818) (.var 819)))))).freeVars :=
    nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))
  refine exE_below_eq 605 815 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _))))) (tbv 605))
    (by simp only [Form.subst, show (816:Nat)≠815 by decide, show (817:Nat)≠815 by decide, show (818:Nat)≠815 by decide, show (819:Nat)≠815 by decide,
          show (600:Nat)≠815 by decide, show (601:Nat)≠815 by decide, show (602:Nat)≠815 by decide, show (603:Nat)≠815 by decide, show (604:Nat)≠815 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 815 (Or.inl (by decide)), Term.subst, nf 815 _ hds (by omega), nf 815 _ hoP (by omega), nf 815 _ hr (by omega), nf 815 _ hlE (by omega), nf 815 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 815 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 815 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 815 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 815 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 815 _))))) (hFr 815 (Or.inr ⟨by omega, by omega⟩))))))) (hG 815 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e5 605 (by omega) (by omega)) (freshInCtx_cons (e4 605 (by omega) (by omega)) (freshInCtx_cons (e3 605 (by omega) (by omega)) (freshInCtx_cons (e2 605 (by omega) (by omega)) (freshInCtx_cons (e1 605 (by omega) (by omega)) (hFr 605 (Or.inl ⟨by omega, by omega⟩))))))) f5 (hG 605 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e6 : ∀ u, 606 ≤ u → u ≤ 609 → u ∉ (Form.ex 816 (.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 816) (.var 817) (.var 818) (.var 819)))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))
  have f6 : 606 ∉ (Form.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 816) (.var 817) (.var 818) (.var 819))))).freeVars :=
    nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))
  refine exE_below_eq 606 816 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _)))) (tbv 606))
    (by simp only [Form.subst, show (817:Nat)≠816 by decide, show (818:Nat)≠816 by decide, show (819:Nat)≠816 by decide,
          show (600:Nat)≠816 by decide, show (601:Nat)≠816 by decide, show (602:Nat)≠816 by decide, show (603:Nat)≠816 by decide, show (604:Nat)≠816 by decide, show (605:Nat)≠816 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 816 (Or.inl (by decide)), Term.subst, nf 816 _ hds (by omega), nf 816 _ hoP (by omega), nf 816 _ hr (by omega), nf 816 _ hlE (by omega), nf 816 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 816 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 816 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 816 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 816 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 816 _))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 816 _)))))) (hFr 816 (Or.inr ⟨by omega, by omega⟩)))))))) (hG 816 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e6 606 (by omega) (by omega)) (freshInCtx_cons (e5 606 (by omega) (by omega)) (freshInCtx_cons (e4 606 (by omega) (by omega)) (freshInCtx_cons (e3 606 (by omega) (by omega)) (freshInCtx_cons (e2 606 (by omega) (by omega)) (freshInCtx_cons (e1 606 (by omega) (by omega)) (hFr 606 (Or.inl ⟨by omega, by omega⟩)))))))) f6 (hG 606 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e7 : ∀ u, 607 ≤ u → u ≤ 609 → u ∉ (Form.ex 817 (.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 817) (.var 818) (.var 819))))).freeVars :=
    fun u h1 h2 => nEx (nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))
  have f7 : 607 ∉ (Form.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 817) (.var 818) (.var 819)))).freeVars :=
    nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))
  refine exE_below_eq 607 817 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _))) (tbv 607))
    (by simp only [Form.subst, show (818:Nat)≠817 by decide, show (819:Nat)≠817 by decide,
          show (600:Nat)≠817 by decide, show (601:Nat)≠817 by decide, show (602:Nat)≠817 by decide, show (603:Nat)≠817 by decide, show (604:Nat)≠817 by decide, show (605:Nat)≠817 by decide, show (606:Nat)≠817 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 817 (Or.inl (by decide)), Term.subst, nf 817 _ hds (by omega), nf 817 _ hoP (by omega), nf 817 _ hr (by omega), nf 817 _ hlE (by omega), nf 817 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 817 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 817 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 817 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 817 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 817 _))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 817 _)))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 817 _))))))) (hFr 817 (Or.inr ⟨by omega, by omega⟩))))))))) (hG 817 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e7 607 (by omega) (by omega)) (freshInCtx_cons (e6 607 (by omega) (by omega)) (freshInCtx_cons (e5 607 (by omega) (by omega)) (freshInCtx_cons (e4 607 (by omega) (by omega)) (freshInCtx_cons (e3 607 (by omega) (by omega)) (freshInCtx_cons (e2 607 (by omega) (by omega)) (freshInCtx_cons (e1 607 (by omega) (by omega)) (hFr 607 (Or.inl ⟨by omega, by omega⟩))))))))) f7 (hG 607 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e8 : ∀ u, 608 ≤ u → u ≤ 609 → u ∉ (Form.ex 818 (.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 818) (.var 819)))).freeVars :=
    fun u h1 h2 => nEx (nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))
  have f8 : 608 ∉ (Form.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 818) (.var 819))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))
  refine exE_below_eq 608 818 assumeHead
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _ _ _ _ _)) (tbv 608))
    (by simp only [Form.subst, show (819:Nat)≠818 by decide, show (600:Nat)≠818 by decide, show (601:Nat)≠818 by decide, show (602:Nat)≠818 by decide,
          show (603:Nat)≠818 by decide, show (604:Nat)≠818 by decide, show (605:Nat)≠818 by decide, show (606:Nat)≠818 by decide, show (607:Nat)≠818 by decide, ↓reduceIte,
          planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 818 (Or.inl (by decide)), Term.subst, nf 818 _ hds (by omega), nf 818 _ hoP (by omega), nf 818 _ hr (by omega), nf 818 _ hlE (by omega), nf 818 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 818 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 818 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 818 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 818 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 818 _))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 818 _)))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 818 _))))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 818 _)))))))) (hFr 818 (Or.inr ⟨by omega, by omega⟩)))))))))) (hG 818 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons (e8 608 (by omega) (by omega)) (freshInCtx_cons (e7 608 (by omega) (by omega)) (freshInCtx_cons (e6 608 (by omega) (by omega)) (freshInCtx_cons (e5 608 (by omega) (by omega)) (freshInCtx_cons (e4 608 (by omega) (by omega)) (freshInCtx_cons (e3 608 (by omega) (by omega)) (freshInCtx_cons (e2 608 (by omega) (by omega)) (freshInCtx_cons (e1 608 (by omega) (by omega)) (hFr 608 (Or.inl ⟨by omega, by omega⟩)))))))))) f8 (hG 608 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  have e9 : 609 ∉ (Form.ex 819
      (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 608) (.var 819))).freeVars :=
    nEx (hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))
  have f9 : 609 ∉ (planBody ds oPad r lEnd bRem (.var 600) (.var 601) (.var 602) (.var 603) (.var 604) (.var 605) (.var 606) (.var 607) (.var 608) (.var 819)).freeVars :=
    hNF0 (by omega) (by omega) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))
  refine exE_below_eq 609 819 assumeHead
    (safe_of_boundIn_below (hB0 _ _ _ _ _ _ _ _ _ _) (tbv 609))
    (by simp only [planBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 819 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (600:Nat)≠819 by decide, show (601:Nat)≠819 by decide, show (602:Nat)≠819 by decide, show (603:Nat)≠819 by decide, show (604:Nat)≠819 by decide,
          show (605:Nat)≠819 by decide, show (606:Nat)≠819 by decide, show (607:Nat)≠819 by decide, show (608:Nat)≠819 by decide,
          nf 819 _ hds (by omega), nf 819 _ hoP (by omega), nf 819 _ hr (by omega), nf 819 _ hlE (by omega), nf 819 _ hbR (by omega)]; rfl)
    (freshInCtx_cons (not_mem_freeVars_ex_self 819 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 819 _)) (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 819 _))) (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _)))) (freshInCtx_cons (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _)))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _))))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _)))))))) (freshInCtx_cons (nEx (nEx (nEx (nEx (nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self 819 _))))))))) (hFr 819 (Or.inr ⟨by omega, by omega⟩))))))))))) (hG 819 (Or.inr ⟨by omega, by omega⟩))
    (freshInCtx_cons e9 (freshInCtx_cons (e8 609 (by omega) (by omega)) (freshInCtx_cons (e7 609 (by omega) (by omega)) (freshInCtx_cons (e6 609 (by omega) (by omega)) (freshInCtx_cons (e5 609 (by omega) (by omega)) (freshInCtx_cons (e4 609 (by omega) (by omega)) (freshInCtx_cons (e3 609 (by omega) (by omega)) (freshInCtx_cons (e2 609 (by omega) (by omega)) (freshInCtx_cons (e1 609 (by omega) (by omega)) (hFr 609 (Or.inl ⟨by omega, by omega⟩))))))))))) f9 (hG 609 (Or.inl ⟨by omega, by omega⟩)) (by decide) ?_
  exact weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))))))))) hCont

/-- Full comparison/promotion search loop (`exit_sound6` + `exit_payload` merged via `Plan`):
    starting at `qRESTORE` on `push7 dP oPad | Blocks7 ds`, executes every high promotion and the
    terminating low commit into `AtRowL qFETCH (Push7 bB bank) (push7 dP bRem)`. -/
theorem plan_sound6_pa {Γ : List Form}
    {ds oPad r lEnd bRem c accum past bank B rem bAcc bB oPad0 sAcc : Term}
    (hds : CleanBelow ds) (hoP : CleanBelow oPad) (hr : CleanBelow r) (hlE : CleanBelow lEnd) (hbR : CleanBelow bRem)
    (hc : CleanBelow c) (ha : CleanBelow accum) (hp : CleanBelow past) (hbk : CleanBelow bank) (hB : CleanBelow B)
    (hrm : CleanBelow rem) (hbA : CleanBelow bAcc) (hbB : CleanBelow bB) (ho0 : CleanBelow oPad0) (hsA : CleanBelow sAcc)
    (hTr : Prov Γ guardTrace)
    (hWds : Prov Γ (IsWord ds)) (hWa : Prov Γ (IsWord accum)) (hDp : Prov Γ (Data7 past))
    (hOP0 : Prov Γ (Push7 past (push7 dE bank) oPad0))
    (hOP : Prov Γ (PushRun (.num dO) c oPad0 oPad))
    (hSAcc : Prov Γ (PushRun (.num dX) c past sAcc))
    (hDebt : Prov Γ (Push7 sAcc (push7 dP .zero) bAcc))
    (hBAcc : Prov Γ (Blocks7 accum bAcc))
    (hR : Prov Γ (Blocks7 ds r))
    (hPlan : Prov Γ (Plan c accum ds B rem))
    (hBB : Prov Γ (Blocks7 B bB)) (hBRem : Prov Γ (Blocks7 rem bRem))
    (hLE : Prov Γ (Push7 bB bank lEnd)) :
    Prov Γ (AtReach true false true (.num qRESTORE) (push7 dP oPad) r (.num qFETCH) lEnd (push7 dP bRem)) := by
  let F (ds' oP' r' lE' bR' : Term) : Form :=
    .imp (planHyp ds' oP' r' lE' bR')
      (AtReach true false true (.num qRESTORE) (push7 dP oP') r' (.num qFETCH) lE' (push7 dP bR'))
  have hFS : ∀ a b c' d e, SafeClean (F a b c' d e) := fun _ _ _ _ _ =>
    safeClean_imp (safeClean_of_boundIn (by decide) (planHyp_boundIn _ _ _ _ _)) (safeClean_atReach _ _ _ _ _ _ _ _ _)
  have hFFV : ∀ a b c' d e z, 8 ≤ z → z ∈ (F a b c' d e).freeVars →
      z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c'.vars ∨ z ∈ d.vars ∨ z ∈ e.vars := fun _ _ _ _ _ z hz h => by
    simp only [F, Form.freeVars, List.mem_append] at h
    rcases h with h1 | h2
    · exact planHyp_freeVars _ _ _ _ _ z h1
    · rcases atReach_freeVars hz h2 with h' | h' | h' | h' | h' | h'
      · exact False.elim (not_mem_vars_num z qRESTORE h')
      · exact Or.inr (Or.inl (by simpa [push7, push7T, radix, Term.vars, term_vars_num] using h'))
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact False.elim (not_mem_vars_num z qFETCH h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [push7, push7T, radix, Term.vars, term_vars_num] using h'))))
  have hFSub : ∀ a b c' d e v, ((40 ≤ v ∧ v < 800) ∨ 937 ≤ v) → ∀ s,
      (F a b c' d e).subst v s = F (a.subst v s) (b.subst v s) (c'.subst v s) (d.subst v s) (e.subst v s) := fun _ _ _ _ _ v hv s => by
    simp only [F, Form.subst, planHyp_subst _ _ _ _ _ v (by omega), atReach_subst _ _ _ v hv, push7_subst, term_subst_num]
  have hAll : Prov Γ (F ds oPad r lEnd bRem) := trace_strong_ind5 F hFS hFFV hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (.all 701 (.all 702 (.all 703 (.all 704 (F (.var 709) (.var 701) (.var 702) (.var 703) (.var 704))))))
    let Δ0 := [planHyp (.var 700) (.var 701) (.var 702) (.var 703) (.var 704), IH, guardTrace]
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 624) ∨ (810 ≤ u ∧ u ≤ 819) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (planHyp_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hm
                           rcases hm.1 with hlt' | ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩
                           · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
                           · rcases hFFV _ _ _ _ _ u (by omega) h with h' | h' | h' | h' | h' <;> simp [Term.vars] at h' <;> omega) (frTrace (by omega)))
    have hG0 : ∀ u, (600 ≤ u ∧ u ≤ 624) ∨ (810 ≤ u ∧ u ≤ 819) →
        u ∉ (AtReach true false true (.num qRESTORE) (push7 dP (.var 701)) (.var 702) (.num qFETCH) (.var 703) (push7 dP (.var 704))).freeVars := fun u hu =>
      atReach_not_free (by omega) (not_mem_vars_num u qRESTORE) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)
        (not_mem_vars_num u qFETCH) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))
    refine planHyp_elim (tbv 700) (tbv 701) (tbv 702) (tbv 703) (tbv 704)
      (fun u hu => hFr0 u (by rcases hu with h | h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inl h))))
      (fun u hu => hG0 u (by rcases hu with h | h; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr h))
      (fun u h1 h2 => ⟨by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega, by simp [Term.vars]; omega⟩)
      assumeHead ?_
    -- `600=c, 601=accum, 602=past, 603=bank, 604=B, 605=rem, 606=bAcc, 607=bB, 608=oPad0, 609=sAcc`
    let Δ1 := planBody (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 600) (.var 601) (.var 602) (.var 603) (.var 604)
      (.var 605) (.var 606) (.var 607) (.var 608) (.var 609) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (610 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (data7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (plan_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))))))
      (hFr0 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr (Or.inr h))))
    refine isWord_cases 610 611 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 610 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFr1 611 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (hG0 610 (Or.inl ⟨by omega, by omega⟩)) (hG0 611 (Or.inl ⟨by omega, by omega⟩)) (andEL assumeHead) ?_ ?_
    · -- `ds = 0`: impossible by `plan_elim_nil`!
      exact botE (plan_elim_nil (tbv 600) (tbv 601) (tbv 604) (tbv 605)
        (plan_congr (to900v 600) (to900v 601) (to900v 700) (to900v 604) (to900v 605)
          (to900v 600) (to900v 601) (to900 tb0) (to900v 604) (to900v 605)
          (eqRefl _) (eqRefl _) assumeHead (eqRefl _) (eqRefl _)
          (andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (weakHead assumeHead)))))))))))))
    · -- `ds = consT 610 611 ∧ IsWord 611` (`610 = d, 611 = rest`)
      let Δ2 := Form.and (.eq (.var 700) (consT (.var 610) (.var 611))) (IsWord (.var 611)) :: Δ1
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (612 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (isWord_not_free (by simp [Term.vars]; omega))) (hFr1 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
      have hB2 : Prov Δ2 _ := weakHead assumeHead
      have hBds2 : Prov Δ2 (Blocks7 (consT (.var 610) (.var 611)) (.var 702)) :=
        blocks7_congr (to900v 700) (to900v 702) (to900 (termBelow_consT (tbv 610) (tbv 611))) (to900v 702)
          (andEL assumeHead) (eqRefl _) (andEL (andER (andER (andER (andER (andER (andER (andER (andER hB2)))))))))
      have hEx612 : Prov Δ2 (.ex 612 (.and (Blocks7 (.var 611) (.var 612)) (PushRun (.num dX) (.var 610) (push7 dP (.var 612)) (.var 702)))) :=
        blocks7_elim_cons 612 (by decide) (tbv 610) (tbv 611) (tbv 702) ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hBds2
      refine exE 612 (hFr2 612 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 612 (Or.inl ⟨by omega, by omega⟩)) hEx612 ?_
      let Δ3 := Form.and (Blocks7 (.var 611) (.var 612)) (PushRun (.num dX) (.var 610) (push7 dP (.var 612)) (.var 702)) :: Δ2
      have hFr3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (613 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δ3 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))) (hFr2 u (by omega))
      refine exE 613 (hFr3 613 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 613 (Or.inl ⟨by omega, by omega⟩))
        (pushRun_total 613 (by decide) (termBelow_num 800 dX) (tbv 610) (termBelow_push7 dP (tbv 701))
          ⟨not_mem_vars_num 613 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ4 := PushRun (.num dX) (.var 610) (push7 dP (.var 701)) (.var 613) :: Δ3
      have hFr4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (614 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δ4 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr3 u (by omega))
      refine leOrGt (.var 610) (.var 600) ?_ ?_
      · -- Subcase `d ≤ c` (`610 ≤ 600`)
        let Δle0 := Form.le (.var 610) (.var 600) :: Δ4
        have hFrLe0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (614 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle0 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_le (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr4 u hu)
        refine exE 614 (hFrLe0 614 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 614 (Or.inl ⟨by omega, by omega⟩))
          (subExists 614 (by simp [Term.vars]) (by simp [Term.vars]) assumeHead) ?_
        let Δle1 := Form.eq (.add (.var 610) (.var 614)) (.var 600) :: Δle0
        have hFrLe1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (615 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle1 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe0 u (by omega))
        refine exE 615 (hFrLe1 615 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 615 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 615 (by decide) (termBelow_num 800 dO) (tbv 614) (tbv 608) ⟨not_mem_vars_num 615 dO, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle2 := PushRun (.num dO) (.var 614) (.var 608) (.var 615) :: Δle1
        have hFrLe2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (616 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle2 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe1 u (by omega))
        refine exE 616 (hFrLe2 616 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 616 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 616 (by decide) (termBelow_num 800 dX) (tbv 610) (tbv 615) ⟨not_mem_vars_num 616 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle3 := PushRun (.num dX) (.var 610) (.var 615) (.var 616) :: Δle2
        have hFrLe3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (617 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle3 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe2 u (by omega))
        refine exE 617 (hFrLe3 617 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 617 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 617 (by decide) (termBelow_num 800 dO) (tbv 614) tb0 ⟨not_mem_vars_num 617 dO, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle4 := PushRun (.num dO) (.var 614) .zero (.var 617) :: Δle3
        have hFrLe4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (618 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle4 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFrLe3 u (by omega))
        refine exE 618 (hFrLe4 618 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 618 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 618 (by decide) (termBelow_num 800 dX) (tbv 614) tb0 ⟨not_mem_vars_num 618 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle5 := PushRun (.num dX) (.var 614) .zero (.var 618) :: Δle4
        have hFrLe5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (619 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle5 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFrLe4 u (by omega))
        refine exE 619 (hFrLe5 619 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 619 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 619 (by decide) (termBelow_num 800 dO) (tbv 614) (tbv 602) ⟨not_mem_vars_num 619 dO, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle6 := PushRun (.num dO) (.var 614) (.var 602) (.var 619) :: Δle5
        have hFrLe6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (620 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle6 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe5 u (by omega))
        refine exE 620 (hFrLe6 620 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 620 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 620 (by decide) (termBelow_num 800 dX) (tbv 610) tb0 ⟨not_mem_vars_num 620 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle7 := PushRun (.num dX) (.var 610) .zero (.var 620) :: Δle6
        have hFrLe7 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (621 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle7 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFrLe6 u (by omega))
        refine exE 621 (hFrLe7 621 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 621 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 621 (by decide) (termBelow_num 800 dX) (tbv 610) (tbv 619) ⟨not_mem_vars_num 621 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle8 := PushRun (.num dX) (.var 610) (.var 619) (.var 621) :: Δle7
        have hFrLe8 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (622 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle8 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe7 u (by omega))
        refine exE 622 (hFrLe8 622 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 622 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 622 (by decide) (termBelow_num 800 dX) (tbv 614) (tbv 602) ⟨not_mem_vars_num 622 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle9 := PushRun (.num dX) (.var 614) (.var 602) (.var 622) :: Δle8
        have hFrLe9 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (623 ≤ u ∧ u ≤ 624) ∨ u = 850 → FreshInCtx u Δle9 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe8 u (by omega))
        refine exE 623 (hFrLe9 623 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 623 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 623 (by decide) (termBelow_num 800 dO) (tbv 610) (tbv 615) ⟨not_mem_vars_num 623 dO, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δle10 := PushRun (.num dO) (.var 610) (.var 615) (.var 623) :: Δle9
        have hFrLe10 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 624 ∨ u = 850 → FreshInCtx u Δle10 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFrLe9 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
        refine exE 624 (hFrLe10 624 (Or.inr (Or.inl rfl))) (hG0 624 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 624 (by decide) (termBelow_num 800 dX) (tbv 610) (tbv 622) ⟨not_mem_vars_num 624 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let ΔL := PushRun (.num dX) (.var 610) (.var 622) (.var 624) :: Δle10
        have hFrL : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u ΔL := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrLe10 u (by omega))
        have hLift4 : ∀ {f : Form}, Prov Δ4 f → Prov ΔL f := fun h =>
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead h)))))))))))
        have f624 : Prov ΔL (PushRun (.num dX) (.var 610) (.var 622) (.var 624)) := assumeHead
        have f623 : Prov ΔL (PushRun (.num dO) (.var 610) (.var 615) (.var 623)) := weakHead assumeHead
        have f622 : Prov ΔL (PushRun (.num dX) (.var 614) (.var 602) (.var 622)) := weakHead (weakHead assumeHead)
        have f621 : Prov ΔL (PushRun (.num dX) (.var 610) (.var 619) (.var 621)) := weakHead (weakHead (weakHead assumeHead))
        have f620 : Prov ΔL (PushRun (.num dX) (.var 610) .zero (.var 620)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
        have f619 : Prov ΔL (PushRun (.num dO) (.var 614) (.var 602) (.var 619)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have f618 : Prov ΔL (PushRun (.num dX) (.var 614) .zero (.var 618)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have f617 : Prov ΔL (PushRun (.num dO) (.var 614) .zero (.var 617)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have f616 : Prov ΔL (PushRun (.num dX) (.var 610) (.var 615) (.var 616)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have f615 : Prov ΔL (PushRun (.num dO) (.var 614) (.var 608) (.var 615)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have fAdd : Prov ΔL (.eq (.add (.var 610) (.var 614)) (.var 600)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        have fLe : Prov ΔL (.le (.var 610) (.var 600)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        have f613 : Prov ΔL (PushRun (.num dX) (.var 610) (push7 dP (.var 701)) (.var 613)) := hLift4 assumeHead
        have f612 : Prov ΔL _ := hLift4 (weakHead assumeHead)
        have fCons : Prov ΔL _ := hLift4 (weakHead (weakHead assumeHead))
        have fB : Prov ΔL _ := hLift4 (weakHead (weakHead (weakHead assumeHead)))
        have fTr : Prov ΔL guardTrace := hLift4 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        -- Extract fields from `fB`
        have fWa : Prov ΔL (IsWord (.var 601)) := andEL (andER fB)
        have fDp : Prov ΔL (Data7 (.var 602)) := andEL (andER (andER fB))
        have fOP0 : Prov ΔL (Push7 (.var 602) (push7 dE (.var 603)) (.var 608)) := andEL (andER (andER (andER fB)))
        have fOP : Prov ΔL (PushRun (.num dO) (.var 600) (.var 608) (.var 701)) := andEL (andER (andER (andER (andER fB))))
        have fSAcc : Prov ΔL (PushRun (.num dX) (.var 600) (.var 602) (.var 609)) := andEL (andER (andER (andER (andER (andER fB)))))
        have fDebt : Prov ΔL (Push7 (.var 609) (push7 dP .zero) (.var 606)) := andEL (andER (andER (andER (andER (andER (andER fB))))))
        have fBAcc : Prov ΔL (Blocks7 (.var 601) (.var 606)) := andEL (andER (andER (andER (andER (andER (andER (andER fB)))))))
        have fBds : Prov ΔL (Blocks7 (.var 700) (.var 702)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER fB))))))))
        have fPl : Prov ΔL (Plan (.var 600) (.var 601) (.var 700) (.var 604) (.var 605)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))
        have fBB : Prov ΔL (Blocks7 (.var 604) (.var 607)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB))))))))))
        have fBRem : Prov ΔL (Blocks7 (.var 605) (.var 704)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))))
        have fLE : Prov ΔL (Push7 (.var 607) (.var 603) (.var 703)) := andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))))
        -- `plan_elim_cons_le` → `604 = 601`, `605 = 700`, `607 = 606`, `704 = 702`
        have hPlLe := plan_elim_cons_le (tbv 600) (tbv 601) (tbv 610) (tbv 611) (tbv 604) (tbv 605) fLe
          (plan_congr (to900v 600) (to900v 601) (to900v 700) (to900v 604) (to900v 605)
            (to900v 600) (to900v 601) (to900 (termBelow_consT (tbv 610) (tbv 611))) (to900v 604) (to900v 605)
            (eqRefl _) (eqRefl _) (andEL fCons) (eqRefl _) (eqRefl _) fPl)
        have eBB : Prov ΔL (.eq (.var 607) (.var 606)) :=
          blocks7_unique (tbv 601) (tbv 607) (tbv 606) fWa
            (blocks7_congr (to900v 604) (to900v 607) (to900v 601) (to900v 607) (andEL hPlLe) (eqRefl _) fBB) fBAcc
        have eBRem : Prov ΔL (.eq (.var 702) (.var 704)) :=
          blocks7_unique (tbv 700) (tbv 702) (tbv 704) (andEL fB) fBds
            (blocks7_congr (to900v 605) (to900v 704) (to900v 700) (to900v 704) (eqTrans (andER hPlLe) (eqSymm (andEL fCons))) (eqRefl _) fBRem)
        have e623 : Prov ΔL (.eq (.var 623) (.var 701)) :=
          pushRun_unique (termBelow_num 800 dO) (tbv 600) (tbv 608) (tbv 623) (tbv 701)
            (pushRun_congr (to900 (termBelow_num 800 dO)) (to900 (termBelow_add (tbv 610) (tbv 614))) (to900v 608) (to900v 623)
              (to900 (termBelow_num 800 dO)) (to900v 600) (to900v 608) (to900v 623) (eqRefl _) fAdd (eqRefl _) (eqRefl _)
              (pushRun_add (termBelow_num 800 dO) (tbv 610) (tbv 614) (tbv 608) (tbv 615) (tbv 623) f615 f623)) fOP
        have e624 : Prov ΔL (.eq (.var 624) (.var 609)) :=
          pushRun_unique (termBelow_num 800 dX) (tbv 600) (tbv 602) (tbv 624) (tbv 609)
            (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 610) (tbv 614))) (to900v 602) (to900v 624)
              (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 602) (to900v 624) (eqRefl _) fAdd (eqRefl _) (eqRefl _)
              (pushRun_add (termBelow_num 800 dX) (tbv 610) (tbv 614) (tbv 602) (tbv 622) (tbv 624) f622 f624)) fSAcc
        -- Flights: `seek6_pa`, `compare_batch6_pa`, `atReach_L_to_R_push7 dP`, `low6_qFU_stop_pa arm_4_E`!
        have s1 := seek6_pa (hFrL 850 (Or.inr rfl)) (hFrL 35 (Or.inl ⟨by omega, by omega⟩)) (hFrL 36 (Or.inl ⟨by omega, by omega⟩)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩))
          (cbv 610) (cb_push7 dP (cbv 701)) (cbv 612) (cbv 613) (cbv 702) fTr (andER f612) f613
        have s2 := compare_batch6_pa (cbv 610) cb_zero cb_zero (cbv 615) (cb_push7 dP (cbv 612)) (cbv 701) (cbv 701) (cbv 613) (cbv 616) (cb_push7 dP (cbv 616)) (cbv 702) fTr
          (pushRun_congr (to900 (termBelow_num 800 dO)) (to900v 610) (to900v 615) (to900v 623) (to900 (termBelow_num 800 dO)) (to900v 610) (to900v 615) (to900v 701) (eqRefl _) (eqRefl _) (eqRefl _) e623 f623)
          (pushRun_zero (termBelow_num 800 dX) (tbv 701))
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 610) (to900 (termBelow_push7 dP (tbv 701))) (to900v 613)
            (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 610) tb0)) (to900 (termBelow_push7 dP (tbv 701))) (to900v 613) (eqRefl _) (eqSymm (addZero _)) (eqRefl _) (eqRefl _) f613)
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 610) (to900v 615) (to900v 616)
            (to900 (termBelow_num 800 dX)) (to900 (termBelow_add tb0 (tbv 610))) (to900v 615) (to900v 616) (eqRefl _) (eqSymm (zeroAdd _)) (eqRefl _) (eqRefl _) f616)
          (pushRun_zero (termBelow_num 800 dX) (termBelow_push7 dP (tbv 616))) (andER f612)
        have s3 := atReach_L_to_R_push7 (d := dP) (by decide) (hFrL 850 (Or.inr rfl)) (hFrL 35 (Or.inl ⟨by omega, by omega⟩))
          (hFrL 36 (Or.inl ⟨by omega, by omega⟩)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 616).1 (cbv 702).1
        -- Check `PreData7 621`, `Salvage7 621 609`, `Push7 621 (push7 dE 603) 616`, `Push7 609 (push7 dP 603) 703`
        have hPre617 : Prov ΔL (PreData7 (.var 617)) := pushRun_dO_preData7 (tbv 614) tb0 (tbv 617) preData7_nil f617
        have hPre619 : Prov ΔL (PreData7 (.var 619)) := pushRun_dO_preData7 (tbv 614) (tbv 602) (tbv 619) (data7_to_preData7 (tbv 602) fDp) f619
        have hD620 : Prov ΔL (Data7 (.var 620)) := pushRun_dX_data7 (tbv 610) tb0 (tbv 620) data7_nil f620
        have hP620_619 : Prov ΔL (Push7 (.var 620) (.var 619) (.var 621)) :=
          push7_pushRun (termBelow_num 800 dX) (tbv 610) (tbv 620) (tbv 619) (tbv 621) (zero_lt_num (by decide)) (num_lt_radix (by decide)) f620 f621
        have hPre621 : Prov ΔL (PreData7 (.var 621)) := push7_preData7 (tbv 620) (tbv 619) (tbv 621) (data7_to_preData7 (tbv 620) hD620) hPre619 hP620_619
        have hSal619 : Prov ΔL (Salvage7 (.var 619) (.var 622)) :=
          salvage7_push7 (tbv 617) (tbv 602) (tbv 618) (tbv 602) (tbv 619) (tbv 622) hPre617
            (salvage7_pushRun_dO (tbv 614) (tbv 617) (tbv 618) f617 f618) (salvage7_data7_id (tbv 602) fDp)
            (push7_pushRun (termBelow_num 800 dO) (tbv 614) (tbv 617) (tbv 602) (tbv 619) (zero_lt_num (by decide)) (num_lt_radix (by decide)) f617 f619)
            (push7_pushRun (termBelow_num 800 dX) (tbv 614) (tbv 618) (tbv 602) (tbv 622) (zero_lt_num (by decide)) (num_lt_radix (by decide)) f618 f622)
        have hSal621 : Prov ΔL (Salvage7 (.var 621) (.var 609)) :=
          salvage7_push7 (tbv 620) (tbv 619) (tbv 620) (tbv 622) (tbv 621) (tbv 609) (data7_to_preData7 (tbv 620) hD620)
            (salvage7_data7_id (tbv 620) hD620) hSal619 hP620_619
            (push7_pushRun (termBelow_num 800 dX) (tbv 610) (tbv 620) (tbv 622) (tbv 609) (zero_lt_num (by decide)) (num_lt_radix (by decide)) f620
              (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 610) (to900v 622) (to900v 624)
                (to900 (termBelow_num 800 dX)) (to900v 610) (to900v 622) (to900v 609) (eqRefl _) (eqRefl _) (eqRefl _) e624 f624))
        have hPushS : Prov ΔL (Push7 (.var 621) (push7 dE (.var 603)) (.var 616)) :=
          push7_pushRun_left (termBelow_num 800 dX) (tbv 610) (tbv 619) (tbv 621) (termBelow_push7 dE (tbv 603)) (tbv 615) (tbv 616)
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) f621
            (push7_pushRun_left (termBelow_num 800 dO) (tbv 614) (tbv 602) (tbv 619) (termBelow_push7 dE (tbv 603)) (tbv 608) (tbv 615)
              (zero_lt_num (by decide)) (num_lt_radix (by decide)) f619 fOP0 f615) f616
        have hPushE : Prov ΔL (Push7 (.var 609) (push7 dP (.var 603)) (.var 703)) :=
          push7_assoc_rev (tbv 609) (termBelow_push7 dP tb0) (tbv 603) (tbv 606) (termBelow_push7 dP (tbv 603)) (tbv 703)
            (pushRun_nz7 (termBelow_num 800 dX) (tbv 600) (tbv 602) (tbv 609) (zero_lt_num (by decide)) (num_lt_radix (by decide)) (data7_to_nz7 (tbv 602) fDp) fSAcc)
            (nz7_cons (termBelow_num 800 dP) tb0 (zero_lt_num (by decide)) (num_lt_radix (by decide)) nz7_nil)
            fDebt (push7_cons_num (by decide) (by decide) tb0 (tbv 603) (tbv 603) (push7_nil (tbv 603)))
            (push7_form_congr (to900v 607) (to900v 603) (to900v 703) (to900v 606) (to900v 603) (to900v 703) eBB (eqRefl _) (eqRefl _) fLE)
        have s4 := low6_qFU_stop_pa (stop := dE) (by decide) arm_4_E (cbv 621) (cbv 609) (cbv 603) (cbv 702) (cbv 616) (cbv 703)
          fTr hPre621 hSal621 hPushS hPushE
        have c12 := atReach_trans (hFrL 850 (Or.inr rfl)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 613) (termBelow_push7 dP (tbv 612))
          (termBelow_num 800 qFETCH) (termBelow_push7 dP (tbv 616)) (tbv 702) s1 s2
        have c13 := atReach_trans (hFrL 850 (Or.inr rfl)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (termBelow_push7 dP (tbv 616)) (tbv 702)
          (termBelow_num 800 qFETCH) (tbv 616) (termBelow_push7 dP (tbv 702)) c12 s3
        have c14 := atReach_trans (hFrL 850 (Or.inr rfl)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 616) (termBelow_push7 dP (tbv 702))
          (termBelow_num 800 qFETCH) (tbv 703) (termBelow_push7 dP (tbv 702)) c13 s4
        exact atReach_congr (hFrL 850 (Or.inr rfl)) (hFrL 37 (Or.inl ⟨by omega, by omega⟩))
          (clean_num qRESTORE) (cb_push7 dP (cbv 701)).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cb_push7 dP (cbv 702)).1
          (clean_num qRESTORE) (cb_push7 dP (cbv 701)).1 (cbv 702).1 (clean_num qFETCH) (cbv 703).1 (cb_push7 dP (cbv 704)).1
          (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (push7_congr dP eBRem) c14
      · -- Subcase `c < d` (`600 < 610`)
        let Δgt0 := Form.lt (.var 600) (.var 610) :: Δ4
        have hFrGt0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (614 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt0 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr4 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
        refine exE 614 (hFrGt0 614 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 614 (Or.inl ⟨by omega, by omega⟩))
          (subExists 614 (by simp [Term.vars]) (by simp [Term.vars]) (succLeOfLt assumeHead)) ?_
        let Δgt1 := Form.eq (.add (.succ (.var 600)) (.var 614)) (.var 610) :: Δgt0
        have hFrGt1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (615 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt1 := fun u hu =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrGt0 u (by omega))
        refine exE 615 (hFrGt1 615 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 615 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 615 (by decide) (termBelow_num 800 dX) (tbv 600) (tbv 608) ⟨not_mem_vars_num 615 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
        let Δgt2 := PushRun (.num dX) (.var 600) (.var 608) (.var 615) :: Δgt1
        have hFrGt2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (616 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt2 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFrGt1 u (by omega))
        refine exE 616 (hFrGt2 616 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 616 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 616 (by decide) (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 615))
            ⟨not_mem_vars_num 616 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt3 := PushRun (.num dX) (.var 614) (push7 dP (.var 615)) (.var 616) :: Δgt2
        have hFrGt3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (617 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt3 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt2 u (by omega))
        refine exE 617 (hFrGt3 617 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 617 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 617 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dP (tbv 612))
            ⟨not_mem_vars_num 617 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt4 := PushRun (.num dX) (.var 600) (push7 dP (.var 612)) (.var 617) :: Δgt3
        have hFrGt4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (618 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt4 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt3 u (by omega))
        refine exE 618 (hFrGt4 618 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 618 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 618 (by decide) (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 609))
            ⟨not_mem_vars_num 618 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt5 := PushRun (.num dX) (.var 614) (push7 dP (.var 609)) (.var 618) :: Δgt4
        have hFrGt5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (619 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt5 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt4 u (by omega))
        refine exE 619 (hFrGt5 619 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 619 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 619 (by decide) (termBelow_num 800 dO) (tbv 600) (termBelow_push7 dX (tbv 616))
            ⟨not_mem_vars_num 619 dO, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt6 := PushRun (.num dO) (.var 600) (push7 dX (.var 616)) (.var 619) :: Δgt5
        have hFrGt6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (620 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt6 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt5 u (by omega))
        refine exE 620 (hFrGt6 620 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 620 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 620 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dX (tbv 618))
            ⟨not_mem_vars_num 620 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt7 := PushRun (.num dX) (.var 600) (push7 dX (.var 618)) (.var 620) :: Δgt6
        have hFrGt7 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (621 ≤ u ∧ u ≤ 622) ∨ u = 850 → FreshInCtx u Δgt7 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt6 u (by omega))
        refine exE 621 (hFrGt7 621 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG0 621 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 621 (by decide) (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 606))
            ⟨not_mem_vars_num 621 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let Δgt8 := PushRun (.num dX) (.var 614) (push7 dP (.var 606)) (.var 621) :: Δgt7
        have hFrGt8 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 622 ∨ u = 850 → FreshInCtx u Δgt8 := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (hFrGt7 u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inr (Or.inr h)))
        refine exE 622 (hFrGt8 622 (Or.inr (Or.inl rfl))) (hG0 622 (Or.inl ⟨by omega, by omega⟩))
          (pushRun_total 622 (by decide) (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dX (tbv 621))
            ⟨not_mem_vars_num 622 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
        let ΔG := PushRun (.num dX) (.var 600) (push7 dX (.var 621)) (.var 622) :: Δgt8
        have hFrG : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ u = 850 → FreshInCtx u ΔG := fun u hu =>
          freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFrGt8 u (by omega))
        have hLift4 : ∀ {f : Form}, Prov Δ4 f → Prov ΔG f := fun h =>
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead h)))))))))
        have f622 : Prov ΔG (PushRun (.num dX) (.var 600) (push7 dX (.var 621)) (.var 622)) := assumeHead
        have f621 : Prov ΔG (PushRun (.num dX) (.var 614) (push7 dP (.var 606)) (.var 621)) := weakHead assumeHead
        have f620 : Prov ΔG (PushRun (.num dX) (.var 600) (push7 dX (.var 618)) (.var 620)) := weakHead (weakHead assumeHead)
        have f619 : Prov ΔG (PushRun (.num dO) (.var 600) (push7 dX (.var 616)) (.var 619)) := weakHead (weakHead (weakHead assumeHead))
        have f618 : Prov ΔG (PushRun (.num dX) (.var 614) (push7 dP (.var 609)) (.var 618)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
        have f617 : Prov ΔG (PushRun (.num dX) (.var 600) (push7 dP (.var 612)) (.var 617)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
        have f616 : Prov ΔG (PushRun (.num dX) (.var 614) (push7 dP (.var 615)) (.var 616)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have f615 : Prov ΔG (PushRun (.num dX) (.var 600) (.var 608) (.var 615)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have fAddS : Prov ΔG (.eq (.add (.succ (.var 600)) (.var 614)) (.var 610)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        have fLt : Prov ΔG (.lt (.var 600) (.var 610)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        have f613 : Prov ΔG (PushRun (.num dX) (.var 610) (push7 dP (.var 701)) (.var 613)) := hLift4 assumeHead
        have f612 : Prov ΔG _ := hLift4 (weakHead assumeHead)
        have fCons : Prov ΔG _ := hLift4 (weakHead (weakHead assumeHead))
        have fB : Prov ΔG _ := hLift4 (weakHead (weakHead (weakHead assumeHead)))
        have fIH : Prov ΔG IH := hLift4 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have fTr : Prov ΔG guardTrace := hLift4 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have fWa : Prov ΔG (IsWord (.var 601)) := andEL (andER fB)
        have fDp : Prov ΔG (Data7 (.var 602)) := andEL (andER (andER fB))
        have fOP0 : Prov ΔG (Push7 (.var 602) (push7 dE (.var 603)) (.var 608)) := andEL (andER (andER (andER fB)))
        have fOP : Prov ΔG (PushRun (.num dO) (.var 600) (.var 608) (.var 701)) := andEL (andER (andER (andER (andER fB))))
        have fSAcc : Prov ΔG (PushRun (.num dX) (.var 600) (.var 602) (.var 609)) := andEL (andER (andER (andER (andER (andER fB)))))
        have fDebt : Prov ΔG (Push7 (.var 609) (push7 dP .zero) (.var 606)) := andEL (andER (andER (andER (andER (andER (andER fB))))))
        have fBAcc : Prov ΔG (Blocks7 (.var 601) (.var 606)) := andEL (andER (andER (andER (andER (andER (andER (andER fB)))))))
        have fPl : Prov ΔG (Plan (.var 600) (.var 601) (.var 700) (.var 604) (.var 605)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))
        have fBB : Prov ΔG (Blocks7 (.var 604) (.var 607)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB))))))))))
        have fBRem : Prov ΔG (Blocks7 (.var 605) (.var 704)) := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))))
        have fLE : Prov ΔG (Push7 (.var 607) (.var 603) (.var 703)) := andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER fB)))))))))))
        have fAdd : Prov ΔG (.eq (.add (.var 600) (.succ (.var 614))) (.var 610)) :=
          eqTrans (addSucc _ _) (eqTrans (eqSymm (succAdd _ _)) fAddS)
        have fPlNext : Prov ΔG (Plan (.var 600) (consT (.var 610) (.var 601)) (.var 611) (.var 604) (.var 605)) :=
          plan_elim_cons_gt (tbv 600) (tbv 601) (tbv 610) (tbv 611) (tbv 604) (tbv 605) fLt
            (plan_congr (to900v 600) (to900v 601) (to900v 700) (to900v 604) (to900v 605)
              (to900v 600) (to900v 601) (to900 (termBelow_consT (tbv 610) (tbv 611))) (to900v 604) (to900v 605)
              (eqRefl _) (eqRefl _) (andEL fCons) (eqRefl _) (eqRefl _) fPl)
        -- Flights: `seek6_pa`, `compare_batch6_pa`, `L_to_R_push7 dX`, `high_turn6_pa`, IH!
        have s1 := seek6_pa (hFrG 850 (Or.inr rfl)) (hFrG 35 (Or.inl ⟨by omega, by omega⟩)) (hFrG 36 (Or.inl ⟨by omega, by omega⟩)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩))
          (cbv 610) (cb_push7 dP (cbv 701)) (cbv 612) (cbv 613) (cbv 702) fTr (andER f612) f613
        have s2 := compare_batch6_pa (cbv 600) cb_zero (cb_succ (cbv 614)) (cbv 608) (cb_push7 dP (cbv 612))
          (cbv 701) (cbv 701) (cbv 613) (cbv 615) (cb_push7 dX (cbv 616)) (cbv 617) fTr fOP
          (pushRun_zero (termBelow_num 800 dX) (tbv 701))
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 610) (to900 (termBelow_push7 dP (tbv 701))) (to900v 613)
            (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 600) (termBelow_succ (tbv 614)))) (to900 (termBelow_push7 dP (tbv 701))) (to900v 613)
            (eqRefl _) (eqSymm fAdd) (eqRefl _) (eqRefl _) f613)
          (pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 600) (to900v 608) (to900v 615)
            (to900 (termBelow_num 800 dX)) (to900 (termBelow_add tb0 (tbv 600))) (to900v 608) (to900v 615)
            (eqRefl _) (eqSymm (zeroAdd _)) (eqRefl _) (eqRefl _) f615)
          (pushRun_succ (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 615)) (tbv 616) f616) f617
        have s3 := atReach_L_to_R_push7 (d := dX) (by decide) (hFrG 850 (Or.inr rfl)) (hFrG 35 (Or.inl ⟨by omega, by omega⟩))
          (hFrG 36 (Or.inl ⟨by omega, by omega⟩)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 616).1 (cbv 617).1
        have hD618 : Prov ΔG (Data7 (.var 618)) :=
          pushRun_dX_data7 (tbv 614) (termBelow_push7 dP (tbv 609)) (tbv 618)
            (data7_cons_P (tbv 609) (pushRun_dX_data7 (tbv 600) (tbv 602) (tbv 609) fDp fSAcc)) f618
        have hP618_616 : Prov ΔG (Push7 (.var 618) (push7 dE (.var 603)) (.var 616)) :=
          push7_pushRun_left (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 609)) (tbv 618)
            (termBelow_push7 dE (tbv 603)) (termBelow_push7 dP (tbv 615)) (tbv 616)
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) f618
            (push7_cons_num (by decide) (by decide) (tbv 609) (termBelow_push7 dE (tbv 603)) (tbv 615)
              (push7_pushRun_left (termBelow_num 800 dX) (tbv 600) (tbv 602) (tbv 609) (termBelow_push7 dE (tbv 603)) (tbv 608) (tbv 615)
                (zero_lt_num (by decide)) (num_lt_radix (by decide)) fSAcc fOP0 f615)) f616
        have s4 := high_turn6_pa (cbv 600) (cbv 618) (cbv 603) (cbv 612) (cbv 617) (cbv 616) (cbv 619)
          fTr hD618 hP618_616 f617 f619
        -- Debt invariant & `Blocks7 (consT 610 601) 622` for IH!
        have hDebtNext : Prov ΔG (Push7 (.var 620) (push7 dP .zero) (.var 622)) :=
          push7_pushRun_left (termBelow_num 800 dX) (tbv 600) (termBelow_push7 dX (tbv 618)) (tbv 620)
            (termBelow_push7 dP tb0) (termBelow_push7 dX (tbv 621)) (tbv 622)
            (zero_lt_num (by decide)) (num_lt_radix (by decide)) f620
            (push7_cons_num (by decide) (by decide) (tbv 618) (termBelow_push7 dP tb0) (tbv 621)
              (push7_pushRun_left (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 609)) (tbv 618)
                (termBelow_push7 dP tb0) (termBelow_push7 dP (tbv 606)) (tbv 621)
                (zero_lt_num (by decide)) (num_lt_radix (by decide)) f618
                (push7_cons_num (by decide) (by decide) (tbv 609) (termBelow_push7 dP tb0) (tbv 606) fDebt) f621)) f622
        have hBAccNext : Prov ΔG (Blocks7 (consT (.var 610) (.var 601)) (.var 622)) :=
          blocks7_cons (tbv 610) (tbv 601) (tbv 606) (tbv 622) fBAcc
            (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_add (tbv 600) (termBelow_succ (tbv 614))))
              (to900 (termBelow_push7 dP (tbv 606))) (to900v 622)
              (to900 (termBelow_num 800 dX)) (to900v 610) (to900 (termBelow_push7 dP (tbv 606))) (to900v 622)
              (eqRefl _) fAdd (eqRefl _) (eqRefl _)
              (pushRun_add (termBelow_num 800 dX) (tbv 600) (termBelow_succ (tbv 614)) (termBelow_push7 dP (tbv 606)) (termBelow_push7 dX (tbv 621)) (tbv 622)
                (pushRun_succ (termBelow_num 800 dX) (tbv 614) (termBelow_push7 dP (tbv 606)) (tbv 621) f621) f622))
        have hlt : Prov ΔG (.lt (.var 611) (.var 700)) :=
          ltRwR (.var 611) (eqSymm (andEL fCons)) (cons_tail_lt (.var 610) (.var 611))
        have hIH_inst := inst_ball4_clean F hFS hFFV (fun _ _ _ _ _ v hv s => hFSub _ _ _ _ _ v (by omega) s)
          (cbv 611) (cbv 619) (cbv 612) (cbv 703) (cbv 704) fIH hlt
        have s5 := impE hIH_inst (planHyp_intro (tbv 611) (tbv 619) (tbv 612) (tbv 703) (tbv 704)
          (tbv 600) (termBelow_consT (tbv 610) (tbv 601)) (termBelow_push7 dX (tbv 618)) (tbv 603) (tbv 604)
          (tbv 605) (tbv 622) (tbv 607) (termBelow_push7 dX (tbv 616)) (tbv 620)
          (andI (andER fCons) (andI (isWord_cons (tbv 610) (tbv 601) fWa) (andI (data7_cons_X (tbv 618) hD618)
            (andI (push7_cons_num (by decide) (by decide) (tbv 618) (termBelow_push7 dE (tbv 603)) (tbv 616) hP618_616)
              (andI f619 (andI f620 (andI hDebtNext (andI hBAccNext (andI (andEL f612) (andI fPlNext (andI fBB (andI fBRem fLE)))))))))))))
        have c12 := atReach_trans (hFrG 850 (Or.inr rfl)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 613) (termBelow_push7 dP (tbv 612))
          (termBelow_num 800 qFETCH) (termBelow_push7 dX (tbv 616)) (tbv 617) s1 s2
        have c13 := atReach_trans (hFrG 850 (Or.inr rfl)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (termBelow_push7 dX (tbv 616)) (tbv 617)
          (termBelow_num 800 qFETCH) (tbv 616) (termBelow_push7 dX (tbv 617)) c12 s3
        have c14 := atReach_trans (hFrG 850 (Or.inr rfl)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qFETCH) (tbv 616) (termBelow_push7 dX (tbv 617))
          (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 619)) (tbv 612) c13 s4
        exact atReach_trans (hFrG 850 (Or.inr rfl)) (hFrG 37 (Or.inl ⟨by omega, by omega⟩))
          (cb_num qRESTORE) (cb_push7 dP (cbv 701)) (cbv 702) (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 619)) (tbv 612)
          (termBelow_num 800 qFETCH) (tbv 703) (termBelow_push7 dP (tbv 704)) c14 s5
  ) hds hoP hr hlE hbR hTr
  exact impE hAll (planHyp_intro hds.2 hoP.2 hr.2 hlE.2 hbR.2 hc.2 ha.2 hp.2 hbk.2 hB.2 hrm.2 hbA.2 hbB.2 ho0.2 hsA.2
    (andI hWds (andI hWa (andI hDp (andI hOP0 (andI hOP (andI hSAcc (andI hDebt (andI hBAcc (andI hR (andI hPlan (andI hBB (andI hBRem hLE)))))))))))))

/-! ## 3. Main Exports: `CutStepResult`, `positive_cut_step`, `positive_guard_cut`, `initExtracted_to_atRow` -/

/-- Canonical next-cut witness bundle with strict trace progress (`t < tNext`) and next `qFETCH` row. -/
def cutStepBody (t W wNext wNext0 WNext posTape tNext : Term) : Form :=
  .and (nextCutBody W posTape wNext wNext0 WNext)
    (.and (.lt t tNext) (AtRow tNext (.num qFETCH) .zero (push7 dG posTape)))

/-- Existential next-cut package (`934=wNext, 935=wNext0, 936=WNext, 937=posTape, 938=tNext`). -/
def CutStepResult (t W : Term) : Form :=
  .ex 934 (.ex 935 (.ex 936 (.ex 937 (.ex 938
    (cutStepBody t W (.var 934) (.var 935) (.var 936) (.var 937) (.var 938))))))

theorem cutStepBody_safe (t W wNext wNext0 WNext posTape tNext : Term) (v : Nat) (s : Term)
    (hs11 : 11 ∉ s.vars) (hsOut : TermOutside 800 934 s) :
    SafeSubst v s (cutStepBody t W wNext wNext0 WNext posTape tNext) :=
  ⟨safe_of_boundIn_outside (nextCutBody_boundIn _ _ _ _ _) hsOut,
   trivial, safeSubst_atRow v s _ _ _ _ hs11⟩

theorem cutStepBody_subst (t W wNext wNext0 WNext posTape tNext : Term)
    (v : Nat) (hv : (12 ≤ v ∧ v < 800) ∨ 934 ≤ v) (s : Term) :
    (cutStepBody t W wNext wNext0 WNext posTape tNext).subst v s =
      cutStepBody (t.subst v s) (W.subst v s) (wNext.subst v s) (wNext0.subst v s)
        (WNext.subst v s) (posTape.subst v s) (tNext.subst v s) := by
  have hv12 : 12 ≤ v := by omega
  have hvN : v < 800 ∨ 934 ≤ v := by omega
  simp only [cutStepBody, Form.and, Form.subst, nextCutBody_subst _ _ _ _ _ v hvN,
    subst_atRow v s _ _ _ _ hv12, push7_subst, term_subst_num, Term.subst]

theorem cutStepBody_not_free {u : Nat} {t W wNext wNext0 WNext posTape tNext : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hW : u ∉ W.vars) (hwn : u ∉ wNext.vars)
    (hwn0 : u ∉ wNext0.vars) (hWN : u ∉ WNext.vars) (hp : u ∉ posTape.vars) (htN : u ∉ tNext.vars) :
    u ∉ (cutStepBody t W wNext wNext0 WNext posTape tNext).freeVars :=
  not_mem_freeVars_and
    (not_mem_freeVars_and (isWord_not_free hwn)
      (not_mem_freeVars_and (isWord_not_free hWN)
        (not_mem_freeVars_and (rev_not_free hwn hWN)
          (not_mem_freeVars_and (app_not_free hwn (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hwn0)
            (not_mem_freeVars_and (blocks7_not_free hwn0 hp) (candStepWorm_not_free hW hWN))))))
    (not_mem_freeVars_and (not_mem_freeVars_lt ht htN)
      (not_mem_freeVars_atRow hlo htN (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (not_mem_push7 hp)))

theorem cutStepResult_safe (t W : Term) (v : Nat) (s : Term)
    (hs11 : 11 ∉ s.vars) (hsOut : TermOutside 800 939 s) :
    SafeSubst v s (CutStepResult t W) := by
  have hOut34 : TermOutside 800 934 s := fun u hu => (hsOut u hu).elim Or.inl (fun h => Or.inr (by omega))
  have hnm : ∀ y, 934 ≤ y → y < 939 → y ∉ s.vars := fun y h1 h2 hm => by rcases hsOut y hm with h | h <;> omega
  unfold CutStepResult
  exact Or.inr ⟨hnm 934 (by omega) (by omega), Or.inr ⟨hnm 935 (by omega) (by omega),
    Or.inr ⟨hnm 936 (by omega) (by omega), Or.inr ⟨hnm 937 (by omega) (by omega),
      Or.inr ⟨hnm 938 (by omega) (by omega), cutStepBody_safe _ _ _ _ _ _ _ v s hs11 hOut34⟩⟩⟩⟩⟩

theorem cutStepResult_subst (t W : Term) (v : Nat) (hv : (12 ≤ v ∧ v < 800) ∨ 939 ≤ v) (s : Term) :
    (CutStepResult t W).subst v s = CutStepResult (t.subst v s) (W.subst v s) := by
  unfold CutStepResult
  simp only [Form.ex, Form.subst, show (934:Nat)≠v by omega, show (935:Nat)≠v by omega,
    show (936:Nat)≠v by omega, show (937:Nat)≠v by omega, show (938:Nat)≠v by omega, ↓reduceIte,
    cutStepBody_subst _ _ _ _ _ _ _ v (by omega), Term.subst]

theorem cutStepResult_not_free {u : Nat} {t W : Term}
    (hlo : 8 ≤ u) (ht : u ∉ t.vars) (hW : u ∉ W.vars) :
    u ∉ (CutStepResult t W).freeVars := by
  unfold CutStepResult
  by_cases h34 : u = 934; · subst h34; exact not_mem_freeVars_ex_self 934 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h35 : u = 935; · subst h35; exact not_mem_freeVars_ex_self 935 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h36 : u = 936; · subst h36; exact not_mem_freeVars_ex_self 936 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h37 : u = 937; · subst h37; exact not_mem_freeVars_ex_self 937 _
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h38 : u = 938; · subst h38; exact not_mem_freeVars_ex_self 938 _
  exact not_mem_freeVars_ex (Or.inr (cutStepBody_not_free hlo ht hW
    (by simp [Term.vars, h34]) (by simp [Term.vars, h35]) (by simp [Term.vars, h36])
    (by simp [Term.vars, h37]) (by simp [Term.vars, h38])))

theorem cutStepResult_intro {Γ : List Form} {t W wNext wNext0 WNext posTape tNext : Term}
    (ht : TermOutside 800 939 t) (hW : TermBelow 800 W)
    (hwn : TermBelow 800 wNext) (hwn0 : TermBelow 800 wNext0) (hWN : TermBelow 800 WNext)
    (hp : TermBelow 800 posTape) (htN : TermBelow 800 tNext)
    (hwn11 : 11 ∉ wNext.vars) (hwn011 : 11 ∉ wNext0.vars) (hWN11 : 11 ∉ WNext.vars)
    (hp11 : 11 ∉ posTape.vars) (htN11 : 11 ∉ tNext.vars)
    (hBody : Prov Γ (cutStepBody t W wNext wNext0 WNext posTape tNext)) :
    Prov Γ (CutStepResult t W) := by
  have nfT : ∀ v s, 934 ≤ v → v < 939 → t.subst v s = t := fun v s h1 h2 =>
    term_subst_of_not_free t v s (fun hm => by rcases ht v hm with h | h <;> omega)
  have nfB : ∀ {a : Term} (v : Nat) (s : Term), TermBelow 800 a → 800 ≤ v → a.subst v s = a :=
    fun v s ha hv => term_subst_of_not_free _ v s (termBelow_not_mem ha hv)
  have outB : ∀ {a : Term}, TermBelow 800 a → TermOutside 800 934 a := fun ha u hu => Or.inl (ha u hu)
  unfold CutStepResult
  refine exI 934 wNext _ (Or.inr ⟨termBelow_not_mem hwn (by omega), Or.inr ⟨termBelow_not_mem hwn (by omega),
    Or.inr ⟨termBelow_not_mem hwn (by omega), Or.inr ⟨termBelow_not_mem hwn (by omega),
      cutStepBody_safe _ _ _ _ _ _ _ 934 wNext hwn11 (outB hwn)⟩⟩⟩⟩) ?_
  simp only [Form.ex, Form.subst, show (935:Nat)≠934 by decide, show (936:Nat)≠934 by decide,
    show (937:Nat)≠934 by decide, show (938:Nat)≠934 by decide, ↓reduceIte,
    cutStepBody_subst _ _ _ _ _ _ _ 934 (Or.inr (by decide)), Term.subst,
    nfT 934 wNext (by omega) (by omega), nfB 934 wNext hW (by omega)]
  refine exI 935 wNext0 _ (Or.inr ⟨termBelow_not_mem hwn0 (by omega), Or.inr ⟨termBelow_not_mem hwn0 (by omega),
    Or.inr ⟨termBelow_not_mem hwn0 (by omega), cutStepBody_safe _ _ _ _ _ _ _ 935 wNext0 hwn011 (outB hwn0)⟩⟩⟩) ?_
  simp only [Form.subst, show (936:Nat)≠935 by decide, show (937:Nat)≠935 by decide,
    show (938:Nat)≠935 by decide, ↓reduceIte, cutStepBody_subst _ _ _ _ _ _ _ 935 (Or.inr (by decide)), Term.subst,
    nfT 935 wNext0 (by omega) (by omega), nfB 935 wNext0 hW (by omega), nfB 935 wNext0 hwn (by omega)]
  refine exI 936 WNext _ (Or.inr ⟨termBelow_not_mem hWN (by omega), Or.inr ⟨termBelow_not_mem hWN (by omega),
    cutStepBody_safe _ _ _ _ _ _ _ 936 WNext hWN11 (outB hWN)⟩⟩) ?_
  simp only [Form.subst, show (937:Nat)≠936 by decide, show (938:Nat)≠936 by decide, ↓reduceIte,
    cutStepBody_subst _ _ _ _ _ _ _ 936 (Or.inr (by decide)), Term.subst,
    nfT 936 WNext (by omega) (by omega), nfB 936 WNext hW (by omega), nfB 936 WNext hwn (by omega), nfB 936 WNext hwn0 (by omega)]
  refine exI 937 posTape _ (Or.inr ⟨termBelow_not_mem hp (by omega),
    cutStepBody_safe _ _ _ _ _ _ _ 937 posTape hp11 (outB hp)⟩) ?_
  simp only [Form.subst, show (938:Nat)≠937 by decide, ↓reduceIte,
    cutStepBody_subst _ _ _ _ _ _ _ 937 (Or.inr (by decide)), Term.subst,
    nfT 937 posTape (by omega) (by omega), nfB 937 posTape hW (by omega), nfB 937 posTape hwn (by omega),
    nfB 937 posTape hwn0 (by omega), nfB 937 posTape hWN (by omega)]
  refine exI 938 tNext _ (cutStepBody_safe _ _ _ _ _ _ _ 938 tNext htN11 (outB htN)) ?_
  simpa only [cutStepBody_subst _ _ _ _ _ _ _ 938 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    nfT 938 tNext (by omega) (by omega), nfB 938 tNext hW (by omega), nfB 938 tNext hwn (by omega),
    nfB 938 tNext hwn0 (by omega), nfB 938 tNext hWN (by omega), nfB 938 tNext hp (by omega)] using hBody

theorem cutStepResult_elim {Γ : List Form} (wV w0V WV posV tV : Nat) {t W : Term} {G : Form}
    (hwV : 40 ≤ wV ∧ wV < 800) (hw0V : 40 ≤ w0V ∧ w0V < 800) (hWV : 40 ≤ WV ∧ WV < 800)
    (hposV : 40 ≤ posV ∧ posV < 800) (htV : 40 ≤ tV ∧ tV < 800)
    (h12 : wV ≠ w0V) (h13 : wV ≠ WV) (h14 : wV ≠ posV) (h15 : wV ≠ tV)
    (h23 : w0V ≠ WV) (h24 : w0V ≠ posV) (h25 : w0V ≠ tV)
    (h34 : WV ≠ posV) (h35 : WV ≠ tV) (h45 : posV ≠ tV)
    (ht : CleanBelow t) (hW : CleanBelow W)
    (hNotIn : ∀ u, (u = wV ∨ u = w0V ∨ u = WV ∨ u = posV ∨ u = tV) → u ∉ t.vars ∧ u ∉ W.vars)
    (hFr1 : FreshInCtx wV Γ) (hFr2 : FreshInCtx w0V Γ) (hFr3 : FreshInCtx WV Γ)
    (hFr4 : FreshInCtx posV Γ) (hFr5 : FreshInCtx tV Γ)
    (hG1 : wV ∉ G.freeVars) (hG2 : w0V ∉ G.freeVars) (hG3 : WV ∉ G.freeVars)
    (hG4 : posV ∉ G.freeVars) (hG5 : tV ∉ G.freeVars)
    (hR : Prov Γ (CutStepResult t W))
    (hCont : Prov (cutStepBody t W (.var wV) (.var w0V) (.var WV) (.var posV) (.var tV) :: Γ) G) :
    Prov Γ G := by
  have hRename : Prov [] (.imp (CutStepResult t W)
      (.ex wV (.ex w0V (.ex WV (.ex posV (.ex tV
        (cutStepBody t W (.var wV) (.var w0V) (.var WV) (.var posV) (.var tV)))))))) := by
    let tgt := Form.ex wV (.ex w0V (.ex WV (.ex posV (.ex tV
      (cutStepBody t W (.var wV) (.var w0V) (.var WV) (.var posV) (.var tV))))))
    have nfB : ∀ {a : Term} (v : Nat) (s : Term), TermBelow 800 a → 800 ≤ v → a.subst v s = a :=
      fun v s ha hv => term_subst_of_not_free _ v s (termBelow_not_mem ha hv)
    have nEx : ∀ {x u : Nat} {f : Form}, u ∉ f.freeVars → u ∉ (Form.ex x f).freeVars := fun h => not_mem_freeVars_ex (Or.inr h)
    have nv : ∀ {a u : Nat}, a ≠ u → u ∉ (Term.var a).vars := fun h => by simp [Term.vars, Ne.symm h]
    have hTgt_hi : ∀ u, 934 ≤ u → u ≤ 938 → u ∉ tgt.freeVars := fun u h1 h2 =>
      nEx (nEx (nEx (nEx (nEx (cutStepBody_not_free (by omega)
        (termBelow_not_mem ht.2 (by omega)) (termBelow_not_mem hW.2 (by omega))
        (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
    have hFrHi : ∀ u, 934 ≤ u → u ≤ 938 → FreshInCtx u [CutStepResult t W] := fun u h1 h2 =>
      freshInCtx_cons (cutStepResult_not_free (by omega) (termBelow_not_mem ht.2 (by omega)) (termBelow_not_mem hW.2 (by omega))) (freshInCtx_nil _)
    have hFrLow : ∀ u, (u = wV ∨ u = w0V ∨ u = WV ∨ u = posV ∨ u = tV) → FreshInCtx u [CutStepResult t W] := fun u hu =>
      freshInCtx_cons (cutStepResult_not_free (by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega) (hNotIn u hu).1 (hNotIn u hu).2) (freshInCtx_nil _)
    have hTgtLow : ∀ u, (u = wV ∨ u = w0V ∨ u = WV ∨ u = posV ∨ u = tV) → u ∉ tgt.freeVars := fun u hu => by
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact not_mem_freeVars_ex_self u _
      · exact nEx (not_mem_freeVars_ex_self u _)
      · exact nEx (nEx (not_mem_freeVars_ex_self u _))
      · exact nEx (nEx (nEx (not_mem_freeVars_ex_self u _)))
      · exact nEx (nEx (nEx (nEx (not_mem_freeVars_ex_self u _))))
    have hBnf : ∀ u t0 t1 t2 t3 t4, (u = wV ∨ u = w0V ∨ u = WV ∨ u = posV ∨ u = tV) →
        u ∉ t0.vars → u ∉ t1.vars → u ∉ t2.vars → u ∉ t3.vars → u ∉ t4.vars →
        u ∉ (cutStepBody t W t0 t1 t2 t3 t4).freeVars := fun u _ _ _ _ _ hu a0 a1 a2 a3 a4 =>
      cutStepBody_not_free (by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega) (hNotIn u hu).1 (hNotIn u hu).2 a0 a1 a2 a3 a4
    have outV : ∀ {u : Nat}, u < 800 → TermOutside 800 934 (.var u) := fun hu => fun z hz => Or.inl (termBelow_var hu z hz)
    refine impI ?_
    refine exE_below_eq wV 934 (assumeHead : Prov [CutStepResult t W] (CutStepResult t W))
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        Or.inr ⟨by simp [Term.vars]; omega, cutStepBody_safe _ _ _ _ _ _ _ 934 (.var wV) (by simp [Term.vars]; omega) (outV hwV.2)⟩⟩⟩⟩)
      (by simp only [Form.ex, Form.subst, show (935:Nat)≠934 by decide, show (936:Nat)≠934 by decide, show (937:Nat)≠934 by decide, show (938:Nat)≠934 by decide, ↓reduceIte,
            cutStepBody_subst _ _ _ _ _ _ _ 934 (Or.inr (by decide)), Term.subst, nfB 934 _ ht.2 (by omega), nfB 934 _ hW.2 (by omega)]; rfl)
      (hFrHi 934 (by omega) (by omega)) (hTgt_hi 934 (by omega) (by omega))
      (hFrLow wV (Or.inl rfl))
      (nEx (nEx (nEx (nEx (hBnf wV _ _ _ _ _ (Or.inl rfl) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega)))))))
      (hTgtLow wV (Or.inl rfl)) (by omega) ?_
    have e1 : ∀ u, (u = w0V ∨ u = WV ∨ u = posV ∨ u = tV) →
        u ∉ (Form.ex 935 (.ex 936 (.ex 937 (.ex 938 (cutStepBody t W (.var wV) (.var 935) (.var 936) (.var 937) (.var 938)))))).freeVars := fun u hu =>
      nEx (nEx (nEx (nEx (hBnf u _ _ _ _ _ (Or.inr hu)
        (nv (by rcases hu with rfl | rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl | rfl <;> omega))))))
    refine exE_below_eq w0V 935 assumeHead
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        cutStepBody_safe _ _ _ _ _ _ _ 935 (.var w0V) (by simp [Term.vars]; omega) (outV hw0V.2)⟩⟩⟩)
      (by simp only [Form.subst, show (936:Nat)≠935 by decide, show (937:Nat)≠935 by decide, show (938:Nat)≠935 by decide,
            show wV ≠ 935 by omega, ↓reduceIte, cutStepBody_subst _ _ _ _ _ _ _ 935 (Or.inr (by decide)), Term.subst,
            nfB 935 _ ht.2 (by omega), nfB 935 _ hW.2 (by omega)]; rfl)
      (freshInCtx_cons (not_mem_freeVars_ex_self 935 _) (hFrHi 935 (by omega) (by omega))) (hTgt_hi 935 (by omega) (by omega))
      (freshInCtx_cons (e1 w0V (Or.inl rfl)) (hFrLow w0V (Or.inr (Or.inl rfl))))
      (nEx (nEx (nEx (hBnf w0V _ _ _ _ _ (Or.inr (Or.inl rfl)) (nv h12) (nv (by omega)) (nv (by omega)) (nv (by omega)) (nv (by omega))))))
      (hTgtLow w0V (Or.inr (Or.inl rfl))) (by omega) ?_
    have e2 : ∀ u, (u = WV ∨ u = posV ∨ u = tV) →
        u ∉ (Form.ex 936 (.ex 937 (.ex 938 (cutStepBody t W (.var wV) (.var w0V) (.var 936) (.var 937) (.var 938))))).freeVars := fun u hu =>
      nEx (nEx (nEx (hBnf u _ _ _ _ _ (Or.inr (Or.inr hu))
        (nv (by rcases hu with rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl | rfl <;> omega)))))
    refine exE_below_eq WV 936 assumeHead
      (Or.inr ⟨by simp [Term.vars]; omega, Or.inr ⟨by simp [Term.vars]; omega,
        cutStepBody_safe _ _ _ _ _ _ _ 936 (.var WV) (by simp [Term.vars]; omega) (outV hWV.2)⟩⟩)
      (by simp only [Form.subst, show (937:Nat)≠936 by decide, show (938:Nat)≠936 by decide,
            show wV ≠ 936 by omega, show w0V ≠ 936 by omega, ↓reduceIte,
            cutStepBody_subst _ _ _ _ _ _ _ 936 (Or.inr (by decide)), Term.subst,
            nfB 936 _ ht.2 (by omega), nfB 936 _ hW.2 (by omega)]; rfl)
      (freshInCtx_cons (not_mem_freeVars_ex_self 936 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 936 _)) (hFrHi 936 (by omega) (by omega))))
      (hTgt_hi 936 (by omega) (by omega))
      (freshInCtx_cons (e2 WV (Or.inl rfl)) (freshInCtx_cons (e1 WV (Or.inr (Or.inl rfl))) (hFrLow WV (Or.inr (Or.inr (Or.inl rfl))))))
      (nEx (nEx (hBnf WV _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (nv h13) (nv h23) (nv (by omega)) (nv (by omega)) (nv (by omega)))))
      (hTgtLow WV (Or.inr (Or.inr (Or.inl rfl)))) (by omega) ?_
    have e3 : ∀ u, (u = posV ∨ u = tV) →
        u ∉ (Form.ex 937 (.ex 938 (cutStepBody t W (.var wV) (.var w0V) (.var WV) (.var 937) (.var 938)))).freeVars := fun u hu =>
      nEx (nEx (hBnf u _ _ _ _ _ (Or.inr (Or.inr (Or.inr hu)))
        (nv (by rcases hu with rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl <;> omega))
        (nv (by rcases hu with rfl | rfl <;> omega))))
    refine exE_below_eq posV 937 assumeHead
      (Or.inr ⟨by simp [Term.vars]; omega, cutStepBody_safe _ _ _ _ _ _ _ 937 (.var posV) (by simp [Term.vars]; omega) (outV hposV.2)⟩)
      (by simp only [Form.subst, show (938:Nat)≠937 by decide, show wV ≠ 937 by omega, show w0V ≠ 937 by omega, show WV ≠ 937 by omega, ↓reduceIte,
            cutStepBody_subst _ _ _ _ _ _ _ 937 (Or.inr (by decide)), Term.subst,
            nfB 937 _ ht.2 (by omega), nfB 937 _ hW.2 (by omega)]; rfl)
      (freshInCtx_cons (not_mem_freeVars_ex_self 937 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 937 _))
        (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 937 _))) (hFrHi 937 (by omega) (by omega)))))
      (hTgt_hi 937 (by omega) (by omega))
      (freshInCtx_cons (e3 posV (Or.inl rfl)) (freshInCtx_cons (e2 posV (Or.inr (Or.inl rfl)))
        (freshInCtx_cons (e1 posV (Or.inr (Or.inr (Or.inl rfl)))) (hFrLow posV (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (nEx (hBnf posV _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (nv h14) (nv h24) (nv h34) (nv (by omega)) (nv (by omega))))
      (hTgtLow posV (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by omega) ?_
    have e4 : tV ∉ (Form.ex 938 (cutStepBody t W (.var wV) (.var w0V) (.var WV) (.var posV) (.var 938))).freeVars :=
      nEx (hBnf tV _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (nv h15) (nv h25) (nv h35) (nv h45) (nv (by omega)))
    refine exE_below_eq tV 938 assumeHead
      (cutStepBody_safe _ _ _ _ _ _ _ 938 (.var tV) (by simp [Term.vars]; omega) (outV htV.2))
      (by simp only [cutStepBody_subst _ _ _ _ _ _ _ 938 (Or.inr (by decide)), Term.subst,
            show wV ≠ 938 by omega, show w0V ≠ 938 by omega, show WV ≠ 938 by omega, show posV ≠ 938 by omega, ↓reduceIte,
            nfB 938 _ ht.2 (by omega), nfB 938 _ hW.2 (by omega)]; rfl)
      (freshInCtx_cons (not_mem_freeVars_ex_self 938 _) (freshInCtx_cons (nEx (not_mem_freeVars_ex_self 938 _))
        (freshInCtx_cons (nEx (nEx (not_mem_freeVars_ex_self 938 _)))
          (freshInCtx_cons (nEx (nEx (nEx (not_mem_freeVars_ex_self 938 _)))) (hFrHi 938 (by omega) (by omega))))))
      (hTgt_hi 938 (by omega) (by omega))
      (freshInCtx_cons e4 (freshInCtx_cons (e3 tV (Or.inr rfl)) (freshInCtx_cons (e2 tV (Or.inr (Or.inr rfl)))
        (freshInCtx_cons (e1 tV (Or.inr (Or.inr (Or.inr rfl)))) (hFrLow tV (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      (hBnf tV _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (nv h15) (nv h25) (nv h35) (nv h45) (nv (by omega)))
      (hTgtLow tV (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by omega) ?_
    exact exI_self wV _ (exI_self w0V _ (exI_self WV _ (exI_self posV _ (exI_self tV _ assumeHead))))
  have hEx := impE (ofDerives (Γ := Γ) hRename) hR
  refine exE5 wV w0V WV posV tV hFr1 hFr2 hFr3 hFr4 hFr5 hG1 hG2 hG3 hG4 hG5 hEx ?_
  exact impE (weakHead (impI hCont)) assumeHead

private def posCutForm (w W w0 tape : Term) : Form :=
  .imp (IsWord w) (.imp (Rev w W) (.imp (.neg (AllZero W))
    (.imp (App w (consT .zero .zero) w0) (.imp (Blocks7 w0 tape)
      (.all 940 (.imp (AtRow (.var 940) (.num qFETCH) .zero (push7 dG tape))
                      (CutStepResult (.var 940) W)))))))

/-- Full positive-cut simulation step for `SeededUnaryEntry.guard` inside `BeeperPA.Spec.PA`:
    from any canonical non-all-zero cut `(w, W, w0, tape)` at `AtRow t qFETCH 0 (dG :: tape)`,
    executes `strip6 → plan_sound6 → paid_path6 → unpaid_path6 → L_to_R_zero` and applies
    `positive_canonical_pa` to produce `CutStepResult t W`. -/
theorem positive_cut_step {Γ : List Form} {t w W w0 tape : Term}
    (ht : CleanBelow t) (hw : CleanBelow w) (hW : CleanBelow W) (hw0 : CleanBelow w0) (htp : CleanBelow tape)
    (hTr : Prov Γ guardTrace)
    (hWw : Prov Γ (IsWord w)) (hRev : Prov Γ (Rev w W)) (hNZ : Prov Γ (.neg (AllZero W)))
    (hApp : Prov Γ (App w (consT .zero .zero) w0)) (hB : Prov Γ (Blocks7 w0 tape))
    (hAt : Prov Γ (AtRow t (.num qFETCH) .zero (push7 dG tape))) :
    Prov Γ (CutStepResult t W) := by
  have hFSafe : ∀ a b c d v s, ((40 ≤ v ∧ v < 800) ∨ 941 ≤ v) → (CleanTerm s ∧ TermOutside 800 941 s) →
      SafeSubst v s (posCutForm a b c d) := fun _ _ _ _ v s _ hs => by
    have hOut39 : TermOutside 800 939 s := fun u hu => (hs.2 u hu).elim Or.inl (fun h => Or.inr (by omega))
    have hOut06 : TermOutside 800 906 s := fun u hu => (hs.2 u hu).elim Or.inl (fun h => Or.inr (by omega))
    have h940 : 940 ∉ s.vars := fun hm => by rcases hs.2 940 hm with h | h <;> omega
    exact ⟨safe_of_boundIn_outside (isWord_boundIn _) hOut06,
      safe_of_boundIn_outside (rev_boundIn _ _) hOut06,
      safe_of_boundIn_outside (allZero_boundIn _) hOut06,
      safe_of_boundIn_outside (app_boundIn _ _ _) hOut06,
      safe_of_boundIn_outside (blocks7_boundIn _ _) hOut06,
      Or.inr ⟨h940, safeSubst_atRow v s _ _ _ _ hs.1.1, cutStepResult_safe _ _ v s hs.1.1 hOut39⟩⟩
  have hFSub : ∀ a b c d v, ((40 ≤ v ∧ v < 800) ∨ 941 ≤ v) → ∀ s,
      (posCutForm a b c d).subst v s = posCutForm (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) :=
    fun _ _ _ _ v hv s => by
      have hv12 : 12 ≤ v := by omega
      have hv900 : v < 900 ∨ 906 ≤ v := by omega
      have hv939 : (12 ≤ v ∧ v < 800) ∨ 939 ≤ v := by omega
      simp only [posCutForm, Form.subst, show (940:Nat)≠v by omega, ↓reduceIte,
        isWord_subst _ v hv900, rev_subst _ _ v hv900, allZero_subst _ v hv900,
        app_subst _ _ _ v hv900, blocks7_subst _ _ v hv900, consT_subst,
        subst_atRow v s _ _ _ _ hv12, push7_subst, term_subst_num, Term.subst,
        cutStepResult_subst _ _ v hv939]
  have hCore : Prov [guardTrace] (posCutForm (.var 700) (.var 701) (.var 702) (.var 703)) := by
    refine impI (impI (impI (impI (impI ?_))))
    let Δpre := [Blocks7 (.var 702) (.var 703), App (.var 700) (consT .zero .zero) (.var 702),
      .neg (AllZero (.var 701)), Rev (.var 700) (.var 701), IsWord (.var 700), guardTrace]
    have hFrPre : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) ∨ u = 850 ∨ u = 940 → FreshInCtx u Δpre := fun u hu =>
      freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
      (freshInCtx_cons (not_mem_freeVars_neg (allZero_not_free (by simp [Term.vars]; omega)))
      (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (frTrace (by omega))))))
    refine allI 940 (hFrPre 940 (Or.inr (Or.inr (Or.inr rfl)))) (impI ?_)
    let Δ0 := AtRow (.var 940) (.num qFETCH) .zero (push7 dG (.var 703)) :: Δpre
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH)
        (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)))
        (hFrPre u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))))
    have hG : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) → u ∉ (CutStepResult (.var 940) (.var 701)).freeVars := fun u hu =>
      cutStepResult_not_free (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    -- Step 1: `splitLeadingZeros 600 601 602 603` (`z, c, ds, rz`) on `w = 700`
    have hSp : Prov Δ0 _ := splitLeadingZeros 600 601 602 603 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (tbv 700)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    refine orE hSp ?_ ?_
    · -- `AllZero 700` contradicts `¬ AllZero 701` via `allZero_rev`
      have hAZW : Prov (AllZero (.var 700) :: Δ0) (AllZero (.var 701)) :=
        allZero_rev (tbv 700) (tbv 701)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      exact botE (negE (weakHead (weakHead (weakHead (weakHead assumeHead)))) hAZW)
    · refine exE4 600 601 602 603
        (freshInCtx_cons (not_mem_freeVars_ex_self 600 _) (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 601 _))) (hFr0 601 (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 602 _))))) (hFr0 602 (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 603 _))))))) (hFr0 603 (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        (hG 600 (Or.inr ⟨by omega, by omega⟩)) (hG 601 (Or.inr ⟨by omega, by omega⟩))
        (hG 602 (Or.inr ⟨by omega, by omega⟩)) (hG 603 (Or.inr ⟨by omega, by omega⟩)) assumeHead ?_
      let bSp := Form.and (IsWord (.var 602)) (.and (RepZero (.var 600) (.var 603)) (App (.var 603) (consT (.succ (.var 601)) (.var 602)) (.var 700)))
      let exSp := Form.ex 600 (.ex 601 (.ex 602 (.ex 603 bSp)))
      let Δ1 := bSp :: exSp :: Δ0
      have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (604 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu => by
        have hnb : u ∉ bSp.freeVars := not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
        exact freshInCtx_cons hnb (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hnb)))))))) (hFr0 u (by omega)))
      -- Step 2: allocate `604 = ds0` (`App ds [0] ds0`)
      refine exE 604 (hFr1 604 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 604 (Or.inr ⟨by omega, by omega⟩))
        (app_total 604 (by decide) (tbv 602) (termBelow_consT tb0 tb0) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (andEL assumeHead)) ?_
      let Δ2 := App (.var 602) (consT .zero .zero) (.var 604) :: Δ1
      have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (605 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFr1 u (by omega))
      -- Step 3: `plan_guarded_all 605 606 607 608 609` (`B, rem, older, highs, rhighs`)
      have hPlEx : Prov Δ2 _ := plan_guarded_all 605 606 607 608 609
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (tbv 601) (termBelow_consT (tbv 601) tb0) (tbv 602) (tbv 604)
        ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (weakHead assumeHead)) (isWord_cons (tbv 601) tb0 isWord_nil) assumeHead
      refine exE5 605 606 607 608 609
        (hFr2 605 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFr2 606 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (hFr2 607 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFr2 608 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (hFr2 609 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (hG 605 (Or.inr ⟨by omega, by omega⟩)) (hG 606 (Or.inr ⟨by omega, by omega⟩))
        (hG 607 (Or.inr ⟨by omega, by omega⟩)) (hG 608 (Or.inr ⟨by omega, by omega⟩))
        (hG 609 (Or.inr ⟨by omega, by omega⟩)) hPlEx ?_
      let bPl := Form.and (IsWord (.var 607)) (.and (IsWord (.var 608)) (.and (App (.var 607) (consT .zero .zero) (.var 606))
        (.and (Plan (.var 601) (consT (.var 601) .zero) (.var 604) (.var 605) (.var 606))
          (.and (App (.var 608) (.var 607) (.var 602)) (.and (Rev (.var 608) (.var 609))
            (.and (App (.var 609) (consT (.var 601) .zero) (.var 605)) (.and (AllGt (.var 601) (.var 608)) (HeadLe (.var 601) (.var 607)))))))))
      let Δ3 := bPl :: Δ2
      have hFr3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (610 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ3 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (plan_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (headLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))) (hFr2 u (by omega))
      -- Basic word facts in `Δ3`:
      have hWds0_3 : Prov Δ3 (IsWord (.var 604)) :=
        app_isWord (tbv 602) (termBelow_consT tb0 tb0) (tbv 604) (andEL (weakHead (weakHead assumeHead))) (isWord_cons tb0 tb0 isWord_nil) (weakHead assumeHead)
      have hWrz_3 : Prov Δ3 (IsWord (.var 603)) := repZero_isWord (tbv 600) (tbv 603) (andEL (andER (weakHead (weakHead assumeHead))))
      have hWB_3 : Prov Δ3 (IsWord (.var 605)) :=
        app_isWord (tbv 609) (termBelow_consT (tbv 601) tb0) (tbv 605)
          (rev_isWord (tbv 608) (tbv 609) (andEL (andER assumeHead)) (andEL (andER (andER (andER (andER (andER assumeHead)))))))
          (isWord_cons (tbv 601) tb0 isWord_nil) (andEL (andER (andER (andER (andER (andER (andER assumeHead)))))))
      have hBne_3 : Prov Δ3 (.neg (.eq (.var 605) .zero)) := negI (negE (cons_ne_zero (.var 601) .zero)
        (andER (app_eq_nil_800 (tbv 609) (termBelow_consT (tbv 601) tb0)
          (app_congr (to900v 609) (to900 (termBelow_consT (tbv 601) tb0)) (to900v 605)
            (to900v 609) (to900 (termBelow_consT (tbv 601) tb0)) (to900 tb0) (eqRefl _) (eqRefl _) assumeHead
            (weakHead (andEL (andER (andER (andER (andER (andER (andER assumeHead))))))))))))
      have hWrem_3 : Prov Δ3 (IsWord (.var 606)) :=
        app_isWord (tbv 607) (termBelow_consT tb0 tb0) (tbv 606) (andEL assumeHead) (isWord_cons tb0 tb0 isWord_nil) (andEL (andER (andER assumeHead)))
      -- Step 4: allocate radix-7 witnesses `610..627`
      refine exE 610 (hFr3 610 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 610 (Or.inr ⟨by omega, by omega⟩))
        (blocks7_total 610 (by decide) (tbv 604) (by simp [Term.vars]) hWds0_3) ?_
      let Δ4 := Blocks7 (.var 604) (.var 610) :: Δ3
      have hFr4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (611 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ4 := fun u hu =>
        freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr3 u (by omega))
      refine exE 611 (hFr4 611 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 611 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 611 (by decide) (termBelow_num 800 dX) (tbv 601) (termBelow_push7 dP (tbv 610))
          ⟨not_mem_vars_num 611 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ5 := PushRun (.num dX) (.var 601) (push7 dP (.var 610)) (.var 611) :: Δ4
      have hFr5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (612 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ5 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr4 u (by omega))
      refine exE 612 (hFr5 612 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 612 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 612 (by decide) (termBelow_num 800 dP) (tbv 600) (termBelow_push7 dX (tbv 611))
          ⟨not_mem_vars_num 612 dP, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ6 := PushRun (.num dP) (.var 600) (push7 dX (.var 611)) (.var 612) :: Δ5
      have hFr6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (613 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ6 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr5 u (by omega))
      refine exE 613 (hFr6 613 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 613 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 613 (by decide) (termBelow_num 800 dB) (tbv 600) (termBelow_push7 dB tb0)
          ⟨not_mem_vars_num 613 dB, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ7 := PushRun (.num dB) (.var 600) (push7 dB .zero) (.var 613) :: Δ6
      have hFr7 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (614 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ7 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dB) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFr6 u (by omega))
      refine exE 614 (hFr7 614 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 614 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 614 (by decide) (termBelow_num 800 dO) (tbv 601) (termBelow_push7 dE (tbv 613))
          ⟨not_mem_vars_num 614 dO, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ8 := PushRun (.num dO) (.var 601) (push7 dE (.var 613)) (.var 614) :: Δ7
      have hFr8 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (615 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ8 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr7 u (by omega))
      refine exE 615 (hFr8 615 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 615 (Or.inr ⟨by omega, by omega⟩))
        (blocks7_total 615 (by decide) (tbv 605) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead hWB_3)))))) ?_
      let Δ9 := Blocks7 (.var 605) (.var 615) :: Δ8
      have hFr9 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (616 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ9 := fun u hu =>
        freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr8 u (by omega))
      have hDbB_9 : Prov Δ9 (Data7 (.var 615)) :=
        blocks7_data7 (tbv 605) (tbv 615) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWB_3)))))) assumeHead
      have hNzbB_9 : Prov Δ9 (Nz7 (.var 615)) := data7_to_nz7 (tbv 615) hDbB_9
      refine exE 616 (hFr9 616 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 616 (Or.inr ⟨by omega, by omega⟩))
        (blocks7_total 616 (by decide) (tbv 606) (by simp [Term.vars]) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead hWrem_3))))))) ?_
      let Δ10 := Blocks7 (.var 606) (.var 616) :: Δ9
      have hFr10 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (617 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ10 := fun u hu =>
        freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr9 u (by omega))
      refine exE 617 (hFr10 617 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 617 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 617 (by decide) (termBelow_num 800 dX) (tbv 601) tb0 ⟨not_mem_vars_num 617 dX, by simp [Term.vars], by simp [Term.vars]⟩) ?_
      let Δ11 := PushRun (.num dX) (.var 601) .zero (.var 617) :: Δ10
      have hFr11 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (618 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ11 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFr10 u (by omega))
      refine exE 618 (hFr11 618 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 618 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 618 (by decide) (termBelow_num 800 dX) (tbv 601) (termBelow_push7 dP tb0)
          ⟨not_mem_vars_num 618 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
      let Δ12 := PushRun (.num dX) (.var 601) (push7 dP .zero) (.var 618) :: Δ11
      have hFr12 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (619 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ12 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFr11 u (by omega))
      refine exE 619 (hFr12 619 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 619 (Or.inr ⟨by omega, by omega⟩))
        (push7_total 619 (by decide) (tbv 615) (tbv 613) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead hNzbB_9)))) ?_
      let Δ13 := Push7 (.var 615) (.var 613) (.var 619) :: Δ12
      have hFr13 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (620 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ13 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr12 u (by omega))
      refine exE2 620 621 (hFr13 620 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFr13 621 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (hG 620 (Or.inr ⟨by omega, by omega⟩)) (hG 621 (Or.inr ⟨by omega, by omega⟩))
        (paid7_total 620 621 (by decide) (by decide) (by decide) (termBelow_succ (tbv 600)) (tbv 615)
          ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead (weakHead (weakHead hNzbB_9))))) ?_
      let Δ14 := Paid7 (.succ (.var 600)) (.var 615) (.var 620) (.var 621) :: Δ13
      have hFr14 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (622 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ14 := fun u hu =>
        freshInCtx_cons (paid7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr13 u (by omega))
      have hDq12_14 : Prov Δ14 (.and (Data7 (.var 620)) (Data7 (.var 621))) :=
        paid7_data7 (termBelow_succ (tbv 600)) (tbv 615) (tbv 620) (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead hDbB_9))))) assumeHead
      have hNzq1_14 : Prov Δ14 (Nz7 (.var 620)) := data7_to_nz7 (tbv 620) (andEL hDq12_14)
      have hNzq2_14 : Prov Δ14 (Nz7 (.var 621)) := data7_to_nz7 (tbv 621) (andER hDq12_14)
      refine exE 622 (hFr14 622 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 622 (Or.inr ⟨by omega, by omega⟩))
        (push7_total 622 (by decide) (tbv 621) (termBelow_push7 dP (tbv 616)) ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ hNzq2_14) ?_
      let Δ15 := Push7 (.var 621) (push7 dP (.var 616)) (.var 622) :: Δ14
      have hFr15 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (623 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ15 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)) (hFr14 u (by omega))
      refine exE 623 (hFr15 623 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 623 (Or.inr ⟨by omega, by omega⟩))
        (rev7_total 623 (by decide) (tbv 620) (by simp [Term.vars]) (weakHead hNzq1_14)) ?_
      let Δ16 := Rev7 (.var 620) (.var 623) :: Δ15
      have hFr16 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (624 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ16 := fun u hu =>
        freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr15 u (by omega))
      have hNzRq1_16 : Prov Δ16 (Nz7 (.var 623)) := rev7_nz7 (tbv 620) (tbv 623) (weakHead (weakHead hNzq1_14)) assumeHead
      refine exE 624 (hFr16 624 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 624 (Or.inr ⟨by omega, by omega⟩))
        (xCount7_total 624 (by decide) (tbv 620) (by simp [Term.vars]) (andEL (weakHead (weakHead hDq12_14)))) ?_
      let Δ17 := XCount7 (.var 620) (.var 624) :: Δ16
      have hFr17 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (625 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ17 := fun u hu =>
        freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr16 u (by omega))
      refine exE 625 (hFr17 625 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 625 (Or.inr ⟨by omega, by omega⟩))
        (push7_total 625 (by decide) (tbv 623) (tbv 622) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hNzRq1_16)) ?_
      let Δ18 := Push7 (.var 623) (.var 622) (.var 625) :: Δ17
      have hFr18 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (626 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ18 := fun u hu =>
        freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr17 u (by omega))
      refine exE 626 (hFr18 626 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 626 (Or.inr ⟨by omega, by omega⟩))
        (pushRun_total 626 (by decide) (termBelow_num 800 dP) (tbv 624) (tbv 625)
          ⟨not_mem_vars_num 626 dP, by simp [Term.vars], by simp [Term.vars]⟩) ?_
      let Δ19 := PushRun (.num dP) (.var 624) (.var 625) (.var 626) :: Δ18
      have hFr19 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (627 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ19 := fun u hu =>
        freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr18 u (by omega))
      -- Allocate `627 = bRz` (`Blocks7 rz bRz`) to prove `rFull = tape` (`612 = 703`)
      have hLift3_19 : ∀ {f : Form}, Prov Δ3 f → Prov Δ19 f := fun h =>
        weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead h)))))))))))))))
      refine exE 627 (hFr19 627 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 627 (Or.inr ⟨by omega, by omega⟩))
        (blocks7_total 627 (by decide) (tbv 603) (by simp [Term.vars]) (hLift3_19 hWrz_3)) ?_
      let ΔF := Blocks7 (.var 603) (.var 627) :: Δ19
      have hFrF : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (630 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u ΔF := fun u hu =>
        freshInCtx_cons (blocks7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr19 u (by omega))
      have hL3 : ∀ {f : Form}, Prov Δ3 f → Prov ΔF f := fun h => weakHead (hLift3_19 h)
      have hL0 : ∀ {f : Form}, Prov Δ0 f → Prov ΔF f := fun h => hL3 (weakHead (weakHead (weakHead (weakHead h))))
      -- Handles in `ΔF`:
      have fBRz : Prov ΔF (Blocks7 (.var 603) (.var 627)) := assumeHead
      have fPosTape : Prov ΔF (PushRun (.num dP) (.var 624) (.var 625) (.var 626)) := weakHead assumeHead
      have fP2 : Prov ΔF (Push7 (.var 623) (.var 622) (.var 625)) := weakHead (weakHead assumeHead)
      have fXc : Prov ΔF (XCount7 (.var 620) (.var 624)) := weakHead (weakHead (weakHead assumeHead))
      have fRq1 : Prov ΔF (Rev7 (.var 620) (.var 623)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have fREnd : Prov ΔF (Push7 (.var 621) (push7 dP (.var 616)) (.var 622)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have fPaid : Prov ΔF (Paid7 (.succ (.var 600)) (.var 615) (.var 620) (.var 621)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have fLEnd : Prov ΔF (Push7 (.var 615) (.var 613) (.var 619)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have fBAcc : Prov ΔF (PushRun (.num dX) (.var 601) (push7 dP .zero) (.var 618)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have fSAcc : Prov ΔF (PushRun (.num dX) (.var 601) .zero (.var 617)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have fBRem : Prov ΔF (Blocks7 (.var 606) (.var 616)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have fBB : Prov ΔF (Blocks7 (.var 605) (.var 615)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      have fOPad : Prov ΔF (PushRun (.num dO) (.var 601) (push7 dE (.var 613)) (.var 614)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      have fBPad : Prov ΔF (PushRun (.num dB) (.var 600) (push7 dB .zero) (.var 613)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
      have fRFull : Prov ΔF (PushRun (.num dP) (.var 600) (push7 dX (.var 611)) (.var 612)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))
      have fRX : Prov ΔF (PushRun (.num dX) (.var 601) (push7 dP (.var 610)) (.var 611)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))))
      have fBDs0 : Prov ΔF (Blocks7 (.var 604) (.var 610)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))))))
      have fPlan : Prov ΔF (Plan (.var 601) (consT (.var 601) .zero) (.var 604) (.var 605) (.var 606)) := hL3 (andEL (andER (andER (andER assumeHead))))
      have fAppDs0 : Prov ΔF (App (.var 602) (consT .zero .zero) (.var 604)) := hL3 (weakHead assumeHead)
      have fWds : Prov ΔF (IsWord (.var 602)) := hL3 (andEL (weakHead (weakHead assumeHead)))
      have fRz : Prov ΔF (RepZero (.var 600) (.var 603)) := hL3 (andEL (andER (weakHead (weakHead assumeHead))))
      have fAppW : Prov ΔF (App (.var 603) (consT (.succ (.var 601)) (.var 602)) (.var 700)) := hL3 (andER (andER (weakHead (weakHead assumeHead))))
      have fAt940 : Prov ΔF (AtRow (.var 940) (.num qFETCH) .zero (push7 dG (.var 703))) := hL0 assumeHead
      have fBTape : Prov ΔF (Blocks7 (.var 702) (.var 703)) := hL0 (weakHead assumeHead)
      have fAppW0 : Prov ΔF (App (.var 700) (consT .zero .zero) (.var 702)) := hL0 (weakHead (weakHead assumeHead))
      have fRevW : Prov ΔF (Rev (.var 700) (.var 701)) := hL0 (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have fWw : Prov ΔF (IsWord (.var 700)) := hL0 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have fTr : Prov ΔF guardTrace := hL0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      -- Prove `rFull = tape` (`612 = 703`):
      have fAppW0' : Prov ΔF (App (.var 603) (consT (.succ (.var 601)) (.var 604)) (.var 702)) :=
        app_assoc_800 (tbv 603) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 602)) (termBelow_consT tb0 tb0)
          (tbv 700) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 604)) (tbv 702)
          fAppW fAppW0 (app_cons (termBelow_succ (tbv 601)) (tbv 602) (termBelow_consT tb0 tb0) (tbv 604) fAppDs0)
      have fPRz : Prov ΔF (PushRun (.num dP) (.var 600) .zero (.var 627)) :=
        blocks7_repZero (tbv 600) (tbv 603) (tbv 627) fRz fBRz
      have fPRzFull : Prov ΔF (Push7 (.var 627) (push7 dX (.var 611)) (.var 612)) :=
        push7_pushRun (termBelow_num 800 dP) (tbv 600) (tbv 627) (termBelow_push7 dX (tbv 611)) (tbv 612)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) fPRz fRFull
      have fBHead : Prov ΔF (Blocks7 (consT (.succ (.var 601)) (.var 604)) (push7 dX (.var 611))) :=
        blocks7_cons_succ (tbv 601) (tbv 604) (tbv 611) (blocks7_cons (tbv 601) (tbv 604) (tbv 610) (tbv 611) fBDs0 fRX)
      have fBW0Full : Prov ΔF (Blocks7 (.var 702) (.var 612)) :=
        blocks7_app_out (tbv 603) (termBelow_consT (termBelow_succ (tbv 601)) (tbv 604)) (tbv 702)
          (tbv 627) (termBelow_push7 dX (tbv 611)) (tbv 612)
          (hL3 hWrz_3) (isWord_cons (termBelow_succ (tbv 601)) (tbv 604) (hL3 hWds0_3)) fAppW0' fBRz fBHead fPRzFull
      have fEqTape : Prov ΔF (.eq (.var 612) (.var 703)) :=
        blocks7_unique (tbv 702) (tbv 612) (tbv 703)
          (app_isWord (tbv 700) (termBelow_consT tb0 tb0) (tbv 702) fWw (isWord_cons tb0 tb0 isWord_nil) fAppW0) fBW0Full fBTape
      -- Chain the 5 flights: `strip6 → plan_sound6 → paid_path6 → unpaid_path6 → L_to_R_zero`
      have fl1 : Prov ΔF (AtReach true false false (.num qFETCH) .zero (push7 dG (.var 703)) (.num qRESTORE) (push7 dP (.var 614)) (.var 610)) :=
        atReach_congr (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
          (clean_num qFETCH) clean_zero (cb_push7 dG (cbv 612)).1 (clean_num qRESTORE) (cb_push7 dP (cbv 614)).1 (cbv 610).1
          (clean_num qFETCH) clean_zero (cb_push7 dG (cbv 703)).1 (clean_num qRESTORE) (cb_push7 dP (cbv 614)).1 (cbv 610).1
          (eqRefl _) (eqRefl _) (push7_congr dG fEqTape) (eqRefl _) (eqRefl _) (eqRefl _)
          (strip6_pa (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
            (cbv 600) (cbv 601) cb_zero (cbv 610) (cbv 611) (cbv 612) (cbv 613) (cbv 614) fTr fRX fRFull fBPad fOPad)
      have fDebt0 : Prov ΔF (Push7 (.var 617) (push7 dP .zero) (.var 618)) :=
        push7_pushRun (termBelow_num 800 dX) (tbv 601) (tbv 617) (termBelow_push7 dP tb0) (tbv 618)
          (zero_lt_num (by decide)) (num_lt_radix (by decide)) fSAcc fBAcc
      have fBAccWord : Prov ΔF (Blocks7 (consT (.var 601) .zero) (.var 618)) :=
        blocks7_cons (tbv 601) tb0 tb0 (tbv 618) blocks7_nil fBAcc
      have fl2 : Prov ΔF (AtReach true false true (.num qRESTORE) (push7 dP (.var 614)) (.var 610) (.num qFETCH) (.var 619) (push7 dP (.var 616))) :=
        plan_sound6_pa (cbv 604) (cbv 614) (cbv 610) (cbv 619) (cbv 616) (cbv 601) (cb_consT (cbv 601) cb_zero)
          cb_zero (cbv 613) (cbv 605) (cbv 606) (cbv 618) (cbv 615) (cb_push7 dE (cbv 613)) (cbv 617)
          fTr (hL3 hWds0_3) (isWord_cons (tbv 601) tb0 isWord_nil) data7_nil
          (push7_nil (termBelow_push7 dE (tbv 613))) fOPad fSAcc fDebt0 fBAccWord fBDs0 fPlan fBB fBRem fLEnd
      have fBPadSz : Prov ΔF (PushRun (.num dB) (.succ (.var 600)) .zero (.var 613)) :=
        pushRun_congr (to900 (termBelow_num 800 dB)) (to900 (termBelow_add (tbv 600) (termBelow_succ tb0))) (to900 tb0) (to900v 613)
          (to900 (termBelow_num 800 dB)) (to900 (termBelow_succ (tbv 600))) (to900 tb0) (to900v 613)
          (eqRefl _) (eqTrans (addSucc (.var 600) .zero) (congrSucc (addZero (.var 600)))) (eqRefl _) (eqRefl _)
          (pushRun_add (termBelow_num 800 dB) (tbv 600) (termBelow_succ tb0) tb0 (termBelow_push7 dB tb0) (tbv 613)
            (pushRun_succ (termBelow_num 800 dB) tb0 tb0 tb0 (pushRun_zero (termBelow_num 800 dB) tb0)) fBPad)
      have fDbB : Prov ΔF (Data7 (.var 615)) := blocks7_data7 (tbv 605) (tbv 615) (hL3 hWB_3) fBB
      have fDq1 : Prov ΔF (Data7 (.var 620)) := andEL (paid7_data7 (termBelow_succ (tbv 600)) (tbv 615) (tbv 620) (tbv 621) fDbB fPaid)
      have fNzq1 : Prov ΔF (Nz7 (.var 620)) := data7_to_nz7 (tbv 620) fDq1
      have fl3 : Prov ΔF (AtReach false true true (.num qFETCH) (.var 619) (push7 dP (.var 616)) (.num qFETCH) (.var 620) (.var 622)) :=
        paid_path6_pa (cb_succ (cbv 600)) (cbv 615) cb_zero (cb_push7 dP (cbv 616)) (cbv 620) (cbv 621) (cbv 613)
          (cbv 619) (cbv 620) (cbv 622) fTr fDbB (blocks7_ne_zero (tbv 605) (tbv 615) (hL3 hWB_3) (hL3 hBne_3) fBB)
          fBPadSz fLEnd fPaid (push7_zero_right (tbv 620) fNzq1) fREnd
      have fPosTape0 : Prov ΔF (PushRun (.num dP) (.add .zero (.var 624)) (.var 625) (.var 626)) :=
        pushRun_congr (to900 (termBelow_num 800 dP)) (to900v 624) (to900v 625) (to900v 626)
          (to900 (termBelow_num 800 dP)) (to900 (termBelow_add tb0 (tbv 624))) (to900v 625) (to900v 626)
          (eqRefl _) (eqSymm (zeroAdd (.var 624))) (eqRefl _) (eqRefl _) fPosTape
      have fl4 : Prov ΔF (AtReach false true true (.num qFETCH) (.var 620) (.var 622) (.num qFETCH) .zero (.var 626)) :=
        unpaid_path6_pa (cbv 620) cb_zero (cbv 622) cb_zero (cbv 620) (cbv 623) (cbv 624) (cbv 625) (cbv 626)
          fTr fDq1 (pushRun_zero (termBelow_num 800 dP) tb0) (push7_zero_right (tbv 620) fNzq1) fRq1 fXc fP2 fPosTape0
      have fl5 : Prov ΔF (AtReach false true false (.num qFETCH) .zero (.var 626) (.num qFETCH) .zero (push7 dG (.var 626))) :=
        atReach_L_to_R_zero (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 35 (Or.inl ⟨by omega, by omega⟩))
          (hFrF 36 (Or.inl ⟨by omega, by omega⟩)) (hFrF 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 626).1
      have c12 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 703)) (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 614)) (tbv 610)
        (termBelow_num 800 qFETCH) (tbv 619) (termBelow_push7 dP (tbv 616)) fl1 fl2
      have c13 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 703)) (termBelow_num 800 qFETCH) (tbv 619) (termBelow_push7 dP (tbv 616))
        (termBelow_num 800 qFETCH) (tbv 620) (tbv 622) c12 fl3
      have c14 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 703)) (termBelow_num 800 qFETCH) (tbv 620) (tbv 622)
        (termBelow_num 800 qFETCH) tb0 (tbv 626) c13 fl4
      have cAll := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
        (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 703)) (termBelow_num 800 qFETCH) tb0 (tbv 626)
        (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 626)) c14 fl5
      -- Combine with `positive_canonical_pa` and package `CutStepResult (.var 940) (.var 701)`!
      have hNext : Prov ΔF (NextCutState (.var 701) (.var 626)) :=
        positive_canonical_pa (tbv 700) (tbv 701) (tbv 600) (tbv 601) (tbv 602) (tbv 603) (tbv 604)
          (tbv 605) (tbv 606) (tbv 615) (tbv 616) (tbv 620) (tbv 621) (tbv 623) (tbv 624) (tbv 622) (tbv 625) (tbv 626)
          fWw fRevW fRz fAppW fWds fAppDs0 fPlan fBB fBRem fPaid fRq1 fXc fREnd fP2 fPosTape
      have hReach : Prov ΔF (Reach true false (.var 940) (.num qFETCH) .zero (push7 dG (.var 626))) :=
        atReach_elim (clean_var_hi (by decide)) (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 703))
          (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 626)) cAll fAt940
      refine nextCutState_elim 630 631 632 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (tbv 701) (tbv 626) ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (hFrF 630 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFrF 631 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFrF 632 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (hG 630 (Or.inr ⟨by omega, by omega⟩)) (hG 631 (Or.inr ⟨by omega, by omega⟩)) (hG 632 (Or.inr ⟨by omega, by omega⟩)) hNext ?_
      have hFr37 : FreshInCtx 37 (nextCutBody (.var 701) (.var 626) (.var 630) (.var 631) (.var 632) :: ΔF) :=
        freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
            (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
                (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))))
          (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      refine exE 37 hFr37 (hG 37 (Or.inl ⟨by omega, by omega⟩)) (weakHead hReach) ?_
      exact cutStepResult_intro (termOutside_var_ge (by decide)) (tbv 701) (tbv 630) (tbv 631) (tbv 632) (tbv 626) (tbv 37)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (andI (weakHead assumeHead) assumeHead)
  -- Bounce `700..703 ↦ 950..953 ↦ w, W, w0, tape` and instantiate `940 ↦ t`
  have bStep : ∀ {v y : Nat} {a b c d : Term}, ((40 ≤ v ∧ v < 800) ∨ 941 ≤ v) → 941 ≤ y →
      Prov [guardTrace] (posCutForm a b c d) →
      Prov [guardTrace] (posCutForm (a.subst v (.var y)) (b.subst v (.var y)) (c.subst v (.var y)) (d.subst v (.var y))) := by
    intro v y a b c d hv hy h
    have h' := inst_trace_var (x := v) (by omega) (hFSafe a b c d v (.var y) hv ⟨clean_var_hi (by omega), termOutside_var_ge hy⟩) h
    rwa [hFSub a b c d v hv] at h'
  have iStep : ∀ {v : Nat} {s a b c d : Term}, 941 ≤ v → CleanBelow s →
      Prov [guardTrace] (posCutForm a b c d) →
      Prov [guardTrace] (posCutForm (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s)) := by
    intro v s a b c d hv hs h
    have h' := inst_trace_var (x := v) (by omega) (hFSafe a b c d v s (Or.inr hv) ⟨hs.1, fun u hu => Or.inl (hs.2 u hu)⟩) h
    rwa [hFSub a b c d v (Or.inr hv)] at h'
  have b1 := bStep (v := 700) (y := 950) (Or.inl ⟨by decide, by decide⟩) (by decide) hCore
  simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide, show (702:Nat)≠700 by decide, show (703:Nat)≠700 by decide] at b1
  have b2 := bStep (v := 701) (y := 951) (Or.inl ⟨by decide, by decide⟩) (by decide) b1
  simp only [Term.subst, ↓reduceIte, show (950:Nat)≠701 by decide, show (702:Nat)≠701 by decide, show (703:Nat)≠701 by decide] at b2
  have b3 := bStep (v := 702) (y := 952) (Or.inl ⟨by decide, by decide⟩) (by decide) b2
  simp only [Term.subst, ↓reduceIte, show (950:Nat)≠702 by decide, show (951:Nat)≠702 by decide, show (703:Nat)≠702 by decide] at b3
  have b4 := bStep (v := 703) (y := 953) (Or.inl ⟨by decide, by decide⟩) (by decide) b3
  simp only [Term.subst, ↓reduceIte, show (950:Nat)≠703 by decide, show (951:Nat)≠703 by decide, show (952:Nat)≠703 by decide] at b4
  have nf : ∀ {u : Term} (v : Nat) (s : Term), CleanBelow u → 800 ≤ v → u.subst v s = u :=
    fun v s hu hv => term_subst_of_not_free _ v s (termBelow_not_mem hu.2 hv)
  have i1 := iStep (v := 950) (s := w) (by decide) hw b4
  simp only [Term.subst, ↓reduceIte, show (951:Nat)≠950 by decide, show (952:Nat)≠950 by decide, show (953:Nat)≠950 by decide] at i1
  have i2 := iStep (v := 951) (s := W) (by decide) hW i1
  simp only [Term.subst, ↓reduceIte, nf 951 W hw (by omega), show (952:Nat)≠951 by decide, show (953:Nat)≠951 by decide] at i2
  have i3 := iStep (v := 952) (s := w0) (by decide) hw0 i2
  simp only [Term.subst, ↓reduceIte, nf 952 w0 hw (by omega), nf 952 w0 hW (by omega), show (953:Nat)≠952 by decide] at i3
  have i4 := iStep (v := 953) (s := tape) (by decide) htp i3
  simp only [Term.subst, ↓reduceIte, nf 953 tape hw (by omega), nf 953 tape hW (by omega), nf 953 tape hw0 (by omega)] at i4
  have hAll940 := impE (impE (impE (impE (impE (lift_from_trace hTr i4) hWw) hRev) hNZ) hApp) hB
  have hT := allE 940 t (.imp (AtRow (.var 940) (.num qFETCH) .zero (push7 dG tape)) (CutStepResult (.var 940) W))
    ⟨safeSubst_atRow 940 t _ _ _ _ ht.1.1, cutStepResult_safe _ _ 940 t ht.1.1 (fun u hu => Or.inl (ht.2 u hu))⟩ hAll940
  simp only [Form.subst, subst_atRow 940 t _ _ _ _ (by decide), push7_subst, term_subst_num, Term.subst, ↓reduceIte,
    cutStepResult_subst _ _ 940 (Or.inr (by decide)), nf 940 t htp (by omega), nf 940 t hW (by omega)] at hT
  exact impE hT hAt

private def guardCutForm (k xk1 : Term) : Form :=
  .imp (PushRun (.num dX) (.succ k) .zero xk1)
    (.all 940 (.imp (AtRow (.var 940) (.num qFETCH) .zero (push7 dG xk1))
                    (CutStepResult (.var 940) (consT (.succ k) .zero))))

/-- Initial positive unary entry cut for `SeededUnaryEntry.guard`:
    from `AtRow t qFETCH 0 (dG :: X^(k+1))`, executes the 30-arm guard prefix into `seamSucc k`,
    commits the first cut (`low6_qFU_stop_pa arm_4_E → paid_path6 → unpaid_path6 → L_to_R_zero`),
    and produces `CutStepResult t [k+1]` (canonical next cut after `[k+1]`). -/
theorem positive_guard_cut {Γ : List Form} {t k xk1 : Term}
    (ht : CleanBelow t) (hk : CleanBelow k) (hxk : CleanBelow xk1)
    (hTr : Prov Γ guardTrace)
    (hR : Prov Γ (PushRun (.num dX) (.succ k) .zero xk1))
    (hAt : Prov Γ (AtRow t (.num qFETCH) .zero (push7 dG xk1))) :
    Prov Γ (CutStepResult t (consT (.succ k) .zero)) := by
  have hFSafe : ∀ a b v s, ((40 ≤ v ∧ v < 800) ∨ 941 ≤ v) → (CleanTerm s ∧ TermOutside 800 941 s) →
      SafeSubst v s (guardCutForm a b) := fun _ _ v s _ hs => by
    have hOut39 : TermOutside 800 939 s := fun u hu => (hs.2 u hu).elim Or.inl (fun h => Or.inr (by omega))
    have hOut06 : TermOutside 800 906 s := fun u hu => (hs.2 u hu).elim Or.inl (fun h => Or.inr (by omega))
    have h940 : 940 ∉ s.vars := fun hm => by rcases hs.2 940 hm with h | h <;> omega
    exact ⟨safe_of_boundIn_outside (pushRun_boundIn _ _ _ _) hOut06,
      Or.inr ⟨h940, safeSubst_atRow v s _ _ _ _ hs.1.1, cutStepResult_safe _ _ v s hs.1.1 hOut39⟩⟩
  have hFSub : ∀ a b v, ((40 ≤ v ∧ v < 800) ∨ 941 ≤ v) → ∀ s,
      (guardCutForm a b).subst v s = guardCutForm (a.subst v s) (b.subst v s) := fun _ _ v hv s => by
    have hv12 : 12 ≤ v := by omega
    have hv900 : v < 900 ∨ 906 ≤ v := by omega
    have hv939 : (12 ≤ v ∧ v < 800) ∨ 939 ≤ v := by omega
    simp only [guardCutForm, Form.subst, show (940:Nat)≠v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v hv900, subst_atRow v s _ _ _ _ hv12, push7_subst, term_subst_num,
      Term.subst, cutStepResult_subst _ _ v hv939, consT_subst]
  have hCore : Prov [guardTrace] (guardCutForm (.var 700) (.var 701)) := by
    refine impI ?_
    let Δpre := [PushRun (.num dX) (.succ (.var 700)) .zero (.var 701), guardTrace]
    have hFrPre : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) ∨ u = 850 ∨ u = 940 → FreshInCtx u Δpre := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (frTrace (by omega))
    refine allI 940 (hFrPre 940 (Or.inr (Or.inr (Or.inr rfl)))) (impI ?_)
    let Δ0 := AtRow (.var 940) (.num qFETCH) .zero (push7 dG (.var 701)) :: Δpre
    have hFr0 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]; omega) (not_mem_vars_num u qFETCH)
        (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)))
        (hFrPre u (by rcases hu with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))))
    have hG : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (600 ≤ u ∧ u ≤ 635) → u ∉ (CutStepResult (.var 940) (consT (.succ (.var 700)) .zero)).freeVars := fun u hu =>
      cutStepResult_not_free (by omega) (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
    -- Unpack `600 = xk` (`xk1 = push7 dX xk ∧ PushRun dX k 0 xk`)
    refine exE 600 (hFr0 600 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 600 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_elim_succ 600 (by decide) (termBelow_num 800 dX) (tbv 700) tb0 (tbv 701)
        ⟨not_mem_vars_num 600 dX, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead assumeHead)) ?_
    let Δ1 := Form.and (.eq (.var 701) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) .zero (.var 600)) :: Δ0
    have hFr1 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (601 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ1 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
        (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))) (hFr0 u (by omega))
    -- Allocate `601=oK, 602=oK0, 603=lEnd, 604=bB, 605=q1, 606=q2, 607=rEnd, 608=rq1, 609=xc, 610=p2, 611=posTape`
    refine exE 601 (hFr1 601 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 601 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_total 601 (by decide) (termBelow_num 800 dO) (tbv 700) (termBelow_push7 dE (termBelow_push7 dB tb0))
        ⟨not_mem_vars_num 601 dO, by simp [Term.vars], not_mem_push7 (not_mem_push7 (by simp [Term.vars]))⟩) ?_
    let Δ2 := PushRun (.num dO) (.var 700) (push7 dE (push7 dB .zero)) (.var 601) :: Δ1
    have hFr2 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (602 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ2 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega)
        (not_mem_push7 (not_mem_push7 (by simp [Term.vars]))) (by simp [Term.vars]; omega)) (hFr1 u (by omega))
    refine exE 602 (hFr2 602 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 602 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_total 602 (by decide) (termBelow_num 800 dO) (tbv 700) tb0
        ⟨not_mem_vars_num 602 dO, by simp [Term.vars], by simp [Term.vars]⟩) ?_
    let Δ3 := PushRun (.num dO) (.var 700) .zero (.var 602) :: Δ2
    have hFr3 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (603 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ3 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dO) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFr2 u (by omega))
    refine exE 603 (hFr3 603 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 603 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_total 603 (by decide) (termBelow_num 800 dX) (tbv 700) (termBelow_push7 dP (termBelow_push7 dB tb0))
        ⟨not_mem_vars_num 603 dX, by simp [Term.vars], not_mem_push7 (not_mem_push7 (by simp [Term.vars]))⟩) ?_
    let Δ4 := PushRun (.num dX) (.var 700) (push7 dP (push7 dB .zero)) (.var 603) :: Δ3
    have hFr4 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (604 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ4 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega)
        (not_mem_push7 (not_mem_push7 (by simp [Term.vars]))) (by simp [Term.vars]; omega)) (hFr3 u (by omega))
    refine exE 604 (hFr4 604 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 604 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_total 604 (by decide) (termBelow_num 800 dX) (tbv 700) (termBelow_push7 dP tb0)
        ⟨not_mem_vars_num 604 dX, by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩) ?_
    let Δ5 := PushRun (.num dX) (.var 700) (push7 dP .zero) (.var 604) :: Δ4
    have hFr5 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (605 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ5 := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega)
        (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]; omega)) (hFr4 u (by omega))
    have hDbB_5 : Prov Δ5 (Data7 (.var 604)) :=
      pushRun_dX_data7 (tbv 700) (termBelow_push7 dP tb0) (tbv 604) (data7_cons_P tb0 data7_nil) assumeHead
    have hNzbB_5 : Prov Δ5 (Nz7 (.var 604)) := data7_to_nz7 (tbv 604) hDbB_5
    refine exE2 605 606 (hFr5 605 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFr5 606 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (hG 605 (Or.inr ⟨by omega, by omega⟩)) (hG 606 (Or.inr ⟨by omega, by omega⟩))
      (paid7_total 605 606 (by decide) (by decide) (by decide) (termBelow_succ tb0) (tbv 604)
        ⟨by simp [Term.vars], by simp [Term.vars]⟩ ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzbB_5) ?_
    let Δ6 := Paid7 (.succ .zero) (.var 604) (.var 605) (.var 606) :: Δ5
    have hFr6 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (607 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ6 := fun u hu =>
      freshInCtx_cons (paid7_not_free (by simp [Term.vars]) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr5 u (by omega))
    have hDq12_6 : Prov Δ6 (.and (Data7 (.var 605)) (Data7 (.var 606))) :=
      paid7_data7 (termBelow_succ tb0) (tbv 604) (tbv 605) (tbv 606) (weakHead hDbB_5) assumeHead
    have hNzq1_6 : Prov Δ6 (Nz7 (.var 605)) := data7_to_nz7 (tbv 605) (andEL hDq12_6)
    have hNzq2_6 : Prov Δ6 (Nz7 (.var 606)) := data7_to_nz7 (tbv 606) (andER hDq12_6)
    refine exE 607 (hFr6 607 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 607 (Or.inr ⟨by omega, by omega⟩))
      (push7_total 607 (by decide) (tbv 606) (termBelow_push7 dP (termBelow_push7 dP tb0))
        ⟨by simp [Term.vars], not_mem_push7 (not_mem_push7 (by simp [Term.vars]))⟩ hNzq2_6) ?_
    let Δ7 := Push7 (.var 606) (push7 dP (push7 dP .zero)) (.var 607) :: Δ6
    have hFr7 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (608 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ7 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (not_mem_push7 (not_mem_push7 (by simp [Term.vars]))) (by simp [Term.vars]; omega)) (hFr6 u (by omega))
    refine exE 608 (hFr7 608 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 608 (Or.inr ⟨by omega, by omega⟩))
      (rev7_total 608 (by decide) (tbv 605) (by simp [Term.vars]) (weakHead hNzq1_6)) ?_
    let Δ8 := Rev7 (.var 605) (.var 608) :: Δ7
    have hFr8 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (609 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ8 := fun u hu =>
      freshInCtx_cons (rev7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr7 u (by omega))
    have hNzRq1_8 : Prov Δ8 (Nz7 (.var 608)) := rev7_nz7 (tbv 605) (tbv 608) (weakHead (weakHead hNzq1_6)) assumeHead
    refine exE 609 (hFr8 609 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 609 (Or.inr ⟨by omega, by omega⟩))
      (xCount7_total 609 (by decide) (tbv 605) (by simp [Term.vars]) (andEL (weakHead (weakHead hDq12_6)))) ?_
    let Δ9 := XCount7 (.var 605) (.var 609) :: Δ8
    have hFr9 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (610 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ9 := fun u hu =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr8 u (by omega))
    refine exE 610 (hFr9 610 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 610 (Or.inr ⟨by omega, by omega⟩))
      (push7_total 610 (by decide) (tbv 608) (tbv 607) ⟨by simp [Term.vars], by simp [Term.vars]⟩ (weakHead hNzRq1_8)) ?_
    let Δ10 := Push7 (.var 608) (.var 607) (.var 610) :: Δ9
    have hFr10 : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (611 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u Δ10 := fun u hu =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr9 u (by omega))
    refine exE 611 (hFr10 611 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hG 611 (Or.inr ⟨by omega, by omega⟩))
      (pushRun_total 611 (by decide) (termBelow_num 800 dP) (tbv 609) (tbv 610)
        ⟨not_mem_vars_num 611 dP, by simp [Term.vars], by simp [Term.vars]⟩) ?_
    let ΔF := PushRun (.num dP) (.var 609) (.var 610) (.var 611) :: Δ10
    have hFrF : ∀ u, (35 ≤ u ∧ u ≤ 37) ∨ (630 ≤ u ∧ u ≤ 635) ∨ u = 850 → FreshInCtx u ΔF := fun u hu =>
      freshInCtx_cons (pushRun_not_free (not_mem_vars_num u dP) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr10 u (by omega))
    -- Handles in `ΔF`:
    have fPosTape : Prov ΔF (PushRun (.num dP) (.var 609) (.var 610) (.var 611)) := assumeHead
    have fP2 : Prov ΔF (Push7 (.var 608) (.var 607) (.var 610)) := weakHead assumeHead
    have fXc : Prov ΔF (XCount7 (.var 605) (.var 609)) := weakHead (weakHead assumeHead)
    have fRq1 : Prov ΔF (Rev7 (.var 605) (.var 608)) := weakHead (weakHead (weakHead assumeHead))
    have fREnd : Prov ΔF (Push7 (.var 606) (push7 dP (push7 dP .zero)) (.var 607)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
    have fPaid : Prov ΔF (Paid7 (.succ .zero) (.var 604) (.var 605) (.var 606)) := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have fBBrun : Prov ΔF (PushRun (.num dX) (.var 700) (push7 dP .zero) (.var 604)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have fLEndRun : Prov ΔF (PushRun (.num dX) (.var 700) (push7 dP (push7 dB .zero)) (.var 603)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    have fOK0 : Prov ΔF (PushRun (.num dO) (.var 700) .zero (.var 602)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    have fOK : Prov ΔF (PushRun (.num dO) (.var 700) (push7 dE (push7 dB .zero)) (.var 601)) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    have fXk : Prov ΔF (.and (.eq (.var 701) (push7 dX (.var 600))) (PushRun (.num dX) (.var 700) .zero (.var 600))) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
    have fAt940 : Prov ΔF (AtRow (.var 940) (.num qFETCH) .zero (push7 dG (.var 701))) :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
    have fTr : Prov ΔF guardTrace :=
      weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
    -- Chain the guard entry + first cut flights:
    have g1 : Prov ΔF (AtReach true false false (.num qFETCH) .zero (push7 dG (.var 701)) (.num qSHELF) (push7 dB .zero) (push7 dX (.var 600))) :=
      atReach_congr (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
        (clean_num qFETCH) clean_zero (cb_push7 dG (cb_push7 dX (cbv 600))).1 (clean_num qSHELF) (cb_push7 dB cb_zero).1 (cb_push7 dX (cbv 600)).1
        (clean_num qFETCH) clean_zero (cb_push7 dG (cbv 701)).1 (clean_num qSHELF) (cb_push7 dB cb_zero).1 (cb_push7 dX (cbv 600)).1
        (eqRefl _) (eqRefl _) (push7_congr dG (eqSymm (andEL fXk))) (eqRefl _) (eqRefl _) (eqRefl _)
        (atReach_stepR arm_0_G (hFrF 850 (Or.inr (Or.inr rfl))) clean_zero (cb_push7 dX (cbv 600)).1 fTr)
    have g2 := atReach_stepR arm_1_X (hFrF 850 (Or.inr (Or.inr rfl))) (cb_push7 dB cb_zero).1 (cbv 600).1 fTr
    have g3 := rightRun_reach arm_2_X (cbv 700) (cb_push7 dE (cb_push7 dB cb_zero)) cb_zero (cbv 601) (cbv 600) fTr (andER fXk) fOK
    have g4 := atReach_stepR_blank arm_2_G (hFrF 850 (Or.inr (Or.inr rfl))) (cbv 601).1 fTr
    have g5 := atReach_stepL_rblank arm_5_G (hFrF 850 (Or.inr (Or.inr rfl)))
      (hFrF 35 (Or.inl ⟨by omega, by omega⟩)) (hFrF 36 (Or.inl ⟨by omega, by omega⟩)) (cb_push7 dP (cbv 601)).1 fTr
    have g6 := atReach_L_to_R_push7 (d := dP) (by decide) (hFrF 850 (Or.inr (Or.inr rfl)))
      (hFrF 35 (Or.inl ⟨by omega, by omega⟩)) (hFrF 36 (Or.inl ⟨by omega, by omega⟩)) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (clean_num qFETCH) (cbv 601).1 (cb_push7 dP cb_zero).1
    have fPushOK : Prov ΔF (Push7 (.var 602) (push7 dE (push7 dB .zero)) (.var 601)) :=
      push7_pushRun (termBelow_num 800 dO) (tbv 700) (tbv 602) (termBelow_push7 dE (termBelow_push7 dB tb0)) (tbv 601)
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) fOK0 fOK
    have fPushLEnd0 : Prov ΔF (Push7 (.var 600) (push7 dP (push7 dB .zero)) (.var 603)) :=
      push7_pushRun (termBelow_num 800 dX) (tbv 700) (tbv 600) (termBelow_push7 dP (termBelow_push7 dB tb0)) (tbv 603)
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) (andER fXk) fLEndRun
    have g7 := low6_qFU_stop_pa (stop := dE) (by decide) arm_4_E (cbv 602) (cbv 600) (cb_push7 dB cb_zero)
      (cb_push7 dP cb_zero) (cbv 601) (cbv 603) fTr
      (pushRun_dO_preData7 (tbv 700) tb0 (tbv 602) preData7_nil fOK0)
      (salvage7_pushRun_dO (tbv 700) (tbv 602) (tbv 600) fOK0 (andER fXk)) fPushOK fPushLEnd0
    have fPushBB : Prov ΔF (Push7 (.var 600) (push7 dP .zero) (.var 604)) :=
      push7_pushRun (termBelow_num 800 dX) (tbv 700) (tbv 600) (termBelow_push7 dP tb0) (tbv 604)
        (zero_lt_num (by decide)) (num_lt_radix (by decide)) (andER fXk) fBBrun
    have fPushLEnd : Prov ΔF (Push7 (.var 604) (push7 dB .zero) (.var 603)) :=
      push7_assoc (tbv 600) (termBelow_push7 dP tb0) (termBelow_push7 dB tb0)
        (tbv 604) (termBelow_push7 dP (termBelow_push7 dB tb0)) (tbv 603)
        (data7_to_nz7 (tbv 600) (pushRun_dX_data7 (tbv 700) tb0 (tbv 600) data7_nil (andER fXk)))
        fPushBB (push7_cons_num (d := dP) (by decide) (by decide) tb0 (termBelow_push7 dB tb0) (termBelow_push7 dB tb0) (push7_nil (termBelow_push7 dB tb0))) fPushLEnd0
    have fBBword : Prov ΔF (Blocks7 (consT (.var 700) .zero) (.var 604)) := blocks7_cons (tbv 700) tb0 tb0 (tbv 604) blocks7_nil fBBrun
    have fDbB : Prov ΔF (Data7 (.var 604)) := pushRun_dX_data7 (tbv 700) (termBelow_push7 dP tb0) (tbv 604) (data7_cons_P tb0 data7_nil) fBBrun
    have fDq1 : Prov ΔF (Data7 (.var 605)) := andEL (paid7_data7 (termBelow_succ tb0) (tbv 604) (tbv 605) (tbv 606) fDbB fPaid)
    have fNzq1 : Prov ΔF (Nz7 (.var 605)) := data7_to_nz7 (tbv 605) fDq1
    have g8 := paid_path6_pa (cb_succ cb_zero) (cbv 604) cb_zero (cb_push7 dP (cb_push7 dP cb_zero))
      (cbv 605) (cbv 606) (cb_push7 dB cb_zero) (cbv 603) (cbv 605) (cbv 607) fTr fDbB
      (blocks7_ne_zero (termBelow_consT (tbv 700) tb0) (tbv 604) (isWord_cons (tbv 700) tb0 isWord_nil) (cons_ne_zero (.var 700) .zero) fBBword)
      (pushRun_succ (termBelow_num 800 dB) tb0 tb0 tb0 (pushRun_zero (termBelow_num 800 dB) tb0))
      fPushLEnd fPaid (push7_zero_right (tbv 605) fNzq1) fREnd
    have fPosTape0 : Prov ΔF (PushRun (.num dP) (.add .zero (.var 609)) (.var 610) (.var 611)) :=
      pushRun_congr (to900 (termBelow_num 800 dP)) (to900v 609) (to900v 610) (to900v 611)
        (to900 (termBelow_num 800 dP)) (to900 (termBelow_add tb0 (tbv 609))) (to900v 610) (to900v 611)
        (eqRefl _) (eqSymm (zeroAdd (.var 609))) (eqRefl _) (eqRefl _) fPosTape
    have g9 := unpaid_path6_pa (cbv 605) cb_zero (cbv 607) cb_zero (cbv 605) (cbv 608) (cbv 609) (cbv 610) (cbv 611)
      fTr fDq1 (pushRun_zero (termBelow_num 800 dP) tb0) (push7_zero_right (tbv 605) fNzq1) fRq1 fXc fP2 fPosTape0
    have g10 := atReach_L_to_R_zero (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 35 (Or.inl ⟨by omega, by omega⟩))
      (hFrF 36 (Or.inl ⟨by omega, by omega⟩)) (hFrF 37 (Or.inl ⟨by omega, by omega⟩)) (clean_num qFETCH) (cbv 611).1
    have c12 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qSHELF) (termBelow_push7 dB tb0) (termBelow_push7 dX (tbv 600))
      (termBelow_num 800 qSTRIP) (termBelow_push7 dE (termBelow_push7 dB tb0)) (tbv 600) g1 g2
    have c13 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qSTRIP) (termBelow_push7 dE (termBelow_push7 dB tb0)) (tbv 600)
      (termBelow_num 800 qSTRIP) (tbv 601) tb0 c12 g3
    have c14 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qSTRIP) (tbv 601) tb0
      (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 601)) tb0 c13 g4
    have c15 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qRESTORE) (termBelow_push7 dP (tbv 601)) tb0
      (termBelow_num 800 qFETCH) (termBelow_push7 dP (tbv 601)) (termBelow_push7 dP tb0) c14 g5
    have c16 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qFETCH) (termBelow_push7 dP (tbv 601)) (termBelow_push7 dP tb0)
      (termBelow_num 800 qFETCH) (tbv 601) (termBelow_push7 dP (termBelow_push7 dP tb0)) c15 g6
    have c17 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qFETCH) (tbv 601) (termBelow_push7 dP (termBelow_push7 dP tb0))
      (termBelow_num 800 qFETCH) (tbv 603) (termBelow_push7 dP (termBelow_push7 dP tb0)) c16 g7
    have c18 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qFETCH) (tbv 603) (termBelow_push7 dP (termBelow_push7 dP tb0))
      (termBelow_num 800 qFETCH) (tbv 605) (tbv 607) c17 g8
    have c19 := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qFETCH) (tbv 605) (tbv 607)
      (termBelow_num 800 qFETCH) tb0 (tbv 611) c18 g9
    have cAll := atReach_trans (hFrF 850 (Or.inr (Or.inr rfl))) (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
      (cb_num qFETCH) cb_zero (cb_push7 dG (cbv 701)) (termBelow_num 800 qFETCH) tb0 (tbv 611)
      (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 611)) c19 g10
    -- Apply `positive_canonical_pa` at `w = W = [succ k]` and package `CutStepResult`!
    have hNext : Prov ΔF (NextCutState (consT (.succ (.var 700)) .zero) (.var 611)) :=
      positive_canonical_pa (termBelow_consT (termBelow_succ (tbv 700)) tb0) (termBelow_consT (termBelow_succ (tbv 700)) tb0)
        tb0 (tbv 700) tb0 tb0 (termBelow_consT tb0 tb0) (termBelow_consT (tbv 700) tb0) (termBelow_consT tb0 tb0)
        (tbv 604) (termBelow_push7 dP tb0) (tbv 605) (tbv 606) (tbv 608) (tbv 609) (tbv 607) (tbv 610) (tbv 611)
        (isWord_cons (termBelow_succ (tbv 700)) tb0 isWord_nil)
        (rev_singleton (termBelow_succ (tbv 700)))
        repZero_zero (app_nil (termBelow_consT (termBelow_succ (tbv 700)) tb0))
        isWord_nil (app_nil (termBelow_consT tb0 tb0))
        (plan_le (tbv 700) (termBelow_consT (tbv 700) tb0) tb0 tb0 (zeroLe (.var 700)))
        fBBword (blocks7_cons_zero tb0 tb0 blocks7_nil) fPaid fRq1 fXc fREnd fP2 fPosTape
    have hReach : Prov ΔF (Reach true false (.var 940) (.num qFETCH) .zero (push7 dG (.var 611))) :=
      atReach_elim (clean_var_hi (by decide)) (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 701))
        (termBelow_num 800 qFETCH) tb0 (termBelow_push7 dG (tbv 611)) cAll fAt940
    refine nextCutState_elim 630 631 632 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (termBelow_consT (termBelow_succ (tbv 700)) tb0) (tbv 611)
      ⟨not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars]⟩
      ⟨not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars]⟩
      ⟨not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]), by simp [Term.vars]⟩
      (hFrF 630 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFrF 631 (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hFrF 632 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (hG 630 (Or.inr ⟨by omega, by omega⟩)) (hG 631 (Or.inr ⟨by omega, by omega⟩)) (hG 632 (Or.inr ⟨by omega, by omega⟩)) hNext ?_
    have hFr37 : FreshInCtx 37 (nextCutBody (consT (.succ (.var 700)) .zero) (.var 611) (.var 630) (.var 631) (.var 632) :: ΔF) :=
      freshInCtx_cons (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
        (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
          (not_mem_freeVars_and (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_and (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (not_mem_freeVars_and (blocks7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (candStepWorm_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))))))
        (hFrF 37 (Or.inl ⟨by omega, by omega⟩))
    refine exE 37 hFr37 (hG 37 (Or.inl ⟨by omega, by omega⟩)) (weakHead hReach) ?_
    exact cutStepResult_intro (termOutside_var_ge (by decide)) (termBelow_consT (termBelow_succ (tbv 700)) tb0)
      (tbv 630) (tbv 631) (tbv 632) (tbv 611) (tbv 37)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (andI (weakHead assumeHead) assumeHead)
  -- Bounce `700..701 ↦ 950..951 ↦ k, xk1` and instantiate `940 ↦ t`
  have b1 := inst_trace_var (x := 700) (by decide) (hFSafe (.var 700) (.var 701) 700 (.var 950) (Or.inl ⟨by decide, by decide⟩)
    ⟨clean_var_hi (by decide), termOutside_var_ge (by decide)⟩) hCore
  rw [hFSub (.var 700) (.var 701) 700 (Or.inl ⟨by decide, by decide⟩)] at b1
  simp only [Term.subst, ↓reduceIte, show (701:Nat)≠700 by decide] at b1
  have b2 := inst_trace_var (x := 701) (by decide) (hFSafe (.var 950) (.var 701) 701 (.var 951) (Or.inl ⟨by decide, by decide⟩)
    ⟨clean_var_hi (by decide), termOutside_var_ge (by decide)⟩) b1
  rw [hFSub (.var 950) (.var 701) 701 (Or.inl ⟨by decide, by decide⟩)] at b2
  simp only [Term.subst, ↓reduceIte, show (950:Nat)≠701 by decide] at b2
  have i1 := inst_trace_var (x := 950) (by decide) (hFSafe (.var 950) (.var 951) 950 k (Or.inr (by decide))
    ⟨hk.1, fun u hu => Or.inl (hk.2 u hu)⟩) b2
  rw [hFSub (.var 950) (.var 951) 950 (Or.inr (by decide))] at i1
  simp only [Term.subst, ↓reduceIte, show (951:Nat)≠950 by decide] at i1
  have i2 := inst_trace_var (x := 951) (by decide) (hFSafe k (.var 951) 951 xk1 (Or.inr (by decide))
    ⟨hxk.1, fun u hu => Or.inl (hxk.2 u hu)⟩) i1
  rw [hFSub k (.var 951) 951 (Or.inr (by decide))] at i2
  simp only [Term.subst, ↓reduceIte, term_subst_of_not_free k 951 xk1 (termBelow_not_mem hk.2 (by omega))] at i2
  have hAll940 := impE (lift_from_trace hTr i2) hR
  have hT := allE 940 t (.imp (AtRow (.var 940) (.num qFETCH) .zero (push7 dG xk1)) (CutStepResult (.var 940) (consT (.succ k) .zero)))
    ⟨safeSubst_atRow 940 t _ _ _ _ ht.1.1, cutStepResult_safe _ _ 940 t ht.1.1 (fun u hu => Or.inl (ht.2 u hu))⟩ hAll940
  simp only [Form.subst, subst_atRow 940 t _ _ _ _ (by decide), push7_subst, term_subst_num, Term.subst, ↓reduceIte,
    cutStepResult_subst _ _ 940 (Or.inr (by decide)), consT_subst,
    term_subst_of_not_free xk1 940 t (termBelow_not_mem hxk.2 (by omega)),
    term_subst_of_not_free k 940 t (termBelow_not_mem hk.2 (by omega))] at hT
  exact impE hT hAt

/-- Converts `initExtracted` (from `Radix7Tape.initAtZero_extract`) directly into a `PushRun dX (var 0) 0`
    witness and the initial physical trace row `AtRow 0 qFETCH 0 (push7 dG v40)`. -/
theorem initExtracted_to_atRow :
    Derives (.imp initExtracted (.ex 40 (.and (PushRun (.num dX) (.var 0) .zero (.var 40))
      (AtRow .zero (.num qFETCH) .zero (push7 dG (.var 40)))))) := by
  let goal := Form.ex 40 (.and (PushRun (.num dX) (.var 0) .zero (.var 40))
    (AtRow .zero (.num qFETCH) .zero (push7 dG (.var 40))))
  have hGnf : ∀ u, (24 ≤ u ∧ u ≤ 28) ∨ (41 ≤ u ∧ u ≤ 42) → u ∉ goal.freeVars := fun u hu =>
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]) (not_mem_vars_num u qFETCH)
        (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]; omega)))))
  change Prov [] _
  refine impI ?_
  refine exE2 24 25 (freshInCtx_cons (not_mem_freeVars_ex_self 24 _) (freshInCtx_nil _))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 25 _))) (freshInCtx_nil _))
    (hGnf 24 (Or.inl ⟨by omega, by omega⟩)) (hGnf 25 (Or.inl ⟨by omega, by omega⟩)) assumeHead ?_
  let body24 := Form.and (inputCell .zero .zero)
    (.and (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm)
      (.ex 27 (.and (inputCell (.var 0) (.var 27)) (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))))
  let Δ0 := [body24, initExtracted]
  have hFr0 : ∀ u, (41 ≤ u ∧ u ≤ 42) ∨ u = 27 ∨ u = 28 → FreshInCtx u Δ0 := fun u hu => by
    have hni : u ∉ body24.freeVars := by
      have h0 : u ∉ (inputCell .zero .zero).freeVars :=
        not_mem_freeVars_slot u 24 25 .zero .zero (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars])
      have hStep : u ∉ (Form.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm).freeVars := by
        have hall : (Form.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm).freeVars.all
            (fun v => decide (v = 0 ∨ v = 24 ∨ v = 25)) = true := by decide
        intro hm; have hmem := of_decide_eq_true (List.all_eq_true.mp hall u hm); omega
      have hEnd : u ∉ (Form.ex 27 (.and (inputCell (.var 0) (.var 27))
          (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))).freeVars := by
        by_cases h27 : u = 27
        · subst h27; exact not_mem_freeVars_ex_self 27 _
        · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_slot u 24 25 (.var 0) (.var 27) (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars, h27]))
            (not_mem_freeVars_row u .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩ (by omega) (by simp [Term.vars])
              (not_mem_vars_num u qFETCH) (by simp [Term.vars]) (by simp [radix, Term.vars, term_vars_num, h27]))))
      exact not_mem_freeVars_and h0 (not_mem_freeVars_and hStep hEnd)
    exact freshInCtx_cons hni (freshInCtx_cons (initExtracted_not_free (by omega)) (freshInCtx_nil _))
  -- Prove `∀ 41, v41 ≤ v0 → ∃ 42, inputCell v41 v42 ∧ PushRun dX v41 0 v42` by `indOn 41`:
  let P (i : Term) : Form :=
    .imp (.le i (.var 0)) (.ex 42 (.and (inputCell i (.var 42)) (PushRun (.num dX) i .zero (.var 42))))
  have hPSub : ∀ i s, (P i).subst 41 s = P (i.subst 41 s) := fun i s => by
    simp only [P, Form.le, Form.ex, Form.and, Form.subst, show (42:Nat)≠41 by decide, show (0:Nat)≠41 by decide, ↓reduceIte,
      inputCell, subst_slot 41 s 24 25 _ _ (by decide) (by decide) (by decide),
      pushRun_subst _ _ _ _ 41 (Or.inl (by decide)), Term.subst, term_subst_num]
  have hInd : Prov Δ0 (.all 41 (P (.var 41))) := by
    refine indOn 41 (P (.var 41)) (hFr0 41 (Or.inl ⟨by omega, by omega⟩)) ?_ ?_
    · rw [hPSub]; simp only [Term.subst, ↓reduceIte]
      refine impI ?_
      refine exI 42 .zero _ ⟨safeSubst_slot 42 .zero 24 25 .zero (.var 42) (by decide),
        safe_of_boundIn_below (pushRun_boundIn _ _ _ _) tb0⟩ ?_
      simp only [Form.and, Form.subst, inputCell, subst_slot 42 .zero 24 25 _ _ (by decide) (by decide) (by decide),
        pushRun_subst _ _ _ _ 42 (Or.inl (by decide)), Term.subst, term_subst_num, ↓reduceIte]
      exact andI (andEL (weakHead assumeHead)) (pushRun_zero (termBelow_num 800 dX) tb0)
    · rw [hPSub]; simp only [Term.subst, ↓reduceIte]
      refine impI ?_
      let Δs := Form.le (.succ (.var 41)) (.var 0) :: P (.var 41) :: Δ0
      have hLt0 : Prov Δs (.lt (.var 41) (.var 0)) := ltOfSuccLe assumeHead
      have hLe0 : Prov Δs (.le (.var 41) (.var 0)) := leTransCtx (leOfLt (ltSuccSelf (.var 41))) assumeHead
      have hEx42 : Prov Δs (.ex 42 (.and (inputCell (.var 41) (.var 42)) (PushRun (.num dX) (.var 41) .zero (.var 42)))) :=
        impE (weakHead assumeHead) hLe0
      have hFrS : ∀ u, u = 42 ∨ u = 27 ∨ u = 28 → FreshInCtx u Δs := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_le (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_imp (not_mem_freeVars_le (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (by by_cases h42 : u = 42
                · subst h42; exact not_mem_freeVars_ex_self 42 _
                · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
                    (not_mem_freeVars_slot u 24 25 (.var 41) (.var 42) (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars, h42]))
                    (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars, h42]))))))
            (hFr0 u (by rcases hu with rfl | rfl | rfl; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))))
      have hTgtNf : ∀ u, u = 42 ∨ u = 27 ∨ u = 28 → u ∉ (Form.ex 42 (.and (inputCell (.succ (.var 41)) (.var 42))
          (PushRun (.num dX) (.succ (.var 41)) .zero (.var 42)))).freeVars := fun u hu => by
        by_cases h42 : u = 42
        · subst h42; exact not_mem_freeVars_ex_self 42 _
        · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (not_mem_freeVars_slot u 24 25 (.succ (.var 41)) (.var 42) (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars, h42]))
            (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars, h42]))))
      refine exE 42 (hFrS 42 (Or.inl rfl)) (hTgtNf 42 (Or.inl rfl)) hEx42 ?_
      let Δs1 := Form.and (inputCell (.var 41) (.var 42)) (PushRun (.num dX) (.var 41) .zero (.var 42)) :: Δs
      have hStepAll : Prov Δs1 (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm) :=
        andEL (andER (weakHead (weakHead (weakHead assumeHead))))
      have hStepAt : Prov Δs1 (inputStepLocal (.var 41)).toForm := by
        have h := bAllE 26 (.var 0) (.var 41) (inputStepLocal (.var 26)).toForm (by decide) (by decide) hStepAll (weakHead hLt0)
        have hEq : (inputStepLocal (.var 26)).toForm.subst 26 (.var 41) = (inputStepLocal (.var 41)).toForm := by decide
        rwa [hEq] at h
      have hFrS1 : ∀ u, u = 27 ∨ u = 28 → FreshInCtx u Δs1 := fun u hu =>
        freshInCtx_cons (not_mem_freeVars_and
          (not_mem_freeVars_slot u 24 25 (.var 41) (.var 42) (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (pushRun_not_free (not_mem_vars_num u dX) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
          (hFrS u (Or.inr hu))
      refine exE 27 (hFrS1 27 (Or.inl rfl)) (hTgtNf 27 (Or.inr (Or.inl rfl))) hStepAt ?_
      let b27 := Form.and (.lt (.var 27) (.succ (.var 24))) (.and (inputCell (.var 41) (.var 27))
        (TMLibPA.Trace3Seed.withSlot 28 24 25 (.succ (.var 41)) (.eq (.var 28) (push7 dX (.var 27)))).toForm)
      have hFr28 : FreshInCtx 28 (b27 :: Δs1) :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_lt (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_and (not_mem_freeVars_slot 28 24 25 (.var 41) (.var 27) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_ex_self 28 _))) (hFrS1 28 (Or.inr rfl))
      refine exE 28 hFr28 (hTgtNf 28 (Or.inr (Or.inr rfl))) (andER (andER assumeHead)) ?_
      let Δs2 := Form.and (.lt (.var 28) (.succ (.var 24))) (.and (inputCell (.succ (.var 41)) (.var 28))
        (.eq (.var 28) (push7 dX (.var 27)))) :: b27 :: Δs1
      have hEq27_42 : Prov Δs2 (.eq (.var 27) (.var 42)) :=
        inputCell_unique (i := .var 41) (a := .var 27) (b := .var 42) (by decide) (by decide) (by decide)
          (andEL (andER (weakHead assumeHead))) (andEL (weakHead (weakHead assumeHead)))
      have hEq28 : Prov Δs2 (.eq (.var 28) (push7 dX (.var 42))) :=
        eqTrans (andER (andER assumeHead)) (push7_congr dX hEq27_42)
      have hRun28 : Prov Δs2 (PushRun (.num dX) (.succ (.var 41)) .zero (.var 28)) :=
        pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 41))) (to900 tb0) (to900 (termBelow_push7 dX (tbv 42)))
          (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 41))) (to900 tb0) (to900v 28)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm hEq28)
          (pushRun_succ (termBelow_num 800 dX) (tbv 41) tb0 (tbv 42) (andER (weakHead (weakHead assumeHead))))
      refine exI 42 (.var 28) _ ⟨safeSubst_slot 42 (.var 28) 24 25 (.succ (.var 41)) (.var 42) (by decide),
        safe_of_boundIn_below (pushRun_boundIn _ _ _ _) (tbv 28)⟩ ?_
      simp only [Form.and, Form.subst, inputCell, subst_slot 42 (.var 28) 24 25 _ _ (by decide) (by decide) (by decide),
        pushRun_subst _ _ _ _ 42 (Or.inl (by decide)), Term.subst, term_subst_num, ↓reduceIte]
      exact andI (andEL (andER assumeHead)) hRun28
  -- Instantiate `hInd` at `(.var 0)` and match with `hEnd` via `inputCell_unique`
  have hAt0 : Prov Δ0 (.ex 42 (.and (inputCell (.var 0) (.var 42)) (PushRun (.num dX) (.var 0) .zero (.var 42)))) := by
    have hE := allE 41 (.var 0) (P (.var 41))
      ⟨trivial, Or.inr ⟨by decide, safeSubst_slot 41 (.var 0) 24 25 (.var 41) (.var 42) (by decide),
        safe_of_boundIn_below (pushRun_boundIn _ _ _ _) (tbv 0)⟩⟩ hInd
    rw [hPSub] at hE; simp only [Term.subst, ↓reduceIte] at hE
    exact impE hE (leRefl (.var 0))
  refine exE 42 (hFr0 42 (Or.inl ⟨by omega, by omega⟩)) (hGnf 42 (Or.inr ⟨by omega, by omega⟩)) hAt0 ?_
  let Δ1 := Form.and (inputCell (.var 0) (.var 42)) (PushRun (.num dX) (.var 0) .zero (.var 42)) :: Δ0
  have hFr27 : FreshInCtx 27 Δ1 :=
    freshInCtx_cons (not_mem_freeVars_and
      (not_mem_freeVars_slot 27 24 25 (.var 0) (.var 42) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
      (pushRun_not_free (not_mem_vars_num 27 dX) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
      (hFr0 27 (Or.inr (Or.inl rfl)))
  refine exE 27 hFr27 (hGnf 27 (Or.inl ⟨by omega, by omega⟩)) (andER (andER (weakHead assumeHead))) ?_
  let Δ2 := Form.and (inputCell (.var 0) (.var 27)) (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩) :: Δ1
  have hEq27_42 : Prov Δ2 (.eq (.var 27) (.var 42)) :=
    inputCell_unique (i := .var 0) (a := .var 27) (b := .var 42) (by decide) (by decide) (by decide)
      (andEL assumeHead) (andEL (weakHead assumeHead))
  have hAtRow0 : Prov Δ2 (AtRow .zero (.num qFETCH) .zero (push7 dG (.var 42))) :=
    atRow_congr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [radix, Term.vars, term_vars_num]) (not_mem_push7 (by simp [Term.vars]))
      (eqRefl _) (eqRefl _) (eqRefl _)
      (eqTrans (congrMulR radix hEq27_42) (mul_radix_eq_push7_dG (.var 42)))
      (andI (zeroLe (.var 1)) (andER assumeHead))
  refine exI 40 (.var 42) _ ⟨safe_of_boundIn_below (pushRun_boundIn _ _ _ _) (tbv 42),
    safeSubst_atRow 40 (.var 42) _ _ _ _ (by decide)⟩ ?_
  simp only [Form.and, Form.subst, pushRun_subst _ _ _ _ 40 (Or.inl (by decide)),
    subst_atRow 40 (.var 42) _ _ _ _ (by decide), push7_subst, term_subst_num, Term.subst, ↓reduceIte]
  exact andI (andER (weakHead assumeHead)) hAtRow0

#print axioms positive_cut_step
#print axioms positive_guard_cut
#print axioms initExtracted_to_atRow

end Stair28ToHardy.GuardSimulationPA
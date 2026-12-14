import Stair28ToHardy.WormOmegaPA

/-!
# Stair28 Terminating Worm Battle Forces `H_Hardy` Inside PA

Proves inside `BeeperPA.Spec.PA` that a β-coded terminating `CandStepWorm` battle from
`[seedTerm n]` (where `seedTerm n = 640 * (2 * n + 20)`) forces `PAKit.CNF.H_Hardy`:
`∀ n, (∃ b c D, WormBattleRun b c D n) → ∀ τ, TauO (n + 3) τ → ∃ T, HaltsIn τ n T`.
-/

namespace Stair28ToHardy.WormBattlePA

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
open Stair28ToHardy.WormMarkerPA
open Stair28ToHardy.WormOmegaPA

/-! ## 1. Required Exported Definitions -/

def seedTerm (n : Term) : Term := .mul (.num 640) (.add (.mul (.num 2) n) (.num 20))

def WormBattleRun (b c D n : Term) : Form :=
  .and (betaAt 860 b c .zero (consT (seedTerm n) .zero))
  (.and
    (.bAll 861 D
      (.ex 862 (.ex 863
        (.and (betaAt 860 b c (.var 861) (.var 862))
        (.and (betaAt 860 b c (.succ (.var 861)) (.var 863))
              (CandStepWorm (.var 862) (.var 863)))))))
    (.ex 864 (.and (betaAt 860 b c D (.var 864)) (AllZero (.var 864)))))

/-! ## 2. Basic Helpers, `inst_hi*`, and `WB` Accessors -/

/-- Canonical fixed battle assumption with `b = var 3`, `c = var 4`, `D = var 5`, `n = var 0`. -/
abbrev WB : Form := WormBattleRun (.var 3) (.var 4) (.var 5) (.var 0)

theorem term_vars_num (k : Nat) : (Term.num k).vars = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Term.num, Term.vars, ih]

theorem seedTerm_vars (n : Term) (z : Nat) (h : z ∈ (seedTerm n).vars) : z ∈ n.vars := by
  simp only [seedTerm, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, or_false, false_or] at h
  exact h

theorem termBelow_seedTerm {N : Nat} {n : Term} (hn : TermBelow N n) : TermBelow N (seedTerm n) :=
  fun z hz => hn z (seedTerm_vars n z hz)

theorem wb_freeVars (z : Nat) (h : z ∈ WB.freeVars) : z = 0 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by
  simp only [WB, WormBattleRun, Form.bAll, Form.ex, Form.and, Form.freeVars, List.mem_append, List.mem_filter,
    bne_iff_ne, ne_eq] at h
  rcases h with h1 | (⟨h2 | ⟨⟨h3 | (h4 | h5), n3⟩, n2⟩, n1⟩ | ⟨h6 | h7, n4⟩)
  · by_cases hz0 : z = 0; exact Or.inl hz0
    by_cases hz3 : z = 3; exact Or.inr (Or.inl hz3)
    by_cases hz4 : z = 4; exact Or.inr (Or.inr (Or.inl hz4))
    exact absurd h1 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (by simp [Term.vars]) (not_mem_consT_vars (fun hm => by have := seedTerm_vars _ z hm; simp [Term.vars] at this; omega) (by simp [Term.vars])))
  · simp [Term.vars] at h2; rcases h2 with rfl | rfl; exact absurd rfl n1; exact Or.inr (Or.inr (Or.inr rfl))
  · by_cases hz3 : z = 3; exact Or.inr (Or.inl hz3)
    by_cases hz4 : z = 4; exact Or.inr (Or.inr (Or.inl hz4))
    exact absurd h3 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (by simp [Term.vars]; exact n1) (by simp [Term.vars]; exact n2))
  · by_cases hz3 : z = 3; exact Or.inr (Or.inl hz3)
    by_cases hz4 : z = 4; exact Or.inr (Or.inr (Or.inl hz4))
    exact absurd h4 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (by simp [Term.vars]; exact n1) (by simp [Term.vars]; exact n3))
  · rcases candStepWorm_freeVars _ _ z h5 with hc | hc <;> simp [Term.vars] at hc
    exact absurd hc n2; exact absurd hc n3
  · by_cases hz3 : z = 3; exact Or.inr (Or.inl hz3)
    by_cases hz4 : z = 4; exact Or.inr (Or.inr (Or.inl hz4))
    by_cases hz5 : z = 5; exact Or.inr (Or.inr (Or.inr hz5))
    exact absurd h6 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      (by simp [Term.vars]; omega) (by simp [Term.vars]; exact n4))
  · have := allZero_freeVars _ z h7; simp [Term.vars] at this; exact absurd this n4

theorem wb_not_free {z : Nat} (h0 : z ≠ 0) (h3 : z ≠ 3) (h4 : z ≠ 4) (h5 : z ≠ 5) : z ∉ WB.freeVars := fun h => by
  rcases wb_freeVars z h with rfl | rfl | rfl | rfl <;> omega

theorem betaAt_boundIn (qVar : Nat) (hq1 : 800 ≤ qVar) (hq2 : qVar < 906) (b c i v : Term) :
    AllBoundIn 800 906 (betaAt qVar b c i v) :=
  allBoundIn_betaAt hq1 hq2

theorem wb_boundIn : AllBoundIn 800 934 WB :=
  allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
    (allBoundIn_and
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
            (candStepWorm_boundIn _ _)))))))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and
        (allBoundIn_betaAt (by omega) (by omega))
        (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _)))))

theorem wb_subst {x : Nat} (hx : (700 ≤ x ∧ x < 800) ∨ 940 ≤ x) (s : Term) :
    WB.subst x s = WB :=
  PAKit.ND.form_subst_of_not_free WB x s (wb_not_free (by omega) (by omega) (by omega) (by omega))

theorem betaAt_congr {Γ : List Form} (qVar : Nat) (hq1 : 800 ≤ qVar) (hq2 : qVar < 906)
    {b c i1 v1 i2 v2 : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hi1 : TermBelow 800 i1) (h1v : TermBelow 800 v1)
    (hi2 : TermBelow 800 i2) (h2v : TermBelow 800 v2)
    (ei : Prov Γ (.eq i1 i2)) (ev : Prov Γ (.eq v1 v2)) (h : Prov Γ (betaAt qVar b c i1 v1)) :
    Prov Γ (betaAt qVar b c i2 v2) := by
  have h1 : Prov Γ (betaAt qVar b c i2 v1) := by
    have hs := eqSubstCtx 906 i1 i2 (betaAt qVar b c (.var 906) v1)
      (safe_of_boundIn_below (betaAt_boundIn qVar hq1 hq2 _ _ _ _) hi1)
      (safe_of_boundIn_below (betaAt_boundIn qVar hq1 hq2 _ _ _ _) hi2) ei
      (by simpa [betaAt_subst (show qVar ≠ 906 by omega), Term.subst,
        term_subst_of_not_free b 906 _ (termBelow_not_mem hb (by omega)),
        term_subst_of_not_free c 906 _ (termBelow_not_mem hc (by omega)),
        term_subst_of_not_free v1 906 _ (termBelow_not_mem h1v (by omega))] using h)
    simpa [betaAt_subst (show qVar ≠ 906 by omega), Term.subst,
      term_subst_of_not_free b 906 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free c 906 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free v1 906 _ (termBelow_not_mem h1v (by omega))] using hs
  have hs := eqSubstCtx 906 v1 v2 (betaAt qVar b c i2 (.var 906))
    (safe_of_boundIn_below (betaAt_boundIn qVar hq1 hq2 _ _ _ _) h1v)
    (safe_of_boundIn_below (betaAt_boundIn qVar hq1 hq2 _ _ _ _) h2v) ev
    (by simpa [betaAt_subst (show qVar ≠ 906 by omega), Term.subst,
      term_subst_of_not_free b 906 _ (termBelow_not_mem hb (by omega)),
      term_subst_of_not_free c 906 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free i2 906 _ (termBelow_not_mem hi2 (by omega))] using h1)
  simpa [betaAt_subst (show qVar ≠ 906 by omega), Term.subst,
    term_subst_of_not_free b 906 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free c 906 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free i2 906 _ (termBelow_not_mem hi2 (by omega))] using hs

theorem leAntisymmCtx {Γ : List Form} {a b : Term} (h1 : Prov Γ (.le a b)) (h2 : Prov Γ (.le b a)) :
    Prov Γ (.eq a b) :=
  triCases a b
    (botE (negE (ltIrrefl a) (ltLeTransCtx assumeHead (weakHead h2))))
    assumeHead
    (botE (negE (ltIrrefl b) (ltLeTransCtx assumeHead (weakHead h1))))

/-- `exE_as` generalized to `AllBoundIn 800 934` (needed for formulas containing `CandStepWorm`). -/
theorem exE_as_934 {Γ : List Form} (y v : Nat) {p q : Form}
    (hex : Prov Γ (.ex y p))
    (hBp : AllBoundIn 800 934 p) (hv800 : v < 800)
    (hyΓ : FreshInCtx y Γ) (hyq : y ∉ q.freeVars)
    (hvΓ : FreshInCtx v Γ) (hvq : v ∉ q.freeVars) (hvp : v ∉ p.freeVars)
    (hbody : Prov (p.subst y (.var v) :: Γ) q) : Prov Γ q := by
  refine exE y hyΓ hyq hex ?_
  have hExV : Prov (p :: Γ) (.ex v (.eq (.var v) (.var y))) :=
    exI v (.var y) (.eq (.var v) (.var y)) trivial (by simp [Form.subst, Term.subst]; exact eqRefl _)
  refine exE v (freshInCtx_cons hvp hvΓ) hvq hExV ?_
  have hps : Prov (.eq (.var v) (.var y) :: p :: Γ) (p.subst y (.var v)) :=
    eqSubstCtx y (.var y) (.var v) p
      (safe_self y p) (safe_of_boundIn_below hBp (termBelow_var hv800)) (eqSymm assumeHead)
      (by rw [form_subst_self]; exact weakHead assumeHead)
  exact cut hps (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hbody)

private theorem allE_outside {Γ : List Form} {lo hi : Nat} (x : Nat) (t : Term) (p : Form)
    (hp : AllBoundIn lo hi p) (ht : TermOutside lo hi t) (h : Prov Γ (.all x p)) : Prov Γ (p.subst x t) :=
  allE x t p (safe_of_boundIn_outside hp ht) h

/-- Simultaneous instantiation helpers staging through `940..946`, leaving vars `< 700` and `[800, 934)` untouched. -/
theorem inst_hi1 {Γ : List Form} (f : Term → Form)
    (hB : ∀ t0, AllBoundIn 800 934 (f t0))
    (hSub : ∀ t0 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s, (f t0).subst v s = f (t0.subst v s))
    {t0 : Term} (h0 : TermBelow 800 t0) (hCl : Prov [] (.all 700 (f (.var 700)))) : Prov Γ (f t0) := by
  have hS := allE 700 t0 (f (.var 700)) (safe_of_boundIn_below (hB _) h0) (ofDerives (Γ := Γ) hCl)
  simpa only [hSub _ 700 (Or.inl (by decide)), Term.subst, ↓reduceIte] using hS

theorem inst_hi3 {Γ : List Form} (f : Term → Term → Term → Form)
    (hB : ∀ t0 t1 t2, AllBoundIn 800 934 (f t0 t1 t2))
    (hSub : ∀ t0 t1 t2 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s, (f t0 t1 t2).subst v s = f (t0.subst v s) (t1.subst v s) (t2.subst v s))
    {t0 t1 t2 : Term} (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2)
    (hCl : Prov [] (.all 700 (.all 701 (.all 702 (f (.var 700) (.var 701) (.var 702)))))) : Prov Γ (f t0 t1 t2) := by
  have hHi : Prov [] (.all 940 (.all 941 (.all 942 (f (.var 940) (.var 941) (.var 942))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _) ?_))
    have e0 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))))
      (termOutside_var_ge (by omega)) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ 700 (Or.inl (by decide)), Term.subst] at e0
    have e1 := allE_outside (lo := 702) (hi := 934) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) (termOutside_var_ge (by omega)) e0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, ↓reduceIte, hSub _ _ _ 701 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 701 by decide] at e1
    have e2 := allE_outside (lo := 800) (hi := 934) 702 (.var 942) _ (hB _ _ _) (termOutside_var_ge (by omega)) e1
    simpa only [hSub _ _ _ 702 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide] using e2
  have i0 := allE_below (lo := 800) (hi := 943) 940 t0 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _)))) h0 (ofDerives (Γ := Γ) hHi)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, ↓reduceIte, hSub _ _ _ 940 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE_below (lo := 800) (hi := 943) 941 t1 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) h1 i0
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, ↓reduceIte, hSub _ _ _ 941 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 941 _ (termBelow_not_mem h0 (by omega))] at i1
  have i2 := allE_below (lo := 800) (hi := 934) 942 t2 _ (hB _ _ _) h2 i1
  simpa only [hSub _ _ _ 942 (Or.inr (by decide)), Term.subst, ↓reduceIte, term_subst_of_not_free t0 942 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 942 _ (termBelow_not_mem h1 (by omega))] using i2

theorem inst_hi5 {Γ : List Form} (f : Term → Term → Term → Term → Term → Form)
    (hB : ∀ t0 t1 t2 t3 t4, AllBoundIn 800 934 (f t0 t1 t2 t3 t4))
    (hSub : ∀ t0 t1 t2 t3 t4 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (f t0 t1 t2 t3 t4).subst v s = f (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s))
    {t0 t1 t2 t3 t4 : Term} (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2) (h3 : TermBelow 800 t3) (h4 : TermBelow 800 t4)
    (hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)))))))) :
    Prov Γ (f t0 t1 t2 t3 t4) := by
  have hHi : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (f (.var 940) (.var 941) (.var 942) (.var 943) (.var 944))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _) (allI 943 (freshInCtx_nil _) (allI 944 (freshInCtx_nil _) ?_))))
    have e0 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))))
      (termOutside_var_ge (by omega)) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide, show (704 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e0
    have e1 := allE_outside (lo := 702) (hi := 934) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))) (termOutside_var_ge (by omega)) e0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide, ↓reduceIte, hSub _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 701 by decide] at e1
    have e2 := allE_outside (lo := 703) (hi := 934) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))) (termOutside_var_ge (by omega)) e1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, ↓reduceIte, hSub _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide] at e2
    have e3 := allE_outside (lo := 704) (hi := 934) 703 (.var 943) _ (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))) (termOutside_var_ge (by omega)) e2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, ↓reduceIte, hSub _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide] at e3
    have e4 := allE_outside (lo := 800) (hi := 934) 704 (.var 944) _ (hB _ _ _ _ _) (termOutside_var_ge (by omega)) e3
    simpa only [hSub _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (940 : Nat) ≠ 704 by decide, show (941 : Nat) ≠ 704 by decide, show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide] using e4
  have i0 := allE_below (lo := 800) (hi := 945) 940 t0 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))))) h0 (ofDerives (Γ := Γ) hHi)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide, show (944 : Nat) ≠ 940 by decide, ↓reduceIte, hSub _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE_below (lo := 800) (hi := 945) 941 t1 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))) h1 i0
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, show (944 : Nat) ≠ 941 by decide, ↓reduceIte, hSub _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 941 _ (termBelow_not_mem h0 (by omega))] at i1
  have i2 := allE_below (lo := 800) (hi := 945) 942 t2 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))) h2 i1
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, ↓reduceIte, hSub _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 942 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 942 _ (termBelow_not_mem h1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 945) 943 t3 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))) h3 i2
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, ↓reduceIte, hSub _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 943 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 943 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 943 _ (termBelow_not_mem h2 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 934) 944 t4 _ (hB _ _ _ _ _) h4 i3
  simpa only [hSub _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst, ↓reduceIte, term_subst_of_not_free t0 944 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 944 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 944 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 944 _ (termBelow_not_mem h3 (by omega))] using i4

theorem inst_hi7 {Γ : List Form} (f : Term → Term → Term → Term → Term → Term → Term → Form)
    (hB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 934 (f t0 t1 t2 t3 t4 t5 t6))
    (hSub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (f t0 t1 t2 t3 t4 t5 t6).subst v s = f (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s))
    {t0 t1 t2 t3 t4 t5 t6 : Term}
    (h0 : TermBelow 800 t0) (h1 : TermBelow 800 t1) (h2 : TermBelow 800 t2) (h3 : TermBelow 800 t3)
    (h4 : TermBelow 800 t4) (h5 : TermBelow 800 t5) (h6 : TermBelow 800 t6)
    (hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (f (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))))))) :
    Prov Γ (f t0 t1 t2 t3 t4 t5 t6) := by
  have hHi : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (.all 945 (.all 946
      (f (.var 940) (.var 941) (.var 942) (.var 943) (.var 944) (.var 945) (.var 946))))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _) (allI 943 (freshInCtx_nil _)
      (allI 944 (freshInCtx_nil _) (allI 945 (freshInCtx_nil _) (allI 946 (freshInCtx_nil _) ?_))))))
    have e0 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))))
      (termOutside_var_ge (by omega)) hCl
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide, show (703 : Nat) ≠ 700 by decide, show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, show (706 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e0
    have e1 := allE_outside (lo := 702) (hi := 934) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))) (termOutside_var_ge (by omega)) e0
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide, show (704 : Nat) ≠ 701 by decide, show (705 : Nat) ≠ 701 by decide, show (706 : Nat) ≠ 701 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 701 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 701 by decide] at e1
    have e2 := allE_outside (lo := 703) (hi := 934) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))) (termOutside_var_ge (by omega)) e1
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide, show (705 : Nat) ≠ 702 by decide, show (706 : Nat) ≠ 702 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 702 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide] at e2
    have e3 := allE_outside (lo := 704) (hi := 934) 703 (.var 943) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))) (termOutside_var_ge (by omega)) e2
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide] at e3
    have e4 := allE_outside (lo := 705) (hi := 934) 704 (.var 944) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))) (termOutside_var_ge (by omega)) e3
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 704 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 704 by decide, show (941 : Nat) ≠ 704 by decide, show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide] at e4
    have e5 := allE_outside (lo := 706) (hi := 934) 705 (.var 945) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))) (termOutside_var_ge (by omega)) e4
    simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 705 (Or.inl (by decide)), Term.subst, show (940 : Nat) ≠ 705 by decide, show (941 : Nat) ≠ 705 by decide, show (942 : Nat) ≠ 705 by decide, show (943 : Nat) ≠ 705 by decide, show (944 : Nat) ≠ 705 by decide] at e5
    have e6 := allE_outside (lo := 800) (hi := 934) 706 (.var 946) _ (hB _ _ _ _ _ _ _) (termOutside_var_ge (by omega)) e5
    simpa only [hSub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (940 : Nat) ≠ 706 by decide, show (941 : Nat) ≠ 706 by decide, show (942 : Nat) ≠ 706 by decide, show (943 : Nat) ≠ 706 by decide, show (944 : Nat) ≠ 706 by decide, show (945 : Nat) ≠ 706 by decide] using e6
  have i0 := allE_below (lo := 800) (hi := 947) 940 t0 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))))) h0 (ofDerives (Γ := Γ) hHi)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide, show (944 : Nat) ≠ 940 by decide, show (945 : Nat) ≠ 940 by decide, show (946 : Nat) ≠ 940 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 940 (Or.inr (by decide)), Term.subst] at i0
  have i1 := allE_below (lo := 800) (hi := 947) 941 t1 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))))) h1 i0
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, show (944 : Nat) ≠ 941 by decide, show (945 : Nat) ≠ 941 by decide, show (946 : Nat) ≠ 941 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 941 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 941 _ (termBelow_not_mem h0 (by omega))] at i1
  have i2 := allE_below (lo := 800) (hi := 947) 942 t2 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))))) h2 i1
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, show (945 : Nat) ≠ 942 by decide, show (946 : Nat) ≠ 942 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 942 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 942 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 942 _ (termBelow_not_mem h1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 947) 943 t3 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))))) h3 i2
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, show (945 : Nat) ≠ 943 by decide, show (946 : Nat) ≠ 943 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 943 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 943 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 943 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 943 _ (termBelow_not_mem h2 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 947) 944 t4 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _)))) h4 i3
  simp only [Form.subst, show (945 : Nat) ≠ 944 by decide, show (946 : Nat) ≠ 944 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 944 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 944 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 944 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 944 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 944 _ (termBelow_not_mem h3 (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 947) 945 t5 _ (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _ _))) h5 i4
  simp only [Form.subst, show (946 : Nat) ≠ 945 by decide, ↓reduceIte, hSub _ _ _ _ _ _ _ 945 (Or.inr (by decide)), Term.subst, term_subst_of_not_free t0 945 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 945 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 945 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 945 _ (termBelow_not_mem h3 (by omega)), term_subst_of_not_free t4 945 _ (termBelow_not_mem h4 (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 934) 946 t6 _ (hB _ _ _ _ _ _ _) h6 i5
  simpa only [hSub _ _ _ _ _ _ _ 946 (Or.inr (by decide)), Term.subst, ↓reduceIte, term_subst_of_not_free t0 946 _ (termBelow_not_mem h0 (by omega)), term_subst_of_not_free t1 946 _ (termBelow_not_mem h1 (by omega)), term_subst_of_not_free t2 946 _ (termBelow_not_mem h2 (by omega)), term_subst_of_not_free t3 946 _ (termBelow_not_mem h3 (by omega)), term_subst_of_not_free t4 946 _ (termBelow_not_mem h4 (by omega)), term_subst_of_not_free t5 946 _ (termBelow_not_mem h5 (by omega))] using i6

theorem wb_step {Γ : List Form} {p : Term} (hp : TermBelow 800 p)
    (hWB : Prov Γ WB) (hLt : Prov Γ (.lt p (.var 5))) :
    Prov Γ (.ex 862 (.ex 863
      (.and (betaAt 860 (.var 3) (.var 4) p (.var 862))
      (.and (betaAt 860 (.var 3) (.var 4) (.succ p) (.var 863))
            (CandStepWorm (.var 862) (.var 863)))))) := by
  have hB : AllBoundIn 800 934 (.ex 862 (.ex 863
      (.and (betaAt 860 (.var 3) (.var 4) (.var 861) (.var 862))
      (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 861)) (.var 863))
            (CandStepWorm (.var 862) (.var 863)))))) :=
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _))
      (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _))
        (candStepWorm_boundIn _ _))))
  have hE := bAllE 861 (.var 5) p _ (by simp [Term.vars]) (safe_of_boundIn_below hB hp) (andEL (andER hWB)) hLt
  simpa only [Form.ex, Form.and, Form.subst, show (862 : Nat) ≠ 861 by decide, show (863 : Nat) ≠ 861 by decide, ↓reduceIte,
    betaAt_subst (show (860 : Nat) ≠ 861 by decide), candStepWorm_subst _ _ 861 (Or.inl (by decide)), Term.subst,
    show (3 : Nat) ≠ 861 by decide, show (4 : Nat) ≠ 861 by decide] using hE

/-! ## 3. `CreditAt`, `OrdLtAt`, `OrdLeAt`, and `ordLtAt_step` -/

/-- `CreditAt p sz`: at step `p`, the battle worm exists and has `wormSize ≥ sz` (binders `836..838`). -/
def CreditAt (p sz : Term) : Form :=
  .ex 836 (.ex 837 (.ex 838
    (.and (betaAt 860 (.var 3) (.var 4) p (.var 836))
    (.and (SumSize (.var 836) (.var 837) (.var 838))
          (.le sz (.var 838))))))

theorem creditAt_boundIn (p sz : Term) : AllBoundIn 800 906 (CreditAt p sz) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
      (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _)))))

theorem creditAt_freeVars (p sz : Term) (z : Nat) (h : z ∈ (CreditAt p sz).freeVars) :
    z ∈ p.vars ∨ z ∈ sz.vars ∨ z = 3 ∨ z = 4 := by
  simp only [CreditAt, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨h1 | (h2 | (h3 | h4)), n8⟩, n7⟩, n6⟩
  · by_cases h3 : z = 3; exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : z = 4; exact Or.inr (Or.inr (Or.inr h4))
    by_cases hp : z ∈ p.vars; exact Or.inl hp
    exact absurd h1 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hp (by simp [Term.vars]; exact n6))
  · rcases sumSize_freeVars _ _ _ z h2 with hs | hs | hs <;> simp [Term.vars] at hs
    exact absurd hs n6; exact absurd hs n7; exact absurd hs n8
  · exact Or.inr (Or.inl h3)
  · simp [Term.vars] at h4; exact absurd h4 n8

theorem creditAt_not_free {p sz : Term} {z : Nat} (hp : z ∉ p.vars) (hsz : z ∉ sz.vars) (h3 : z ≠ 3) (h4 : z ≠ 4) :
    z ∉ (CreditAt p sz).freeVars := fun h => by
  rcases creditAt_freeVars p sz z h with h1 | h2 | rfl | rfl
  · exact hp h1
  · exact hsz h2
  · exact h3 rfl
  · exact h4 rfl

theorem creditAt_subst (p sz : Term) (x : Nat) (hx : (x < 900 ∨ 906 ≤ x) ∧ (x < 836 ∨ 839 ≤ x) ∧ x ≠ 860 ∧ x ≠ 3 ∧ x ≠ 4) (s : Term) :
    (CreditAt p sz).subst x s = CreditAt (p.subst x s) (sz.subst x s) := by
  have n6 : (836 : Nat) ≠ x := by omega
  have n7 : (837 : Nat) ≠ x := by omega
  have n8 : (838 : Nat) ≠ x := by omega
  have n3 : (3 : Nat) ≠ x := by omega
  have n4 : (4 : Nat) ≠ x := by omega
  have n60 : (860 : Nat) ≠ x := by omega
  simp only [CreditAt, Form.ex, Form.and, Form.le, Form.subst, n6, n7, n8, ↓reduceIte,
    betaAt_subst n60, sumSize_subst _ _ _ x hx.1, Term.subst, n3, n4]

theorem creditAt_congr {Γ : List Form} {p1 sz1 p2 sz2 : Term}
    (hp1 : TermBelow 800 p1) (hsz1 : TermBelow 800 sz1) (hp2 : TermBelow 800 p2) (hsz2 : TermBelow 800 sz2)
    (ep : Prov Γ (.eq p1 p2)) (esz : Prov Γ (.eq sz1 sz2)) (h : Prov Γ (CreditAt p1 sz1)) :
    Prov Γ (CreditAt p2 sz2) := by
  have h1 : Prov Γ (CreditAt p2 sz1) := by
    have hs := eqSubstCtx 906 p1 p2 (CreditAt (.var 906) sz1)
      (safe_of_boundIn_below (creditAt_boundIn _ _) hp1) (safe_of_boundIn_below (creditAt_boundIn _ _) hp2) ep
      (by simpa [creditAt_subst _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
        Term.subst, term_subst_of_not_free sz1 906 _ (termBelow_not_mem hsz1 (by omega))] using h)
    simpa [creditAt_subst _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
      Term.subst, term_subst_of_not_free sz1 906 _ (termBelow_not_mem hsz1 (by omega))] using hs
  have hs := eqSubstCtx 906 sz1 sz2 (CreditAt p2 (.var 906))
    (safe_of_boundIn_below (creditAt_boundIn _ _) hsz1) (safe_of_boundIn_below (creditAt_boundIn _ _) hsz2) esz
    (by simpa [creditAt_subst _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
      Term.subst, term_subst_of_not_free p2 906 _ (termBelow_not_mem hp2 (by omega))] using h1)
  simpa [creditAt_subst _ _ 906 ⟨Or.inr (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
    Term.subst, term_subst_of_not_free p2 906 _ (termBelow_not_mem hp2 (by omega))] using hs

theorem creditAt_intro {Γ : List Form} {p sz W s szW : Term}
    (hp : TermBelow 800 p) (hsz : TermBelow 800 sz) (hW : TermBelow 800 W) (hs : TermBelow 800 s) (hszW : TermBelow 800 szW)
    (hB : Prov Γ (betaAt 860 (.var 3) (.var 4) p W)) (hSS : Prov Γ (SumSize W s szW)) (hLe : Prov Γ (.le sz szW)) :
    Prov Γ (CreditAt p sz) := by
  refine exI_below 836 W _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _))))) hW ?_
  simp only [Form.ex, Form.and, Form.le, Form.subst, show (837 : Nat) ≠ 836 by decide, show (838 : Nat) ≠ 836 by decide, ↓reduceIte,
    betaAt_subst (show (860 : Nat) ≠ 836 by decide), sumSize_subst _ _ _ 836 (Or.inl (by decide)), Term.subst,
    show (3 : Nat) ≠ 836 by decide, show (4 : Nat) ≠ 836 by decide,
    term_subst_of_not_free p 836 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free sz 836 _ (termBelow_not_mem hsz (by omega))]
  refine exI_below 837 s _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _)))) hs ?_
  simp only [Form.subst, show (838 : Nat) ≠ 837 by decide, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 837 by decide),
    sumSize_subst _ _ _ 837 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 837 by decide, show (4 : Nat) ≠ 837 by decide,
    term_subst_of_not_free p 837 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free sz 837 _ (termBelow_not_mem hsz (by omega)),
    term_subst_of_not_free W 837 _ (termBelow_not_mem hW (by omega))]
  refine exI_below 838 szW _ (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
    (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _))) hszW ?_
  simp only [Form.subst, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 838 by decide),
    sumSize_subst _ _ _ 838 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 838 by decide, show (4 : Nat) ≠ 838 by decide,
    term_subst_of_not_free p 838 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free sz 838 _ (termBelow_not_mem hsz (by omega)),
    term_subst_of_not_free W 838 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free s 838 _ (termBelow_not_mem hs (by omega))]
  exact andI hB (andI hSS hLe)

theorem creditAt_mono {Γ : List Form} {p sz1 sz2 : Term}
    (hp : TermBelow 800 p) (hsz1 : TermBelow 800 sz1) (hsz2 : TermBelow 800 sz2)
    (hLe : Prov Γ (.le sz1 sz2)) (hC : Prov Γ (CreditAt p sz2)) : Prov Γ (CreditAt p sz1) := by
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.imp (.le (.var 701) (.var 702)) (.imp (CreditAt (.var 700) (.var 702)) (CreditAt (.var 700) (.var 701))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI ?_))))
    have hFr : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ (836 ≤ z ∧ z ≤ 838) → FreshInCtx z [CreditAt (.var 700) (.var 702), .le (.var 701) (.var 702)] := fun z hz =>
      freshInCtx_cons (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
        (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ (836 ≤ z ∧ z ≤ 838) → z ∉ (CreditAt (.var 700) (.var 701)).freeVars := fun z hz =>
      creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega)
    refine exE3_as 836 837 838 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _)))
      ⟨by omega, by omega, by omega⟩
      ⟨hFr 836 (Or.inr (by omega)), hFr 837 (Or.inr (by omega)), hFr 838 (Or.inr (by omega))⟩
      ⟨hGNF 836 (Or.inr (by omega)), hGNF 837 (Or.inr (by omega)), hGNF 838 (Or.inr (by omega))⟩
      ⟨hFr 10 (Or.inl (by omega)), hFr 11 (Or.inl (by omega)), hFr 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm))⟩ ?_
    haveP hU : Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 10)) (.and (SumSize (.var 10) (.var 11) (.var 12)) (.le (.var 702) (.var 12))) := by
      simpa only [Form.and, Form.le, Form.subst, betaAt_subst (show (860 : Nat) ≠ 836 by decide), betaAt_subst (show (860 : Nat) ≠ 837 by decide),
        betaAt_subst (show (860 : Nat) ≠ 838 by decide), sumSize_subst _ _ _ 836 (Or.inl (by decide)), sumSize_subst _ _ _ 837 (Or.inl (by decide)),
        sumSize_subst _ _ _ 838 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 836 by decide, show (3 : Nat) ≠ 837 by decide, show (3 : Nat) ≠ 838 by decide,
        show (4 : Nat) ≠ 836 by decide, show (4 : Nat) ≠ 837 by decide, show (4 : Nat) ≠ 838 by decide,
        show (700 : Nat) ≠ 836 by decide, show (700 : Nat) ≠ 837 by decide, show (700 : Nat) ≠ 838 by decide,
        show (702 : Nat) ≠ 836 by decide, show (702 : Nat) ≠ 837 by decide, show (702 : Nat) ≠ 838 by decide,
        show (10 : Nat) ≠ 837 by decide, show (10 : Nat) ≠ 838 by decide, show (11 : Nat) ≠ 838 by decide,
        show (837 : Nat) ≠ 836 by decide, show (838 : Nat) ≠ 836 by decide, show (838 : Nat) ≠ 837 by decide] using assumeHead
    exact creditAt_intro (tbv 700) (tbv 701) (tbv 10) (tbv 11) (tbv 12) (andEL hU) (andEL (andER hU))
      (leTransCtx (weakHead (weakHead assumeHead)) (andER (andER hU)))
  have hI := inst_hi3 (Γ := Γ) (fun p' sz1' sz2' => .imp (.le sz1' sz2') (.imp (CreditAt p' sz2') (CreditAt p' sz1')))
    (fun _ _ _ => allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _))))
    (fun _ _ _ v hv _ => by simp only [Form.le, Form.subst, creditAt_subst _ _ v ⟨by omega, by omega, by omega, by omega, by omega⟩, Term.subst])
    hp hsz1 hsz2 hCl
  exact impE (impE hI hLe) hC

theorem creditAt_zero {Γ : List Form} (hWB : Prov Γ WB) : Prov Γ (CreditAt .zero (seedTerm (.var 0))) := by
  have hS : Prov Γ (SumSize (consT (seedTerm (.var 0)) .zero) (.add (seedTerm (.var 0)) .zero) (.add (.succ (seedTerm (.var 0))) .zero)) :=
    sumSize_cons (termBelow_seedTerm (tbv 0)) tb0 tb0 tb0 sumSize_nil
  exact creditAt_intro tb0 (termBelow_seedTerm (tbv 0)) (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0)
    (termBelow_add (termBelow_seedTerm (tbv 0)) tb0) (termBelow_add (termBelow_succ (termBelow_seedTerm (tbv 0))) tb0)
    (andEL hWB) hS (leRwR _ (eqSymm (addZero _)) (leOfLt (leRefl _)))

/-- `OrdLtAt p a`: at step `p`, `rawCanonWorm(a) <_{lex} strip(W_p)` (binders `833..835`). -/
def OrdLtAt (p a : Term) : Form :=
  .ex 833 (.ex 834 (.ex 835
    (.and (betaAt 860 (.var 3) (.var 4) p (.var 833))
    (.and (StripOf (.var 833) (.var 834))
    (.and (RawCanonWorm a (.var 835))
          (WormLtLex (.var 835) (.var 834)))))))

/-- `OrdLeAt p a`: at step `p`, `rawCanonWorm(a) ≤_{lex} strip(W_p)` (binders `833..835`). -/
def OrdLeAt (p a : Term) : Form :=
  .ex 833 (.ex 834 (.ex 835
    (.and (betaAt 860 (.var 3) (.var 4) p (.var 833))
    (.and (StripOf (.var 833) (.var 834))
    (.and (RawCanonWorm a (.var 835))
          (WormLeLex (.var 835) (.var 834)))))))

theorem ordLtAt_boundIn (p a : Term) : AllBoundIn 800 906 (OrdLtAt p a) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
    (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))))))

theorem ordLeAt_boundIn (p a : Term) : AllBoundIn 800 906 (OrdLeAt p a) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
    (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_eq _ _ _ _)))))))

theorem ordLtAt_freeVars (p a : Term) (z : Nat) (h : z ∈ (OrdLtAt p a).freeVars) :
    z ∈ p.vars ∨ z ∈ a.vars ∨ z = 3 ∨ z = 4 := by
  simp only [OrdLtAt, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨h1 | (h2 | (h3 | h4)), n5⟩, n4⟩, n3⟩
  · by_cases h3 : z = 3; exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : z = 4; exact Or.inr (Or.inr (Or.inr h4))
    by_cases hp : z ∈ p.vars; exact Or.inl hp
    exact absurd h1 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hp (by simp [Term.vars]; exact n3))
  · rcases stripOf_freeVars _ _ z h2 with hs | hs <;> simp [Term.vars] at hs; exact absurd hs n3; exact absurd hs n4
  · rcases rawCanonWorm_freeVars _ _ z h3 with hr | hr; exact Or.inr (Or.inl hr); simp [Term.vars] at hr; exact absurd hr n5
  · rcases wormLtLex_freeVars _ _ z h4 with hw | hw <;> simp [Term.vars] at hw; exact absurd hw n5; exact absurd hw n4

theorem ordLtAt_not_free {p a : Term} {z : Nat} (hp : z ∉ p.vars) (ha : z ∉ a.vars) (h3 : z ≠ 3) (h4 : z ≠ 4) :
    z ∉ (OrdLtAt p a).freeVars := fun h => by
  rcases ordLtAt_freeVars p a z h with h1 | h2 | rfl | rfl
  · exact hp h1
  · exact ha h2
  · exact h3 rfl
  · exact h4 rfl

theorem ordLeAt_freeVars (p a : Term) (z : Nat) (h : z ∈ (OrdLeAt p a).freeVars) :
    z ∈ p.vars ∨ z ∈ a.vars ∨ z = 3 ∨ z = 4 := by
  simp only [OrdLeAt, WormLeLex, Form.ex, Form.and, Form.or, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | h6)))), n5⟩, n4⟩, n3⟩
  · by_cases h3 : z = 3; exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : z = 4; exact Or.inr (Or.inr (Or.inr h4))
    by_cases hp : z ∈ p.vars; exact Or.inl hp
    exact absurd h1 (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hp (by simp [Term.vars]; exact n3))
  · rcases stripOf_freeVars _ _ z h2 with hs | hs <;> simp [Term.vars] at hs; exact absurd hs n3; exact absurd hs n4
  · rcases rawCanonWorm_freeVars _ _ z h3 with hr | hr; exact Or.inr (Or.inl hr); simp [Term.vars] at hr; exact absurd hr n5
  · rcases wormLtLex_freeVars _ _ z h4 with hw | hw <;> simp [Term.vars] at hw; exact absurd hw n5; exact absurd hw n4
  · simp [Term.vars] at h5; exact absurd h5 n5
  · simp [Term.vars] at h6; exact absurd h6 n4

theorem ordLeAt_not_free {p a : Term} {z : Nat} (hp : z ∉ p.vars) (ha : z ∉ a.vars) (h3 : z ≠ 3) (h4 : z ≠ 4) :
    z ∉ (OrdLeAt p a).freeVars := fun h => by
  rcases ordLeAt_freeVars p a z h with h1 | h2 | rfl | rfl
  · exact hp h1
  · exact ha h2
  · exact h3 rfl
  · exact h4 rfl

theorem ordLtAt_subst (p a : Term) (x : Nat) (hx : (x < 830 ∨ (836 ≤ x ∧ x < 900) ∨ 906 ≤ x) ∧ x ≠ 860 ∧ x ≠ 3 ∧ x ≠ 4) (s : Term) :
    (OrdLtAt p a).subst x s = OrdLtAt (p.subst x s) (a.subst x s) := by
  have n3 : (833 : Nat) ≠ x := by omega
  have n4 : (834 : Nat) ≠ x := by omega
  have n5 : (835 : Nat) ≠ x := by omega
  have nv3 : (3 : Nat) ≠ x := by omega
  have nv4 : (4 : Nat) ≠ x := by omega
  have n60 : (860 : Nat) ≠ x := by omega
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  have hxS : x < 830 ∨ (833 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
  simp only [OrdLtAt, Form.ex, Form.and, Form.subst, n3, n4, n5, ↓reduceIte,
    betaAt_subst n60, stripOf_subst _ _ x hxS, rawCanonWorm_subst _ _ x hx9, wormLtLex_subst _ _ x hx9, Term.subst, nv3, nv4]

theorem ordLeAt_subst (p a : Term) (x : Nat) (hx : (x < 830 ∨ (836 ≤ x ∧ x < 900) ∨ 906 ≤ x) ∧ x ≠ 860 ∧ x ≠ 3 ∧ x ≠ 4) (s : Term) :
    (OrdLeAt p a).subst x s = OrdLeAt (p.subst x s) (a.subst x s) := by
  have n3 : (833 : Nat) ≠ x := by omega
  have n4 : (834 : Nat) ≠ x := by omega
  have n5 : (835 : Nat) ≠ x := by omega
  have nv3 : (3 : Nat) ≠ x := by omega
  have nv4 : (4 : Nat) ≠ x := by omega
  have n60 : (860 : Nat) ≠ x := by omega
  have hx9 : x < 900 ∨ 906 ≤ x := by omega
  have hxS : x < 830 ∨ (833 ≤ x ∧ x < 900) ∨ 906 ≤ x := by omega
  simp only [OrdLeAt, WormLeLex, Form.ex, Form.and, Form.or, Form.subst, n3, n4, n5, ↓reduceIte,
    betaAt_subst n60, stripOf_subst _ _ x hxS, rawCanonWorm_subst _ _ x hx9, wormLtLex_subst _ _ x hx9, Term.subst, nv3, nv4]

theorem ordLtAt_congr {Γ : List Form} {p1 a1 p2 a2 : Term}
    (hp1 : TermBelow 800 p1) (ha1 : TermBelow 800 a1) (hp2 : TermBelow 800 p2) (ha2 : TermBelow 800 a2)
    (ep : Prov Γ (.eq p1 p2)) (ea : Prov Γ (.eq a1 a2)) (h : Prov Γ (OrdLtAt p1 a1)) :
    Prov Γ (OrdLtAt p2 a2) := by
  have h1 : Prov Γ (OrdLtAt p2 a1) := by
    have hs := eqSubstCtx 906 p1 p2 (OrdLtAt (.var 906) a1)
      (safe_of_boundIn_below (ordLtAt_boundIn _ _) hp1) (safe_of_boundIn_below (ordLtAt_boundIn _ _) hp2) ep
      (by simpa [ordLtAt_subst _ _ 906 ⟨Or.inr (Or.inr (by decide)), by decide, by decide, by decide⟩,
        Term.subst, term_subst_of_not_free a1 906 _ (termBelow_not_mem ha1 (by omega))] using h)
    simpa [ordLtAt_subst _ _ 906 ⟨Or.inr (Or.inr (by decide)), by decide, by decide, by decide⟩,
      Term.subst, term_subst_of_not_free a1 906 _ (termBelow_not_mem ha1 (by omega))] using hs
  have hs := eqSubstCtx 906 a1 a2 (OrdLtAt p2 (.var 906))
    (safe_of_boundIn_below (ordLtAt_boundIn _ _) ha1) (safe_of_boundIn_below (ordLtAt_boundIn _ _) ha2) ea
    (by simpa [ordLtAt_subst _ _ 906 ⟨Or.inr (Or.inr (by decide)), by decide, by decide, by decide⟩,
      Term.subst, term_subst_of_not_free p2 906 _ (termBelow_not_mem hp2 (by omega))] using h1)
  simpa [ordLtAt_subst _ _ 906 ⟨Or.inr (Or.inr (by decide)), by decide, by decide, by decide⟩,
    Term.subst, term_subst_of_not_free p2 906 _ (termBelow_not_mem hp2 (by omega))] using hs

theorem ordLtAt_intro {Γ : List Form} {p a W Y M : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hW : TermBelow 800 W) (hY : TermBelow 800 Y) (hM : TermBelow 800 M)
    (hB : Prov Γ (betaAt 860 (.var 3) (.var 4) p W)) (hS : Prov Γ (StripOf W Y))
    (hR : Prov Γ (RawCanonWorm a M)) (hLt : Prov Γ (WormLtLex M Y)) : Prov Γ (OrdLtAt p a) := by
  refine exI_below 833 W _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _)))))) hW ?_
  simp only [Form.ex, Form.and, Form.subst, show (834 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 833 by decide, ↓reduceIte,
    betaAt_subst (show (860 : Nat) ≠ 833 by decide), stripOf_subst _ _ 833 (Or.inr (Or.inl (by decide))),
    rawCanonWorm_subst _ _ 833 (Or.inl (by decide)), wormLtLex_subst _ _ 833 (Or.inl (by decide)), Term.subst,
    show (3 : Nat) ≠ 833 by decide, show (4 : Nat) ≠ 833 by decide,
    term_subst_of_not_free p 833 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 833 _ (termBelow_not_mem ha (by omega))]
  refine exI_below 834 Y _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))))) hY ?_
  simp only [Form.subst, show (835 : Nat) ≠ 834 by decide, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 834 by decide),
    stripOf_subst _ _ 834 (Or.inr (Or.inl (by decide))), rawCanonWorm_subst _ _ 834 (Or.inl (by decide)),
    wormLtLex_subst _ _ 834 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 834 by decide, show (4 : Nat) ≠ 834 by decide,
    term_subst_of_not_free p 834 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 834 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free W 834 _ (termBelow_not_mem hW (by omega))]
  refine exI_below 835 M _ (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
    (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _)))) hM ?_
  simp only [Form.subst, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 835 by decide),
    stripOf_subst _ _ 835 (Or.inr (Or.inl (by decide))), rawCanonWorm_subst _ _ 835 (Or.inl (by decide)),
    wormLtLex_subst _ _ 835 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 835 by decide, show (4 : Nat) ≠ 835 by decide,
    term_subst_of_not_free p 835 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 835 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free W 835 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free Y 835 _ (termBelow_not_mem hY (by omega))]
  exact andI hB (andI hS (andI hR hLt))

theorem ordLeAt_intro {Γ : List Form} {p a W Y M : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hW : TermBelow 800 W) (hY : TermBelow 800 Y) (hM : TermBelow 800 M)
    (hB : Prov Γ (betaAt 860 (.var 3) (.var 4) p W)) (hS : Prov Γ (StripOf W Y))
    (hR : Prov Γ (RawCanonWorm a M)) (hLe : Prov Γ (WormLeLex M Y)) : Prov Γ (OrdLeAt p a) := by
  refine exI_below 833 W _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_eq _ _ _ _))))))) hW ?_
  simp only [WormLeLex, Form.ex, Form.and, Form.or, Form.subst, show (834 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 833 by decide, ↓reduceIte,
    betaAt_subst (show (860 : Nat) ≠ 833 by decide), stripOf_subst _ _ 833 (Or.inr (Or.inl (by decide))),
    rawCanonWorm_subst _ _ 833 (Or.inl (by decide)), wormLtLex_subst _ _ 833 (Or.inl (by decide)), Term.subst,
    show (3 : Nat) ≠ 833 by decide, show (4 : Nat) ≠ 833 by decide,
    term_subst_of_not_free p 833 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 833 _ (termBelow_not_mem ha (by omega))]
  refine exI_below 834 Y _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_eq _ _ _ _)))))) hY ?_
  simp only [Form.subst, show (835 : Nat) ≠ 834 by decide, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 834 by decide),
    stripOf_subst _ _ 834 (Or.inr (Or.inl (by decide))), rawCanonWorm_subst _ _ 834 (Or.inl (by decide)),
    wormLtLex_subst _ _ 834 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 834 by decide, show (4 : Nat) ≠ 834 by decide,
    term_subst_of_not_free p 834 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 834 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free W 834 _ (termBelow_not_mem hW (by omega))]
  refine exI_below 835 M _ (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)
    (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_eq _ _ _ _))))) hM ?_
  simp only [Form.subst, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 835 by decide),
    stripOf_subst _ _ 835 (Or.inr (Or.inl (by decide))), rawCanonWorm_subst _ _ 835 (Or.inl (by decide)),
    wormLtLex_subst _ _ 835 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 835 by decide, show (4 : Nat) ≠ 835 by decide,
    term_subst_of_not_free p 835 _ (termBelow_not_mem hp (by omega)), term_subst_of_not_free a 835 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free W 835 _ (termBelow_not_mem hW (by omega)), term_subst_of_not_free Y 835 _ (termBelow_not_mem hY (by omega))]
  exact andI hB (andI hS (andI hR hLe))

theorem ordLtAt_not_D {Γ : List Form} {a : Term} (ha : TermBelow 800 a)
    (hWB : Prov Γ WB) (hOrd : Prov Γ (OrdLtAt (.var 5) a)) : Prov Γ .bot := by
  have hCl : Prov [] (.all 700 (.imp WB (.imp (OrdLtAt (.var 5) (.var 700)) .bot))) := by
    refine allI 700 (freshInCtx_nil _) (impI (impI ?_))
    let Δ0 := [OrdLtAt (.var 5) (.var 700), WB]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ (833 ≤ z ∧ z ≤ 835) ∨ z = 864 → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
        (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, z ∉ Form.bot.freeVars := fun _ hm => by simp [Form.bot, Form.freeVars, Term.vars] at hm
    refine exE3_as 833 834 835 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))))
      ⟨by omega, by omega, by omega⟩
      ⟨hFr0 833 (Or.inr (Or.inl (by omega))), hFr0 834 (Or.inr (Or.inl (by omega))), hFr0 835 (Or.inr (Or.inl (by omega)))⟩
      ⟨hGNF 833, hGNF 834, hGNF 835⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega))⟩
      ⟨hGNF 10, hGNF 11, hGNF 12⟩
      ⟨not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))⟩ ?_
    have hSubO : (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 5) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 700) (.var 835)) (WormLtLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) =
        .and (betaAt 860 (.var 3) (.var 4) (.var 5) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 700) (.var 12)) (WormLtLex (.var 12) (.var 11)))) := by
      simp only [Form.and, Form.subst, betaAt_subst (show (860 : Nat) ≠ 833 by decide), betaAt_subst (show (860 : Nat) ≠ 834 by decide),
        betaAt_subst (show (860 : Nat) ≠ 835 by decide), stripOf_subst _ _ 833 (Or.inr (Or.inl (by decide))),
        stripOf_subst _ _ 834 (Or.inr (Or.inl (by decide))), stripOf_subst _ _ 835 (Or.inr (Or.inl (by decide))),
        rawCanonWorm_subst _ _ 833 (Or.inl (by decide)), rawCanonWorm_subst _ _ 834 (Or.inl (by decide)), rawCanonWorm_subst _ _ 835 (Or.inl (by decide)),
        wormLtLex_subst _ _ 833 (Or.inl (by decide)), wormLtLex_subst _ _ 834 (Or.inl (by decide)), wormLtLex_subst _ _ 835 (Or.inl (by decide)),
        Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 833 by decide, show (3 : Nat) ≠ 834 by decide, show (3 : Nat) ≠ 835 by decide,
        show (4 : Nat) ≠ 833 by decide, show (4 : Nat) ≠ 834 by decide, show (4 : Nat) ≠ 835 by decide,
        show (5 : Nat) ≠ 833 by decide, show (5 : Nat) ≠ 834 by decide, show (5 : Nat) ≠ 835 by decide,
        show (700 : Nat) ≠ 833 by decide, show (700 : Nat) ≠ 834 by decide, show (700 : Nat) ≠ 835 by decide,
        show (10 : Nat) ≠ 834 by decide, show (10 : Nat) ≠ 835 by decide, show (11 : Nat) ≠ 835 by decide,
        show (834 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 834 by decide]
    haveP hO : Form.and (betaAt 860 (.var 3) (.var 4) (.var 5) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 700) (.var 12)) (WormLtLex (.var 12) (.var 11)))) := by
      rw [← hSubO]; exact assumeHead
    let Δ1 := (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 5) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 700) (.var 835)) (WormLtLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) :: Δ0
    have hFr1 : ∀ z, z = 13 ∨ z = 864 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubO]
        exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (hFr0 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr rfl)))
    refine exE_as 864 13 (andER (andER (weakHead (weakHead assumeHead))))
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allZero_boundIn _)) (by decide)
      (hFr1 864 (Or.inr rfl)) (hGNF 864) (hFr1 13 (Or.inl rfl)) (hGNF 13)
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (allZero_not_free (by simp [Term.vars]))) ?_
    haveP hZ : Form.and (betaAt 860 (.var 3) (.var 4) (.var 5) (.var 13)) (AllZero (.var 13)) := by
      simpa only [Form.and, Form.subst, betaAt_subst (show (860 : Nat) ≠ 864 by decide), allZero_subst _ 864 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 864 by decide, show (4 : Nat) ≠ 864 by decide, show (5 : Nat) ≠ 864 by decide] using assumeHead
    haveP hEqW := beta_unique 860 860 (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (andEL (weakHead hO)) (andEL hZ)
    haveP hAZ10 := allZero_congr (to900v 13) (to900v 10) (eqSymm hEqW) (andER hZ)
    haveP hY11Zero := stripOf_unique (tbv 10) (tbv 11) tb0 (andEL (andER (weakHead hO))) (stripOf_allZero hAZ10)
    exact negE (wormLtLex_not_nil_right (tbv 12)) (wormLtLex_congr (to900v 12) (to900v 11) (to900v 12) (to900 tb0) (eqRefl _) hY11Zero (andER (andER (andER (weakHead hO)))))
  have hI := inst_hi1 (Γ := Γ) (fun a' => .imp WB (.imp (OrdLtAt (.var 5) a') .bot))
    (fun _ => allBoundIn_imp wb_boundIn (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (ordLtAt_boundIn _ _)) (allBoundIn_neg (allBoundIn_eq _ _ _ _))))
    (fun _ v hv _ => by simp only [Form.bot, Form.subst, wb_subst hv, ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, Term.subst, show (5 : Nat) ≠ v by omega, ↓reduceIte])
    ha hCl
  exact impE (impE hI hWB) hOrd

theorem ordLtAt_lt_D {Γ : List Form} {p a : Term} (hp : TermBelow 800 p) (ha : TermBelow 800 a)
    (hWB : Prov Γ WB) (hLe : Prov Γ (.le p (.var 5))) (hOrd : Prov Γ (OrdLtAt p a)) : Prov Γ (.lt p (.var 5)) :=
  triCases p (.var 5) assumeHead
    (botE (ordLtAt_not_D ha (weakHead hWB) (ordLtAt_congr hp ha (tbv 5) ha assumeHead (eqRefl _) (weakHead hOrd))))
    (botE (negE (ltIrrefl (.var 5)) (ltLeTransCtx assumeHead (weakHead hLe))))

theorem ordLtAt_of_ltO_ordLeAt {Γ : List Form} {p a1 a2 : Term}
    (hp : TermBelow 800 p) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (hC1 : Prov Γ (IsCNF a1)) (hC2 : Prov Γ (IsCNF a2)) (hLt : Prov Γ (LtO a1 a2)) (hLe : Prov Γ (OrdLeAt p a2)) :
    Prov Γ (OrdLtAt p a1) := by
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.imp (IsCNF (.var 701)) (.imp (IsCNF (.var 702)) (.imp (LtO (.var 701) (.var 702))
      (.imp (OrdLeAt (.var 700) (.var 702)) (OrdLtAt (.var 700) (.var 701))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))
    let Δ0 := [OrdLeAt (.var 700) (.var 702), LtO (.var 701) (.var 702), IsCNF (.var 702), IsCNF (.var 701)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (ordLeAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
      (freshInCtx_cons (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 13) ∨ 800 ≤ z → z ∉ (OrdLtAt (.var 700) (.var 701)).freeVars := fun z hz =>
      ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega)
    refine exE3_as 833 834 835 10 11 12 assumeHead ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (allBoundIn_or (wormLtLex_boundIn _ _) (allBoundIn_eq _ _ _ _)))))
      ⟨by omega, by omega, by omega⟩
      ⟨hFr0 833 (Or.inr (by omega)), hFr0 834 (Or.inr (by omega)), hFr0 835 (Or.inr (by omega))⟩
      ⟨hGNF 833 (Or.inr (by omega)), hGNF 834 (Or.inr (by omega)), hGNF 835 (Or.inr (by omega))⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])))))⟩ ?_
    have hSubO : (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 702) (.var 835)) (WormLeLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) =
        .and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 702) (.var 12)) (WormLeLex (.var 12) (.var 11)))) := by
      simp only [WormLeLex, Form.and, Form.or, Form.subst, betaAt_subst (show (860 : Nat) ≠ 833 by decide), betaAt_subst (show (860 : Nat) ≠ 834 by decide),
        betaAt_subst (show (860 : Nat) ≠ 835 by decide), stripOf_subst _ _ 833 (Or.inr (Or.inl (by decide))),
        stripOf_subst _ _ 834 (Or.inr (Or.inl (by decide))), stripOf_subst _ _ 835 (Or.inr (Or.inl (by decide))),
        rawCanonWorm_subst _ _ 833 (Or.inl (by decide)), rawCanonWorm_subst _ _ 834 (Or.inl (by decide)), rawCanonWorm_subst _ _ 835 (Or.inl (by decide)),
        wormLtLex_subst _ _ 833 (Or.inl (by decide)), wormLtLex_subst _ _ 834 (Or.inl (by decide)), wormLtLex_subst _ _ 835 (Or.inl (by decide)),
        Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 833 by decide, show (3 : Nat) ≠ 834 by decide, show (3 : Nat) ≠ 835 by decide,
        show (4 : Nat) ≠ 833 by decide, show (4 : Nat) ≠ 834 by decide, show (4 : Nat) ≠ 835 by decide,
        show (700 : Nat) ≠ 833 by decide, show (700 : Nat) ≠ 834 by decide, show (700 : Nat) ≠ 835 by decide,
        show (702 : Nat) ≠ 833 by decide, show (702 : Nat) ≠ 834 by decide, show (702 : Nat) ≠ 835 by decide,
        show (10 : Nat) ≠ 834 by decide, show (10 : Nat) ≠ 835 by decide, show (11 : Nat) ≠ 835 by decide,
        show (834 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 834 by decide]
    haveP hO : Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 702) (.var 12)) (WormLeLex (.var 12) (.var 11)))) := by
      rw [← hSubO]; exact assumeHead
    let Δ1 := (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 702) (.var 835)) (WormLeLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) :: Δ0
    have hFr1 : ∀ z, z = 13 ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubO]
        exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (not_mem_freeVars_or (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
        (hFr0 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
    refine exE_as 820 13 (rawCanonWorm_total (tbv 701) (isCNF_to_raw (tbv 701) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (rawCanonWorm_boundIn _ _) (by decide) (hFr1 820 (Or.inr rfl)) (hGNF 820 (Or.inr (by omega))) (hFr1 13 (Or.inl rfl)) (hGNF 13 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hR13 : RawCanonWorm (.var 701) (.var 13) := by
      simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (701 : Nat) ≠ 820 by decide] using assumeHead
    haveP hLtW := rawCanonWorm_mono (tbv 701) (tbv 702) (tbv 13) (tbv 12)
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead (weakHead assumeHead))) hR13 (andEL (andER (andER (weakHead hO))))
    haveP hLtY := wormLtLe_trans (tbv 13) (tbv 12) (tbv 11)
      (rawCanonWorm_isWord (tbv 701) (tbv 13) (isCNF_to_raw (tbv 701) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hR13)
      (rawCanonWorm_isWord (tbv 702) (tbv 12) (isCNF_to_raw (tbv 702) (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (andER (andER (weakHead hO)))))
      (stripOf_isWord (tbv 11) (andEL (andER (weakHead hO))))
      hLtW (andER (andER (andER (weakHead hO))))
    exact ordLtAt_intro (tbv 700) (tbv 701) (tbv 10) (tbv 11) (tbv 13) (andEL (weakHead hO)) (andEL (andER (weakHead hO))) hR13 hLtY
  have hI := inst_hi3 (Γ := Γ) (fun p' a1' a2' => .imp (IsCNF a1') (.imp (IsCNF a2') (.imp (LtO a1' a2') (.imp (OrdLeAt p' a2') (OrdLtAt p' a1')))))
    (fun _ _ _ => allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (ordLeAt_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (ordLtAt_boundIn _ _))))))
    (fun _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [Form.subst, isCNF_subst (x := v) hv9, ltO_subst hv9,
        ordLeAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩])
    hp ha1 ha2 hCl
  exact impE (impE (impE (impE hI hC1) hC2) hLt) hLe

/-- One greedy battle advance step: consumes `OrdLtAt p a` and `CreditAt p sz` (when `N_0(a) ≤ sz`)
    to produce `succ p ≤ D`, `OrdLeAt (succ p) a`, and `CreditAt (succ p) (succ sz)`. -/
theorem ordLtAt_step {Γ : List Form} {p a M nM sz : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hM : TermBelow 800 M) (hnM : TermBelow 800 nM) (hsz : TermBelow 800 sz)
    (hWB : Prov Γ WB) (hLeD : Prov Γ (.le p (.var 5))) (hCa : Prov Γ (IsCNF a)) (hLim : Prov Γ (IsLimitO a))
    (hOrd : Prov Γ (OrdLtAt p a)) (hRM : Prov Γ (RawCanonWorm a M)) (hSM : Prov Γ (SumSizeJ M .zero nM))
    (hCred : Prov Γ (CreditAt p sz)) (hNorm : Prov Γ (.le nM sz)) :
    Prov Γ (.and (.le (.succ p) (.var 5)) (.and (OrdLeAt (.succ p) a) (CreditAt (.succ p) (.succ sz)))) := by
  let inner (p' a' M' nM' sz' : Term) : Form :=
    .imp WB (.imp (.le p' (.var 5)) (.imp (IsCNF a') (.imp (IsLimitO a') (.imp (OrdLtAt p' a')
    (.imp (RawCanonWorm a' M') (.imp (SumSizeJ M' .zero nM') (.imp (CreditAt p' sz') (.imp (.le nM' sz')
      (.and (.le (.succ p') (.var 5)) (.and (OrdLeAt (.succ p') a') (CreditAt (.succ p') (.succ sz'))))))))))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _)
      (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))
    let Δ0 := [Form.le (.var 703) (.var 704), CreditAt (.var 700) (.var 704), SumSizeJ (.var 702) .zero (.var 703),
      RawCanonWorm (.var 701) (.var 702), OrdLtAt (.var 700) (.var 701), IsLimitO (.var 701), IsCNF (.var 701), .le (.var 700) (.var 5), WB]
    let Q := Form.and (.le (.succ (.var 700)) (.var 5)) (.and (OrdLeAt (.succ (.var 700)) (.var 701)) (CreditAt (.succ (.var 700)) (.succ (.var 704))))
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
      (freshInCtx_cons (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (freshInCtx_cons (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
      (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (by intro hm; simp [Form.freeVars] at hm; exact hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega) hm))
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _)))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → z ∉ Q.freeVars := fun z hz =>
      not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (ordLeAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega)))
    haveP hLtD := ordLtAt_lt_D (tbv 700) (tbv 701)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    -- Unpack OrdLtAt -> 10 (Wp), 11 (Yp), 12 (M')
    refine exE3_as 833 834 835 10 11 12 (weakHead (weakHead (weakHead (weakHead assumeHead)))) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (stripOf_boundIn _ _) (allBoundIn_and (rawCanonWorm_boundIn _ _) (wormLtLex_boundIn _ _))))
      ⟨by omega, by omega, by omega⟩
      ⟨hFr0 833 (Or.inr (by omega)), hFr0 834 (Or.inr (by omega)), hFr0 835 (Or.inr (by omega))⟩
      ⟨hGNF 833 (Or.inr (by omega)), hGNF 834 (Or.inr (by omega)), hGNF 835 (Or.inr (by omega))⟩
      ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega))⟩
      ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
      ⟨not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars])))),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (wormLtLex_not_free (by simp [Term.vars]) (by simp [Term.vars]))))⟩ ?_
    have hSubO : (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 701) (.var 835)) (WormLtLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) =
        .and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 701) (.var 12)) (WormLtLex (.var 12) (.var 11)))) := by
      simp only [Form.and, Form.subst, betaAt_subst (show (860 : Nat) ≠ 833 by decide), betaAt_subst (show (860 : Nat) ≠ 834 by decide),
        betaAt_subst (show (860 : Nat) ≠ 835 by decide), stripOf_subst _ _ 833 (Or.inr (Or.inl (by decide))),
        stripOf_subst _ _ 834 (Or.inr (Or.inl (by decide))), stripOf_subst _ _ 835 (Or.inr (Or.inl (by decide))),
        rawCanonWorm_subst _ _ 833 (Or.inl (by decide)), rawCanonWorm_subst _ _ 834 (Or.inl (by decide)), rawCanonWorm_subst _ _ 835 (Or.inl (by decide)),
        wormLtLex_subst _ _ 833 (Or.inl (by decide)), wormLtLex_subst _ _ 834 (Or.inl (by decide)), wormLtLex_subst _ _ 835 (Or.inl (by decide)),
        Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 833 by decide, show (3 : Nat) ≠ 834 by decide, show (3 : Nat) ≠ 835 by decide,
        show (4 : Nat) ≠ 833 by decide, show (4 : Nat) ≠ 834 by decide, show (4 : Nat) ≠ 835 by decide,
        show (700 : Nat) ≠ 833 by decide, show (700 : Nat) ≠ 834 by decide, show (700 : Nat) ≠ 835 by decide,
        show (701 : Nat) ≠ 833 by decide, show (701 : Nat) ≠ 834 by decide, show (701 : Nat) ≠ 835 by decide,
        show (10 : Nat) ≠ 834 by decide, show (10 : Nat) ≠ 835 by decide, show (11 : Nat) ≠ 835 by decide,
        show (834 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 833 by decide, show (835 : Nat) ≠ 834 by decide]
    haveP hO : Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 10)) (.and (StripOf (.var 10) (.var 11)) (.and (RawCanonWorm (.var 701) (.var 12)) (WormLtLex (.var 12) (.var 11)))) := by
      rw [← hSubO]; exact assumeHead
    let Δ1 := (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 833)) (.and (StripOf (.var 833) (.var 834))
        (.and (RawCanonWorm (.var 701) (.var 835)) (WormLtLex (.var 835) (.var 834))))).subst 833 (.var 10)).subst 834 (.var 11)).subst 835 (.var 12) :: Δ0
    have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubO]
        exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (wormLtLex_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack CreditAt -> 13 (Wp2), 14 (sp), 15 (szp)
    refine exE3_as 836 837 838 13 14 15 (weakHead (weakHead assumeHead)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (allBoundIn_and (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _) (allBoundIn_and (sumSize_boundIn _ _ _) (allBoundIn_le _ _ _ _)))
      ⟨by omega, by omega, by omega⟩
      ⟨hFr1 836 (Or.inr (by omega)), hFr1 837 (Or.inr (by omega)), hFr1 838 (Or.inr (by omega))⟩
      ⟨hGNF 836 (Or.inr (by omega)), hGNF 837 (Or.inr (by omega)), hGNF 838 (Or.inr (by omega))⟩
      ⟨hFr1 13 (Or.inl (by omega)), hFr1 14 (Or.inl (by omega)), hFr1 15 (Or.inl (by omega))⟩
      ⟨hGNF 13 (Or.inl (by omega)), hGNF 14 (Or.inl (by omega)), hGNF 15 (Or.inl (by omega))⟩
      ⟨not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)),
       not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm))⟩ ?_
    have hSubC : (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 836)) (.and (SumSize (.var 836) (.var 837) (.var 838))
        (.le (.var 704) (.var 838)))).subst 836 (.var 13)).subst 837 (.var 14)).subst 838 (.var 15) =
        .and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 13)) (.and (SumSize (.var 13) (.var 14) (.var 15)) (.le (.var 704) (.var 15))) := by
      simp only [Form.and, Form.le, Form.subst, betaAt_subst (show (860 : Nat) ≠ 836 by decide), betaAt_subst (show (860 : Nat) ≠ 837 by decide),
        betaAt_subst (show (860 : Nat) ≠ 838 by decide), sumSize_subst _ _ _ 836 (Or.inl (by decide)), sumSize_subst _ _ _ 837 (Or.inl (by decide)),
        sumSize_subst _ _ _ 838 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (3 : Nat) ≠ 836 by decide, show (3 : Nat) ≠ 837 by decide, show (3 : Nat) ≠ 838 by decide,
        show (4 : Nat) ≠ 836 by decide, show (4 : Nat) ≠ 837 by decide, show (4 : Nat) ≠ 838 by decide,
        show (700 : Nat) ≠ 836 by decide, show (700 : Nat) ≠ 837 by decide, show (700 : Nat) ≠ 838 by decide,
        show (704 : Nat) ≠ 836 by decide, show (704 : Nat) ≠ 837 by decide, show (704 : Nat) ≠ 838 by decide,
        show (13 : Nat) ≠ 837 by decide, show (13 : Nat) ≠ 838 by decide, show (14 : Nat) ≠ 838 by decide,
        show (837 : Nat) ≠ 836 by decide, show (838 : Nat) ≠ 836 by decide, show (838 : Nat) ≠ 837 by decide]
    haveP hC : Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 13)) (.and (SumSize (.var 13) (.var 14) (.var 15)) (.le (.var 704) (.var 15))) := by
      rw [← hSubC]; exact assumeHead
    let Δ2 := (((Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 836)) (.and (SumSize (.var 836) (.var 837) (.var 838))
        (.le (.var 704) (.var 838)))).subst 836 (.var 13)).subst 837 (.var 14)).subst 838 (.var 15) :: Δ1
    have hFr2 : ∀ z, (16 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by
        rw [hSubC]
        exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Unpack wb_step -> 16 (Wp3), 17 (WNext) via two exE_as_934 calls!
    haveP hStepEx := wb_step (tbv 700)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      (weakHead (weakHead hLtD))
    refine exE_as_934 862 16 hStepEx
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)) (candStepWorm_boundIn _ _))))
      (by decide) (hFr2 862 (Or.inr (by omega))) (hGNF 862 (Or.inr (by omega))) (hFr2 16 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))))) ?_
    have hSub16 : (Form.ex 863 (.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 862))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 862) (.var 863))))).subst 862 (.var 16) =
        .ex 863 (.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 16) (.var 863)))) := by
      simp only [Form.ex, Form.and, Form.subst, show (863 : Nat) ≠ 862 by decide, ↓reduceIte, betaAt_subst (show (860 : Nat) ≠ 862 by decide),
        candStepWorm_subst _ _ 862 (Or.inl (by decide)), Term.subst, show (3 : Nat) ≠ 862 by decide, show (4 : Nat) ≠ 862 by decide, show (700 : Nat) ≠ 862 by decide]
    haveP hEx17 : Form.ex 863 (.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 16) (.var 863)))) := by
      rw [← hSub16]; exact assumeHead
    let Δ3 := (Form.ex 863 (.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 862))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 862) (.var 863))))).subst 862 (.var 16) :: Δ2
    have hFr3 : ∀ z, (17 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (by
        rw [hSub16]
        by_cases h8 : z = 863; exact not_mem_freeVars_ex (Or.inl h8)
        exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as_934 863 17 hEx17
      (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (betaAt_boundIn 860 (by omega) (by omega) _ _ _ _)) (candStepWorm_boundIn _ _)))
      (by decide) (hFr3 863 (Or.inr (by omega))) (hGNF 863 (Or.inr (by omega))) (hFr3 17 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (candStepWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])))) ?_
    have hSub17 : (Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 16) (.var 863)))).subst 863 (.var 17) =
        .and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16)) (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 17)) (CandStepWorm (.var 16) (.var 17))) := by
      simp only [Form.and, Form.subst, betaAt_subst (show (860 : Nat) ≠ 863 by decide), candStepWorm_subst _ _ 863 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (3 : Nat) ≠ 863 by decide, show (4 : Nat) ≠ 863 by decide, show (700 : Nat) ≠ 863 by decide, show (16 : Nat) ≠ 863 by decide]
    haveP hSt : Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16)) (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 17)) (CandStepWorm (.var 16) (.var 17))) := by
      rw [← hSub17]; exact assumeHead
    let Δ4 := (Form.and (betaAt 860 (.var 3) (.var 4) (.var 700) (.var 16))
        (.and (betaAt 860 (.var 3) (.var 4) (.succ (.var 700)) (.var 863)) (CandStepWorm (.var 16) (.var 863)))).subst 863 (.var 17) :: Δ3
    have hFr4 : ∀ z, (18 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (by
        rw [hSub17]
        exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- Materialize YNext (18), sM/szM (19, 20), sWN/szWN (21, 22) directly using caller-chosen vars!
    haveP hW17 := andER (candStepWorm_isWord (tbv 16) (tbv 17) (andER (andER hSt)))
    haveP hWM := rawCanonWorm_isWord (tbv 701) (tbv 702)
      (isCNF_to_raw (tbv 701) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    refine exE 18 (hFr4 18 (Or.inl (by omega))) (hGNF 18 (Or.inl (by omega)))
      (stripOf_total 18 (by decide) (tbv 17) (by simp [Term.vars]) hW17) ?_
    let Δ5 := StripOf (.var 17) (.var 18) :: Δ4
    have hFr5 : ∀ z, (19 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
      freshInCtx_cons (stripOf_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE2 19 20 (hFr5 19 (Or.inl (by omega))) (hFr5 20 (Or.inl (by omega))) (hGNF 19 (Or.inl (by omega))) (hGNF 20 (Or.inl (by omega)))
      (sumSize_total 19 20 (by decide) (by decide) (by decide) (tbv 702) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead hWM)) ?_
    let Δ6 := SumSize (.var 702) (.var 19) (.var 20) :: Δ5
    have hFr6 : ∀ z, (21 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
      freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE2 21 22 (hFr6 21 (Or.inl (by omega))) (hFr6 22 (Or.inl (by omega))) (hGNF 21 (Or.inl (by omega))) (hGNF 22 (Or.inl (by omega)))
      (sumSize_total 21 22 (by decide) (by decide) (by decide) (tbv 17) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead hW17))) ?_
    -- Now assemble everything cleanly in Δcur!
    let Δcur := SumSize (.var 17) (.var 21) (.var 22) :: Δ6
    let hL4 : ∀ {f : Form}, Prov Δ4 f → Prov Δcur f := fun p => weakHead (weakHead (weakHead p))
    let hL0 : ∀ {f : Form}, Prov Δ0 f → Prov Δcur f := fun p => hL4 (weakHead (weakHead (weakHead (weakHead p))))
    haveP hO' := hL4 (weakHead (weakHead (weakHead hO)))
    haveP hC' := hL4 (weakHead (weakHead hC))
    haveP hSt' := hL4 hSt
    haveP hWM' := hL4 hWM
    haveP hStrip18 : StripOf (.var 17) (.var 18) := weakHead (weakHead assumeHead)
    haveP hSSM : SumSize (.var 702) (.var 19) (.var 20) := weakHead assumeHead
    haveP hSSWN : SumSize (.var 17) (.var 21) (.var 22) := assumeHead
    haveP hCa' : IsCNF (.var 701) := hL0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    haveP hLim' : IsLimitO (.var 701) := hL0 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    haveP hRM' : RawCanonWorm (.var 701) (.var 702) := hL0 (weakHead (weakHead (weakHead assumeHead)))
    haveP hSJM' : SumSizeJ (.var 702) .zero (.var 703) := hL0 (weakHead (weakHead assumeHead))
    haveP hNorm' : Form.le (.var 703) (.var 704) := hL0 assumeHead
    haveP hLtD' := hL0 hLtD
    -- Equate Wp = 10 = 13 = 16, M = 702 = 12, szM = 20 = 703!
    haveP h13Eq10 := beta_unique 860 860 (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (andEL hC') (andEL hO')
    haveP h16Eq10 := beta_unique 860 860 (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (andEL hSt') (andEL hO')
    haveP h12Eq702 := rawCanonWorm_unique (tbv 701) (tbv 12) (tbv 702) (isCNF_to_raw (tbv 701) hCa') (andEL (andER (andER hO'))) hRM'
    haveP hStep10 := candStepWorm_congr (tbv 16) (tbv 17) (tbv 10) (tbv 17) h16Eq10 (eqRefl _) (andER (andER hSt'))
    haveP hSS10 := sumSize_congr (to900v 13) (to900v 14) (to900v 15) (to900v 10) (to900v 14) (to900v 15) h13Eq10 (eqRefl _) (eqRefl _) (andEL (andER hC'))
    haveP hLt11 := wormLtLex_congr (to900v 12) (to900v 11) (to900v 702) (to900v 11) h12Eq702 (eqRefl _) (andER (andER (andER hO')))
    haveP h20Eq703 := sumSizeJ_unique (tbv 702) tb0 (tbv 20) (tbv 703) hWM' (sumSize_to_sumSizeJ0 (tbv 702) (tbv 19) (tbv 20) hWM' hSSM) hSJM'
    haveP h20Le15 : Form.le (.var 20) (.var 15) := leRwL (.var 15) (eqSymm h20Eq703) (leTransCtx hNorm' (andER (andER hC')))
    -- Apply cand_lex_greedy_step AND candStepWorm_size_inc!
    haveP hGreedy := cand_lex_greedy_step (tbv 701) (tbv 702) (tbv 10) (tbv 17) (tbv 11) (tbv 18) (tbv 19) (tbv 20) (tbv 14) (tbv 15)
      hCa' hLim' hRM' hStep10 (andEL (andER hO')) hLt11 hSSM hSS10 h20Le15 hStrip18
    haveP hSzInc := candStepWorm_size_inc (tbv 10) (tbv 17) (tbv 14) (tbv 15) (tbv 21) (tbv 22) hStep10 hSS10 hSSWN
    exact andI (succLeOfLt hLtD')
      (andI (ordLeAt_intro (termBelow_succ (tbv 700)) (tbv 701) (tbv 17) (tbv 18) (tbv 702) (andEL (andER hSt')) hStrip18 hRM' (andER hGreedy))
        (creditAt_intro (termBelow_succ (tbv 700)) (termBelow_succ (tbv 704)) (tbv 17) (tbv 21) (tbv 22) (andEL (andER hSt')) hSSWN
          (leTransCtx (succLeSucc (andER (andER hC'))) (succLeOfLt hSzInc))))
  have hI := inst_hi5 (Γ := Γ) inner
    (fun _ _ _ _ _ => allBoundIn_imp wb_boundIn (allBoundIn_imp (allBoundIn_le _ _ _ _)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_neg (isSuccO_boundIn _))))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (ordLtAt_boundIn _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rawCanonWorm_boundIn _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (sumSizeJ_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _))
      (allBoundIn_imp (allBoundIn_le _ _ _ _)
        (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (ordLeAt_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _)))))))))))))
    (fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, IsLimitO, Form.and, Form.le, Form.subst, wb_subst hv, isCNF_subst (x := v) hv9, isSuccO_subst (x := v) hv9,
        ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, ordLeAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩,
        rawCanonWorm_subst _ _ v hv9, sumSizeJ_subst _ _ _ v hv9, creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩,
        Term.subst, show (5 : Nat) ≠ v by omega, ↓reduceIte])
    hp ha hM hnM hsz hCl
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE hI hWB) hLeD) hCa) hLim) hOrd) hRM) hSM) hCred) hNorm

/-! ## 4. Battle Row and Battle Grid (`battle_row`, `battle_grid`) -/

/-- Shared 0-norm existential wrapper `Norm0 a na` (binder `828`). -/
def Norm0 (a na : Term) : Form := .ex 828 (.and (RawCanonWorm a (.var 828)) (SumSizeJ (.var 828) .zero na))

theorem norm0_boundIn (a na : Term) : AllBoundIn 800 906 (Norm0 a na) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _))

theorem norm0_freeVars (a na : Term) (z : Nat) (h : z ∈ (Norm0 a na).freeVars) : z ∈ a.vars ∨ z ∈ na.vars := by
  simp only [Norm0, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h.1 with h1 | h2
  · rcases rawCanonWorm_freeVars _ _ z h1 with h1' | h1'; exact Or.inl h1'; simp [Term.vars] at h1'; exact absurd h1' h.2
  · rcases sumSizeJ_freeVars _ _ _ z h2 with h2' | h2' | h2'; simp [Term.vars] at h2'; exact absurd h2' h.2; simp [Term.vars] at h2'; exact Or.inr h2'

theorem norm0_not_free {a na : Term} {z : Nat} (ha : z ∉ a.vars) (hna : z ∉ na.vars) : z ∉ (Norm0 a na).freeVars :=
  fun hm => (norm0_freeVars a na z hm).elim ha hna

theorem norm0_subst (a na : Term) (v : Nat) (hv : (v < 900 ∨ 906 ≤ v) ∧ v ≠ 828) (s : Term) :
    (Norm0 a na).subst v s = Norm0 (a.subst v s) (na.subst v s) := by
  have hne : (828 : Nat) ≠ v := by omega
  simp only [Norm0, Form.ex, Form.and, Form.subst, hne, ↓reduceIte, rawCanonWorm_subst _ _ v hv.1, sumSizeJ_subst _ _ _ v hv.1, Term.subst]

theorem norm0_intro {Γ : List Form} {a wa na : Term}
    (ha : TermBelow 800 a) (hwa : TermBelow 800 wa) (hna : TermBelow 800 na)
    (hW : Prov Γ (RawCanonWorm a wa)) (hS : Prov Γ (SumSizeJ wa .zero na)) : Prov Γ (Norm0 a na) := by
  refine exI_below 828 wa _ (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) hwa ?_
  simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)),
    Term.subst, ↓reduceIte, term_subst_of_not_free a 828 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free na 828 _ (termBelow_not_mem hna (by omega))]
  exact andI hW hS

/-- Grid norm bound: `na ≤ L → r ≤ 32 * L → t ≤ 32 * L → 25 * na + 15 * r + 3 * t ≤ 640 * L`. -/
theorem norm_grid_le {Γ : List Form} {na r t L : Term}
    (h1 : Prov Γ (.le na L)) (h2 : Prov Γ (.le r (.mul (.num 32) L))) (h3 : Prov Γ (.le t (.mul (.num 32) L))) :
    Prov Γ (.le (.add (.add (.mul (.num 25) na) (.mul (.num 15) r)) (.mul (.num 3) t)) (.mul (.num 640) L)) := by
  have hA : Prov Γ (.le (.mul (.num 25) na) (.mul (.num 25) L)) := mulLeMulL (.num 25) h1
  have hB : Prov Γ (.le (.mul (.num 15) r) (.mul (.num 480) L)) :=
    leRwR _ (eqTrans (eqSymm (mulAssoc (.num 15) (.num 32) L)) (congrMulL L (numMulEq 15 32))) (mulLeMulL (.num 15) h2)
  have hC : Prov Γ (.le (.mul (.num 3) t) (.mul (.num 96) L)) :=
    leRwR _ (eqTrans (eqSymm (mulAssoc (.num 3) (.num 32) L)) (congrMulL L (numMulEq 3 32))) (mulLeMulL (.num 3) h3)
  have hSum := WormMarkerPA.addLeAdd (WormMarkerPA.addLeAdd hA hB) hC
  have hRhs : Prov Γ (.eq (.add (.add (.mul (.num 25) L) (.mul (.num 480) L)) (.mul (.num 96) L)) (.mul (.num 601) L)) :=
    eqTrans (congrAddL _ (eqTrans (eqSymm (mulAddR (.num 25) (.num 480) L)) (congrMulL L (numAddEq 25 480))))
      (eqTrans (eqSymm (mulAddR (.num 505) (.num 96) L)) (congrMulL L (numAddEq 505 96)))
  exact leTransCtx (leRwR _ hRhs hSum) (mulLeMulR L (numLeOfLe (by decide : 601 ≤ 640)))

/-- Single battle step at a marker `m` (`MarkerO a r t m`), consuming `OrdLtAt p m` and `CreditAt p sz`. -/
theorem marker_battle_step {Γ : List Form} {a na r t p sz m : Term}
    (ha : TermBelow 800 a) (hna : TermBelow 800 na) (hr : TermBelow 800 r) (ht : TermBelow 800 t)
    (hp : TermBelow 800 p) (hsz : TermBelow 800 sz) (hm : TermBelow 800 m)
    (hWB : Prov Γ WB) (hCa : Prov Γ (IsCNF a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hN0 : Prov Γ (Norm0 a na))
    (hLeD : Prov Γ (.le p (.var 5))) (hM : Prov Γ (MarkerO a r t m)) (hOrd : Prov Γ (OrdLtAt p m)) (hCred : Prov Γ (CreditAt p sz))
    (hBnd : Prov Γ (.le (.add (.add (.mul (.num 25) na) (.mul (.num 15) r)) (.mul (.num 3) t)) sz)) :
    Prov Γ (.and (.le (.succ p) (.var 5)) (.and (OrdLeAt (.succ p) m) (CreditAt (.succ p) (.succ sz)))) := by
  let inner (a' na' r' t' p' sz' m' : Term) : Form :=
    .imp WB (.imp (IsCNF a') (.imp (.neg (.eq a' zeroO)) (.imp (Norm0 a' na')
    (.imp (.le p' (.var 5)) (.imp (MarkerO a' r' t' m') (.imp (OrdLtAt p' m') (.imp (CreditAt p' sz')
    (.imp (.le (.add (.add (.mul (.num 25) na') (.mul (.num 15) r')) (.mul (.num 3) t')) sz')
      (.and (.le (.succ p') (.var 5)) (.and (OrdLeAt (.succ p') m') (CreditAt (.succ p') (.succ sz'))))))))))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _)
        (impI (impI (impI (impI (impI (impI (impI (impI (impI ?_)))))))))))))))
    let Δ0 := [Form.le (.add (.add (.mul (.num 25) (.var 701)) (.mul (.num 15) (.var 702))) (.mul (.num 3) (.var 703))) (.var 705),
      CreditAt (.var 704) (.var 705), OrdLtAt (.var 704) (.var 706), MarkerO (.var 700) (.var 702) (.var 703) (.var 706),
      .le (.var 704) (.var 5), Norm0 (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsCNF (.var 700), WB]
    let Q := Form.and (.le (.succ (.var 704)) (.var 5)) (.and (OrdLeAt (.succ (.var 704)) (.var 706)) (CreditAt (.succ (.var 704)) (.succ (.var 705))))
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
      (freshInCtx_cons (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
      (freshInCtx_cons (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
      (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (norm0_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
      (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
      (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _)))))))))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → z ∉ Q.freeVars := fun z hz =>
      not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (ordLeAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega)))
    -- Unpack Norm0 a na (var 10), materialize RawCanonWorm m (var 11) and SumSizeJ (var 12)!
    refine exE_as 828 10 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
      (hFr0 828 (Or.inr (by omega))) (hGNF 828 (Or.inr (by omega))) (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
      (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    have hS10 : (Form.and (RawCanonWorm (.var 700) (.var 828)) (SumSizeJ (.var 828) .zero (.var 701))).subst 828 (.var 10) =
        .and (RawCanonWorm (.var 700) (.var 10)) (SumSizeJ (.var 10) .zero (.var 701)) := by
      simp only [Form.and, Form.subst, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ 828 by decide, show (701 : Nat) ≠ 828 by decide]
    haveP hU10 : Form.and (RawCanonWorm (.var 700) (.var 10)) (SumSizeJ (.var 10) .zero (.var 701)) := by rw [← hS10]; exact assumeHead
    let Δ1 := (Form.and (RawCanonWorm (.var 700) (.var 828)) (SumSizeJ (.var 828) .zero (.var 701))).subst 828 (.var 10) :: Δ0
    have hFr1 : ∀ z, (11 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by rw [hS10]; exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    haveP hCm := markerO_isCNF (tbv 700) (tbv 702) (tbv 703) (tbv 706)
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))
    refine exE_as 820 11 (rawCanonWorm_total (tbv 706) (isCNF_to_raw (tbv 706) hCm)) (rawCanonWorm_boundIn _ _) (by decide)
      (hFr1 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr1 11 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hW11 : RawCanonWorm (.var 706) (.var 11) := by simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (706 : Nat) ≠ 820 by decide] using assumeHead
    let Δ2 := (RawCanonWorm (.var 706) (.var 820)).subst 820 (.var 11) :: Δ1
    have hFr2 : ∀ z, (12 ≤ z ∧ z ≤ 14) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (706 : Nat) ≠ 820 by decide]; exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    refine exE_as 820 12 (sumSizeJ_total (tbv 11) tb0 (rawCanonWorm_isWord (tbv 706) (tbv 11) (isCNF_to_raw (tbv 706) (weakHead hCm)) hW11)) (sumSizeJ_boundIn _ _ _) (by decide)
      (hFr2 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr2 12 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega)))
      (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    haveP hS12 : SumSizeJ (.var 11) .zero (.var 12) := by simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (11 : Nat) ≠ 820 by decide] using assumeHead
    let Δcur := (SumSizeJ (.var 11) .zero (.var 820)).subst 820 (.var 12) :: Δ2
    let hL0 : ∀ {f : Form}, Prov Δ0 f → Prov Δcur f := fun p => weakHead (weakHead (weakHead p))
    haveP hRa' := isCNF_to_raw (tbv 700) (hL0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
    haveP hNe' : Form.neg (.eq (.var 700) zeroO) := hL0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    haveP hM' : MarkerO (.var 700) (.var 702) (.var 703) (.var 706) := hL0 (weakHead (weakHead (weakHead assumeHead)))
    haveP hLimM := markerO_isLimit (tbv 700) (tbv 702) (tbv 703) (tbv 706) hRa' hNe' hM'
    haveP hNormM := markerO_norm_le (tbv 700) (tbv 702) (tbv 703) (tbv 706) (tbv 10) (tbv 11) (tbv 701) (tbv 12)
      hRa' hNe' hM' (andEL (weakHead (weakHead hU10))) (weakHead hW11) (andER (weakHead (weakHead hU10))) hS12
    exact ordLtAt_step (tbv 704) (tbv 706) (tbv 11) (tbv 12) (tbv 705)
      (hL0 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      (hL0 (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead hCm)) hLimM
      (hL0 (weakHead (weakHead assumeHead))) (weakHead hW11) hS12 (hL0 (weakHead assumeHead)) (leTransCtx hNormM (hL0 assumeHead))
  have hI := inst_hi7 (Γ := Γ) inner
    (fun _ _ _ _ _ _ _ => allBoundIn_imp wb_boundIn (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (norm0_boundIn _ _))
      (allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (markerO_boundIn _ _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (ordLtAt_boundIn _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _))
      (allBoundIn_imp (allBoundIn_le _ _ _ _)
        (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (ordLeAt_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (creditAt_boundIn _ _)))))))))))))
    (fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.and, Form.le, Form.subst, wb_subst hv, isCNF_subst (x := v) hv9, norm0_subst _ _ v ⟨hv9, by omega⟩,
        markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩,
        ordLeAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩,
        Term.subst, term_subst_num, show (5 : Nat) ≠ v by omega, ↓reduceIte])
    ha hna hr ht hp hsz hm hCl
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE hI hWB) hCa) hne) hN0) hLeD) hM) hOrd) hCred) hBnd

/-- Row march (`q` fast steps from `MarkerO a r q m` down to `MarkerO a r 0 m'`). -/
theorem battle_row {Γ : List Form} {a na r q p sz m : Term}
    (ha : TermBelow 800 a) (hna : TermBelow 800 na) (hr : TermBelow 800 r) (hq : TermBelow 800 q)
    (hp : TermBelow 800 p) (hsz : TermBelow 800 sz) (hm : TermBelow 800 m)
    (hWB : Prov Γ WB) (hCa : Prov Γ (IsCNF a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hN0 : Prov Γ (Norm0 a na))
    (hLeD : Prov Γ (.le p (.var 5))) (hM : Prov Γ (MarkerO a r q m)) (hOrd : Prov Γ (OrdLtAt p m)) (hCred : Prov Γ (CreditAt p sz))
    (hBnd : Prov Γ (.le (.add (.add (.mul (.num 25) na) (.mul (.num 15) r)) (.mul (.num 3) q)) sz)) :
    Prov Γ (.ex 846 (.and (MarkerO a r .zero (.var 846)) (.and (.le (.add p q) (.var 5)) (.and (OrdLtAt (.add p q) (.var 846)) (CreditAt (.add p q) (.add sz q)))))) := by
  let Res (a' r' q' p' sz' : Term) : Form :=
    .ex 846 (.and (MarkerO a' r' .zero (.var 846)) (.and (.le (.add p' q') (.var 5)) (.and (OrdLtAt (.add p' q') (.var 846)) (CreditAt (.add p' q') (.add sz' q')))))
  have hResB : ∀ a' r' q' p' sz', AllBoundIn 800 906 (Res a' r' q' p' sz') := fun _ _ _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_and (markerO_boundIn _ _ _ _)
      (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))
  have hResSub : ∀ a' r' q' p' sz' v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (Res a' r' q' p' sz').subst v s = Res (a'.subst v s) (r'.subst v s) (q'.subst v s) (p'.subst v s) (sz'.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have hne6 : (846 : Nat) ≠ v := by omega
      simp only [Res, Form.ex, Form.and, Form.le, Form.subst, hne6, ↓reduceIte, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩,
        ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩,
        Term.subst, show (5 : Nat) ≠ v by omega]
  have hResNF : ∀ {a' r' q' p' sz' : Term} {z : Nat}, z ∉ a'.vars → z ∉ r'.vars → z ∉ q'.vars → z ∉ p'.vars → z ∉ sz'.vars →
      z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 846 → z ∉ (Res a' r' q' p' sz').freeVars := fun h1 h2 h3 h4 h5 h6 h7 h8 _ =>
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (markerO_not_free h1 h2 (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars, h4, h3, h8] at hm)
        (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars, h4, h3]) (by simp [Term.vars]; omega) h6 h7)
          (creditAt_not_free (by simp [Term.vars, h4, h3]) (by simp [Term.vars, h5, h3]) h6 h7)))))
  let stepF (a' na' r' q' p' sz' m' : Term) : Form :=
    .imp (.le p' (.var 5)) (.imp (MarkerO a' r' q' m') (.imp (OrdLtAt p' m') (.imp (CreditAt p' sz')
    (.imp (.le (.add (.add (.mul (.num 25) na') (.mul (.num 15) r')) (.mul (.num 3) q')) sz') (Res a' r' q' p' sz')))))
  have hSFB : ∀ t0 t1 t2 t3 t4 t5 t6, AllBoundIn 800 906 (stepF t0 t1 t2 t3 t4 t5 t6) := fun _ _ _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _) (allBoundIn_imp (ordLtAt_boundIn _ _)
    (allBoundIn_imp (creditAt_boundIn _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (hResB _ _ _ _ _)))))
  have hSFSub : ∀ t0 t1 t2 t3 t4 t5 t6 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (stepF t0 t1 t2 t3 t4 t5 t6).subst v s = stepF (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) (t6.subst v s) :=
    fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [stepF, Form.le, Form.subst, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩,
        creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩, hResSub _ _ _ _ _ v hv, Term.subst, term_subst_num, show (5 : Nat) ≠ v by omega, ↓reduceIte]
  let inner (a' na' r' q' p' sz' m' : Term) : Form :=
    .imp WB (.imp (IsCNF a') (.imp (.neg (.eq a' zeroO)) (.imp (Norm0 a' na') (stepF a' na' r' q' p' sz' m'))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    -- Fix a=700, na=701, r=702, then induct on q=703 over ∀ 704 705 706 (stepF ...)!
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) ?_))
    have hCore : Prov [Norm0 (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsCNF (.var 700), WB]
        (.all 703 (.all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))) := by
      let Δbase := [Norm0 (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsCNF (.var 700), WB]
      let F := Form.all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))
      have hFrBase : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ (703 ≤ z ∧ z ≤ 706) ∨ 800 ≤ z → FreshInCtx z Δbase := fun z hz =>
        freshInCtx_cons (norm0_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _))))
      have hFSub : ∀ s, F.subst 703 s = .all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 701) (.var 702) s (.var 704) (.var 705) (.var 706)))) := fun s => by
        simp only [F, Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
          ↓reduceIte, hSFSub _ _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 703 by decide, show (701 : Nat) ≠ 703 by decide, show (702 : Nat) ≠ 703 by decide]
      refine indOn 703 F (hFrBase 703 (Or.inr (Or.inl (by omega)))) ?_ ?_
      · -- Base q = 0: witness m' = var 706!
        rw [hFSub .zero]
        refine allI 704 (hFrBase 704 (Or.inr (Or.inl (by omega)))) (allI 705 (hFrBase 705 (Or.inr (Or.inl (by omega)))) (allI 706 (hFrBase 706 (Or.inr (Or.inl (by omega))))
          (impI (impI (impI (impI (impI ?_)))))))
        refine exI_below 846 (.var 706) _ (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))) (tbv 706) ?_
        simp only [Form.and, Form.le, Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
          ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide]
        exact andI (weakHead (weakHead (weakHead assumeHead)))
          (andI (leRwL _ (eqSymm (addZero (.var 704))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (andI (ordLtAt_congr (tbv 704) (tbv 706) (termBelow_add (tbv 704) tb0) (tbv 706) (eqSymm (addZero _)) (eqRefl _) (weakHead (weakHead assumeHead)))
            (creditAt_congr (tbv 704) (tbv 705) (termBelow_add (tbv 704) tb0) (termBelow_add (tbv 705) tb0) (eqSymm (addZero _)) (eqSymm (addZero _)) (weakHead assumeHead))))
      · -- Step q -> succ q!
        rw [hFSub (.succ (.var 703))]
        have hFrF : ∀ z, 704 ≤ z → z ≤ 706 → FreshInCtx z (F :: Δbase) := fun z h1 h2 =>
          freshInCtx_cons (by
            by_cases c4 : z = 704; exact not_mem_freeVars_all (Or.inl c4)
            by_cases c5 : z = 705; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c5)))
            have c6 : z = 706 := by omega
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c6)))))) (hFrBase z (Or.inr (Or.inl (by omega))))
        refine allI 704 (hFrF 704 (by omega) (by omega)) (allI 705 (hFrF 705 (by omega) (by omega)) (allI 706 (hFrF 706 (by omega) (by omega))
          (impI (impI (impI (impI (impI ?_)))))))
        let Δ1 := [Form.le (.add (.add (.mul (.num 25) (.var 701)) (.mul (.num 15) (.var 702))) (.mul (.num 3) (.succ (.var 703)))) (.var 705),
          CreditAt (.var 704) (.var 705), OrdLtAt (.var 704) (.var 706), MarkerO (.var 700) (.var 702) (.succ (.var 703)) (.var 706),
          .le (.var 704) (.var 5), F] ++ Δbase
        have hFNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ z = 845 ∨ z = 846 → z ∉ F.freeVars := fun z hz =>
          not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
            (not_mem_freeVars_imp (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_imp (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
            (not_mem_freeVars_imp (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
            (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
              (by by_cases h6 : z = 846
                  · subst h6; exact not_mem_freeVars_ex_self 846 _
                  · exact hResNF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) h6)))))))))))
        have hFr1 : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ z = 845 ∨ z = 846 → FreshInCtx z Δ1 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
          (freshInCtx_cons (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (freshInCtx_cons (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (hFNF z hz)
          (hFrBase z (by rcases hz with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)))))))))
        have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ z = 845 → z ∉ (Res (.var 700) (.var 702) (.succ (.var 703)) (.var 704) (.var 705)).freeVars := fun z hz =>
          hResNF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) (by omega)
        -- 1. Advance 1 step via marker_battle_step!
        haveP hAdv := marker_battle_step (tbv 700) (tbv 701) (tbv 702) (termBelow_succ (tbv 703)) (tbv 704) (tbv 705) (tbv 706)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
          (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead
        -- 2. Construct m1 (var 10) for MarkerO 700 702 703 10!
        haveP hRa : IsRawE0 (.var 700) := isCNF_to_raw (tbv 700) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        refine exE_as 845 10 (markerO_total (tbv 700) (tbv 702) (tbv 703) hRa) (markerO_boundIn _ _ _ _) (by decide)
          (hFr1 845 (Or.inr (Or.inl rfl))) (hGNF 845 (Or.inr rfl)) (hFr1 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
          (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
        haveP hM10 : MarkerO (.var 700) (.var 702) (.var 703) (.var 10) := by
          simpa only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, Term.subst, ↓reduceIte,
            show (700 : Nat) ≠ 845 by decide, show (702 : Nat) ≠ 845 by decide, show (703 : Nat) ≠ 845 by decide] using assumeHead
        haveP hCa' : IsCNF (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        haveP hLtM := markerO_fast (tbv 700) (tbv 702) (tbv 703) (termBelow_succ (tbv 703)) (tbv 10) (tbv 706)
          (isCNF_to_raw (tbv 700) hCa') (leRefl (.var 703)) hM10 (weakHead (weakHead (weakHead (weakHead assumeHead))))
        haveP hOrd10 := ordLtAt_of_ltO_ordLeAt (termBelow_succ (tbv 704)) (tbv 10) (tbv 706)
          (markerO_isCNF (tbv 700) (tbv 702) (tbv 703) (tbv 10) hCa' hM10)
          (markerO_isCNF (tbv 700) (tbv 702) (termBelow_succ (tbv 703)) (tbv 706) hCa' (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          hLtM (andEL (andER (weakHead hAdv)))
        haveP hBnd10 : Form.le (.add (.add (.mul (.num 25) (.var 701)) (.mul (.num 15) (.var 702))) (.mul (.num 3) (.var 703))) (.succ (.var 705)) :=
          leTransCtx (WormMarkerPA.addLeAdd (leRefl _) (mulLeMulL (.num 3) (leOfLt (leRefl (.var 703)))))
            (leTransCtx (weakHead assumeHead) (leOfLt (leRefl (.var 705))))
        -- 3. Instantiate IH (F) at p' = succ 704, sz' = succ 705, m' = 10!
        haveP hI1 := allE 704 (.succ (.var 704)) _ (safe_of_boundIn_below (lo := 705) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _ _))))
          (fun z hz => by simp [Term.vars] at hz; omega)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte, hSFSub _ _ _ _ _ _ _ 704 (Or.inl (by decide)),
          Term.subst, show (700 : Nat) ≠ 704 by decide, show (701 : Nat) ≠ 704 by decide, show (702 : Nat) ≠ 704 by decide, show (703 : Nat) ≠ 704 by decide] at hI1
        haveP hI2 := allE 705 (.succ (.var 705)) _ (safe_of_boundIn_below (lo := 706) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _ _)))
          (fun z hz => by simp [Term.vars] at hz; omega)) hI1
        simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte, hSFSub _ _ _ _ _ _ _ 705 (Or.inl (by decide)),
          Term.subst, show (700 : Nat) ≠ 705 by decide, show (701 : Nat) ≠ 705 by decide, show (702 : Nat) ≠ 705 by decide, show (703 : Nat) ≠ 705 by decide, show (704 : Nat) ≠ 705 by decide] at hI2
        haveP hI3 := allE 706 (.var 10) _ (safe_of_boundIn_below (hSFB _ _ _ _ _ _ _) (tbv 10)) hI2
        simp only [hSFSub _ _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 706 by decide, show (701 : Nat) ≠ 706 by decide, show (702 : Nat) ≠ 706 by decide,
          show (703 : Nat) ≠ 706 by decide, show (704 : Nat) ≠ 706 by decide, show (705 : Nat) ≠ 706 by decide] at hI3
        haveP hResIH := impE (impE (impE (impE (impE hI3 (andEL (weakHead hAdv))) hM10) hOrd10) (andER (andER (weakHead hAdv)))) hBnd10
        -- Rewrite succ p + q = p + succ q and succ sz + q = sz + succ q!
        haveP hEqP : Form.eq (.add (.succ (.var 704)) (.var 703)) (.add (.var 704) (.succ (.var 703))) :=
          eqTrans (succAdd (.var 704) (.var 703)) (eqSymm (addSucc (.var 704) (.var 703)))
        haveP hEqSz : Form.eq (.add (.succ (.var 705)) (.var 703)) (.add (.var 705) (.succ (.var 703))) :=
          eqTrans (succAdd (.var 705) (.var 703)) (eqSymm (addSucc (.var 705) (.var 703)))
        let Δ2 := (MarkerO (.var 700) (.var 702) (.var 703) (.var 845)).subst 845 (.var 10) :: Δ1
        have hFr2 : ∀ z, z = 11 ∨ z = 846 → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (by simp only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 845 by decide, show (702 : Nat) ≠ 845 by decide, show (703 : Nat) ≠ 845 by decide]; exact markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (hFr1 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr rfl)))
        refine exE_as 846 11 hResIH (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))
          (by decide) (hFr2 846 (Or.inr rfl)) (not_mem_freeVars_ex_self 846 _) (hFr2 11 (Or.inl rfl)) (hGNF 11 (Or.inl (by omega)))
          (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))
                (creditAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))))) ?_
        haveP hU11 : Form.and (MarkerO (.var 700) (.var 702) .zero (.var 11)) (.and (.le (.add (.succ (.var 704)) (.var 703)) (.var 5))
            (.and (OrdLtAt (.add (.succ (.var 704)) (.var 703)) (.var 11)) (CreditAt (.add (.succ (.var 704)) (.var 703)) (.add (.succ (.var 705)) (.var 703))))) := by
          simpa only [Form.and, Form.le, Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
            ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
            creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, ↓reduceIte,
            show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (703 : Nat) ≠ 846 by decide,
            show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide] using assumeHead
        refine exI_below 846 (.var 11) _ (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))) (tbv 11) ?_
        simp only [Form.and, Form.le, Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
          ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (703 : Nat) ≠ 846 by decide,
          show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide]
        exact andI (andEL hU11) (andI (leRwL _ (weakHead hEqP) (andEL (andER hU11)))
          (andI (ordLtAt_congr (termBelow_add (termBelow_succ (tbv 704)) (tbv 703)) (tbv 11) (termBelow_add (tbv 704) (termBelow_succ (tbv 703))) (tbv 11) (weakHead hEqP) (eqRefl _) (andEL (andER (andER hU11))))
            (creditAt_congr (termBelow_add (termBelow_succ (tbv 704)) (tbv 703)) (termBelow_add (termBelow_succ (tbv 705)) (tbv 703))
              (termBelow_add (tbv 704) (termBelow_succ (tbv 703))) (termBelow_add (tbv 705) (termBelow_succ (tbv 703))) (weakHead hEqP) (weakHead hEqSz) (andER (andER (andER hU11))))))
    -- Lift `hCore` from `[Norm0, ¬a=0, IsCNF a, WB]` to `∀ 703 704 705 706, inner ...`!
    refine allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (impI (impI (impI (impI ?_)))))))
    exact allE_self 706 _ (allE_self 705 _ (allE_self 704 _ (allE_self 703 _ hCore)))
  have hI := inst_hi7 (Γ := Γ) inner
    (fun _ _ _ _ _ _ _ => allBoundIn_imp wb_boundIn (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (norm0_boundIn _ _))
      (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _ _))))))
    (fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.subst, wb_subst hv, isCNF_subst (x := v) hv9, norm0_subst _ _ v ⟨hv9, by omega⟩, hSFSub _ _ _ _ _ _ _ v hv, Term.subst])
    ha hna hr hq hp hsz hm hCl
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE hI hWB) hCa) hne) hN0) hLeD) hM) hOrd) hCred) hBnd

/-- Grid march (`d` rows of width `32 * L`, descending from `MarkerO a d (32 * L) m` to `MarkerO a 0 (32 * L) m'`). -/
theorem battle_grid {Γ : List Form} {a na L d p sz m : Term}
    (ha : TermBelow 800 a) (hna : TermBelow 800 na) (hL : TermBelow 800 L) (hd : TermBelow 800 d)
    (hp : TermBelow 800 p) (hsz : TermBelow 800 sz) (hm : TermBelow 800 m)
    (hWB : Prov Γ WB) (hCa : Prov Γ (IsCNF a)) (hne : Prov Γ (.neg (.eq a zeroO))) (hN0 : Prov Γ (Norm0 a na))
    (hNaL : Prov Γ (.le na L)) (hdLe : Prov Γ (.le d (.mul (.num 32) L)))
    (hLeD : Prov Γ (.le p (.var 5))) (hM : Prov Γ (MarkerO a d (.mul (.num 32) L) m)) (hOrd : Prov Γ (OrdLtAt p m))
    (hCred : Prov Γ (CreditAt p sz)) (hSzL : Prov Γ (.le (.mul (.num 640) L) sz)) :
    Prov Γ (.ex 847 (.ex 846
      (.and (.le (.add p (.mul d (.mul (.num 32) L))) (.var 847))
      (.and (.le (.var 847) (.var 5))
      (.and (MarkerO a .zero (.mul (.num 32) L) (.var 846))
      (.and (OrdLtAt (.var 847) (.var 846))
            (CreditAt (.var 847) (.add sz (.mul d (.mul (.num 32) L)))))))))) := by
  let Res (a' L' d' p' sz' : Term) : Form :=
    .ex 847 (.ex 846
      (.and (.le (.add p' (.mul d' (.mul (.num 32) L'))) (.var 847))
      (.and (.le (.var 847) (.var 5))
      (.and (MarkerO a' .zero (.mul (.num 32) L') (.var 846))
      (.and (OrdLtAt (.var 847) (.var 846))
            (CreditAt (.var 847) (.add sz' (.mul d' (.mul (.num 32) L')))))))))
  have hResB : ∀ a' L' d' p' sz', AllBoundIn 800 906 (Res a' L' d' p' sz') := fun _ _ _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _)
      (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))))
  have hResSub : ∀ a' L' d' p' sz' v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (Res a' L' d' p' sz').subst v s = Res (a'.subst v s) (L'.subst v s) (d'.subst v s) (p'.subst v s) (sz'.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      have n6 : (846 : Nat) ≠ v := by omega
      have n7 : (847 : Nat) ≠ v := by omega
      simp only [Res, Form.ex, Form.and, Form.le, Form.subst, n6, n7, ↓reduceIte, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩,
        ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩, creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩,
        Term.subst, term_subst_num, show (5 : Nat) ≠ v by omega]
  have hResNF : ∀ {a' L' d' p' sz' : Term} {z : Nat}, z ∉ a'.vars → z ∉ L'.vars → z ∉ d'.vars → z ∉ p'.vars → z ∉ sz'.vars →
      z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 846 → z ≠ 847 → z ∉ (Res a' L' d' p' sz').freeVars := fun h1 h2 h3 h4 h5 h6 h7 h8 _ _ =>
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num, h4, h3, h2] at hm; omega)
      (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars, h8] at hm; omega)
      (not_mem_freeVars_and (markerO_not_free h1 (by simp [Term.vars]) (by simp [Term.vars, term_vars_num, h2]) (by simp [Term.vars]; omega))
      (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h6 h7)
        (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars, term_vars_num, h5, h3, h2]) h6 h7))))))))
  let stepF (a' L' d' p' sz' m' : Term) : Form :=
    .imp (.le d' (.mul (.num 32) L')) (.imp (.le p' (.var 5)) (.imp (MarkerO a' d' (.mul (.num 32) L') m')
    (.imp (OrdLtAt p' m') (.imp (CreditAt p' sz') (.imp (.le (.mul (.num 640) L') sz') (Res a' L' d' p' sz'))))))
  have hSFB : ∀ t0 t1 t2 t3 t4 t5, AllBoundIn 800 906 (stepF t0 t1 t2 t3 t4 t5) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (markerO_boundIn _ _ _ _)
    (allBoundIn_imp (ordLtAt_boundIn _ _) (allBoundIn_imp (creditAt_boundIn _ _) (allBoundIn_imp (allBoundIn_le _ _ _ _) (hResB _ _ _ _ _))))))
  have hSFSub : ∀ t0 t1 t2 t3 t4 t5 v, (700 ≤ v ∧ v < 800) ∨ 940 ≤ v → ∀ s,
      (stepF t0 t1 t2 t3 t4 t5).subst v s = stepF (t0.subst v s) (t1.subst v s) (t2.subst v s) (t3.subst v s) (t4.subst v s) (t5.subst v s) :=
    fun _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [stepF, Form.le, Form.subst, markerO_subst _ _ _ _ v ⟨hv9, by omega⟩, ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩,
        creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩, hResSub _ _ _ _ _ v hv, Term.subst, term_subst_num, show (5 : Nat) ≠ v by omega, ↓reduceIte]
  let inner (a' na' L' d' p' sz' m' : Term) : Form :=
    .imp WB (.imp (IsCNF a') (.imp (.neg (.eq a' zeroO)) (.imp (Norm0 a' na') (.imp (.le na' L') (stepF a' L' d' p' sz' m')))))
  have hCl : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706
      (inner (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) ?_))
    have hCore : Prov [.le (.var 701) (.var 702), Norm0 (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsCNF (.var 700), WB]
        (.all 703 (.all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706)))))) := by
      let Δbase := [Form.le (.var 701) (.var 702), Norm0 (.var 700) (.var 701), .neg (.eq (.var 700) zeroO), IsCNF (.var 700), WB]
      let F := Form.all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706))))
      have hFrBase : ∀ z, (10 ≤ z ∧ z ≤ 16) ∨ (703 ≤ z ∧ z ≤ 706) ∨ 800 ≤ z → FreshInCtx z Δbase := fun z hz =>
        freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (norm0_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega))
        (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _)))))
      have hFSub : ∀ s, F.subst 703 s = .all 704 (.all 705 (.all 706 (stepF (.var 700) (.var 702) s (.var 704) (.var 705) (.var 706)))) := fun s => by
        simp only [F, Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide, show (706 : Nat) ≠ 703 by decide,
          ↓reduceIte, hSFSub _ _ _ _ _ _ 703 (Or.inl (by decide)), Term.subst, show (700 : Nat) ≠ 703 by decide, show (702 : Nat) ≠ 703 by decide]
      refine indOn 703 F (hFrBase 703 (Or.inr (Or.inl (by omega)))) ?_ ?_
      · -- Base d = 0: witness p' = 704, m' = 706!
        rw [hFSub .zero]
        refine allI 704 (hFrBase 704 (Or.inr (Or.inl (by omega)))) (allI 705 (hFrBase 705 (Or.inr (Or.inl (by omega)))) (allI 706 (hFrBase 706 (Or.inr (Or.inl (by omega))))
          (impI (impI (impI (impI (impI (impI ?_))))))))
        haveP h0Mul : Form.eq (.mul .zero (.mul (.num 32) (.var 702))) .zero := zeroMul _
        refine exI_below 847 (.var 704) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))))) (tbv 704) ?_
        simp only [Form.ex, Form.and, Form.le, Form.subst, show (846 : Nat) ≠ 847 by decide, ↓reduceIte,
          markerO_subst _ _ _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide)⟩, ordLtAt_subst _ _ 847 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, term_subst_num,
          show (700 : Nat) ≠ 847 by decide, show (702 : Nat) ≠ 847 by decide, show (704 : Nat) ≠ 847 by decide, show (705 : Nat) ≠ 847 by decide, show (5 : Nat) ≠ 847 by decide]
        refine exI_below 846 (.var 706) _ (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))) (tbv 706) ?_
        simp only [Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
          ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, term_subst_num, ↓reduceIte,
          show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide]
        exact andI (leRwL _ (eqSymm (eqTrans (congrAddR _ h0Mul) (addZero _))) (leRefl _))
          (andI (weakHead (weakHead (weakHead (weakHead assumeHead))))
          (andI (weakHead (weakHead (weakHead assumeHead)))
          (andI (weakHead (weakHead assumeHead))
            (creditAt_congr (tbv 704) (tbv 705) (tbv 704) (termBelow_add (tbv 705) (termBelow_mul tb0 (termBelow_mul (termBelow_num 800 32) (tbv 702))))
              (eqRefl _) (eqSymm (eqTrans (congrAddR _ h0Mul) (addZero _))) (weakHead assumeHead)))))
      · -- Step d -> succ d!
        rw [hFSub (.succ (.var 703))]
        have hFrF : ∀ z, 704 ≤ z → z ≤ 706 → FreshInCtx z (F :: Δbase) := fun z h1 h2 =>
          freshInCtx_cons (by
            by_cases c4 : z = 704; exact not_mem_freeVars_all (Or.inl c4)
            by_cases c5 : z = 705; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c5)))
            have c6 : z = 706 := by omega
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl c6)))))) (hFrBase z (Or.inr (Or.inl (by omega))))
        refine allI 704 (hFrF 704 (by omega) (by omega)) (allI 705 (hFrF 705 (by omega) (by omega)) (allI 706 (hFrF 706 (by omega) (by omega))
          (impI (impI (impI (impI (impI (impI ?_))))))))
        let S := Term.mul (.num 32) (.var 702)
        have hSB : TermBelow 800 S := termBelow_mul (termBelow_num 800 32) (tbv 702)
        let Δ1 := [Form.le (.mul (.num 640) (.var 702)) (.var 705), CreditAt (.var 704) (.var 705), OrdLtAt (.var 704) (.var 706),
          MarkerO (.var 700) (.succ (.var 703)) S (.var 706), .le (.var 704) (.var 5), .le (.succ (.var 703)) S, F] ++ Δbase
        have hFNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ z = 845 ∨ z = 846 ∨ z = 847 → z ∉ F.freeVars := fun z hz =>
          not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
            (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
            (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
            (not_mem_freeVars_imp (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars, term_vars_num]; omega) (by simp [Term.vars]; omega))
            (not_mem_freeVars_imp (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
            (not_mem_freeVars_imp (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
            (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
              (by by_cases h7 : z = 847; exact not_mem_freeVars_ex (Or.inl h7)
                  by_cases h6 : z = 846; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h6)))
                  exact hResNF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) h6 h7))))))))))))
        have hFr1 : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ z = 845 ∨ z = 846 ∨ z = 847 → FreshInCtx z Δ1 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars, term_vars_num] at hm; omega)
          (freshInCtx_cons (creditAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (freshInCtx_cons (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (freshInCtx_cons (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [S, Term.vars, term_vars_num]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm; omega)
          (freshInCtx_cons (hFNF z hz)
          (hFrBase z (by rcases hz with h | rfl | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))))))))))
        have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 14) ∨ z = 845 ∨ z = 846 ∨ z = 847 → z ∉ (Res (.var 700) (.var 702) (.succ (.var 703)) (.var 704) (.var 705)).freeVars := fun z hz => by
          by_cases h7 : z = 847; exact not_mem_freeVars_ex (Or.inl h7)
          by_cases h6 : z = 846; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl h6)))
          exact hResNF (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) h6 h7
        -- 1. Run battle_row for q = S = 32 * 702 -> unpack m0 = var 10!
        haveP hRowBnd := leTransCtx (norm_grid_le (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (leRefl S)) assumeHead
        haveP hRowEx := battle_row (tbv 700) (tbv 701) (termBelow_succ (tbv 703)) hSB (tbv 704) (tbv 705) (tbv 706)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
          (weakHead (weakHead assumeHead)) (weakHead assumeHead) hRowBnd
        refine exE_as 846 10 hRowEx
          (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))
          (by decide) (hFr1 846 (Or.inr (Or.inr (Or.inl rfl)))) (hGNF 846 (Or.inr (Or.inr (Or.inl rfl))))
          (hFr1 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
          (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm)
              (not_mem_freeVars_and (ordLtAt_not_free (by simp [S, Term.vars, term_vars_num]) (by simp [Term.vars]) (by decide) (by decide))
                (creditAt_not_free (by simp [S, Term.vars, term_vars_num]) (by simp [S, Term.vars, term_vars_num]) (by decide) (by decide))))) ?_
        have hS10 : (Form.and (MarkerO (.var 700) (.succ (.var 703)) .zero (.var 846)) (.and (.le (.add (.var 704) S) (.var 5))
            (.and (OrdLtAt (.add (.var 704) S) (.var 846)) (CreditAt (.add (.var 704) S) (.add (.var 705) S))))).subst 846 (.var 10) =
            .and (MarkerO (.var 700) (.succ (.var 703)) .zero (.var 10)) (.and (.le (.add (.var 704) S) (.var 5))
            (.and (OrdLtAt (.add (.var 704) S) (.var 10)) (CreditAt (.add (.var 704) S) (.add (.var 705) S)))) := by
          simp only [Form.and, Form.le, Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
            ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
            creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, S, Term.subst, term_subst_num, ↓reduceIte,
            show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (703 : Nat) ≠ 846 by decide,
            show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide]
        haveP hU10 : Form.and (MarkerO (.var 700) (.succ (.var 703)) .zero (.var 10)) (.and (.le (.add (.var 704) S) (.var 5))
            (.and (OrdLtAt (.add (.var 704) S) (.var 10)) (CreditAt (.add (.var 704) S) (.add (.var 705) S)))) := by rw [← hS10]; exact assumeHead
        let Δ2 := (Form.and (MarkerO (.var 700) (.succ (.var 703)) .zero (.var 846)) (.and (.le (.add (.var 704) S) (.var 5))
            (.and (OrdLtAt (.add (.var 704) S) (.var 846)) (CreditAt (.add (.var 704) S) (.add (.var 705) S))))).subst 846 (.var 10) :: Δ1
        have hFr2 : ∀ z, (11 ≤ z ∧ z ≤ 14) ∨ z = 845 ∨ z = 846 ∨ z = 847 → FreshInCtx z Δ2 := fun z hz =>
          freshInCtx_cons (by
            rw [hS10]
            exact not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm; omega)
                (not_mem_freeVars_and (ordLtAt_not_free (by simp [S, Term.vars, term_vars_num]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
                  (creditAt_not_free (by simp [S, Term.vars, term_vars_num]; omega) (by simp [S, Term.vars, term_vars_num]; omega) (by omega) (by omega)))))
            (hFr1 z (by rcases hz with h | rfl | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        -- 2. Slow drop step at m0 = var 10!
        haveP hDropBnd := leTransCtx (norm_grid_le (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (zeroLe S))
          (leTransCtx (weakHead assumeHead) (leftLeAdd (.var 705) S))
        haveP hDrop := marker_battle_step (tbv 700) (tbv 701) (termBelow_succ (tbv 703)) tb0 (termBelow_add (tbv 704) hSB) (termBelow_add (tbv 705) hSB) (tbv 10)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (andEL (andER hU10)) (andEL hU10) (andEL (andER (andER hU10))) (andER (andER (andER hU10))) hDropBnd
        -- 3. Construct m1 = var 11 for MarkerO 700 703 S 11!
        haveP hCa' : IsCNF (.var 700) := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        refine exE_as 845 11 (markerO_total (tbv 700) (tbv 703) hSB (isCNF_to_raw (tbv 700) hCa')) (markerO_boundIn _ _ _ _) (by decide)
          (hFr2 845 (Or.inr (Or.inl rfl))) (hGNF 845 (Or.inr (Or.inl rfl))) (hFr2 11 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
          (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [S, Term.vars, term_vars_num]) (by simp [Term.vars])) ?_
        have hS11 : (MarkerO (.var 700) (.var 703) S (.var 845)).subst 845 (.var 11) = MarkerO (.var 700) (.var 703) S (.var 11) := by
          simp only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, S, Term.subst, term_subst_num, ↓reduceIte,
            show (700 : Nat) ≠ 845 by decide, show (702 : Nat) ≠ 845 by decide, show (703 : Nat) ≠ 845 by decide]
        haveP hM11 : MarkerO (.var 700) (.var 703) S (.var 11) := by rw [← hS11]; exact assumeHead
        haveP hLtM := markerO_slow (tbv 700) (tbv 703) (termBelow_succ (tbv 703)) hSB tb0 (tbv 11) (tbv 10)
          (isCNF_to_raw (tbv 700) (weakHead hCa')) (leRefl (.var 703)) hM11 (andEL (weakHead hU10))
        haveP hOrd11 := ordLtAt_of_ltO_ordLeAt (termBelow_succ (termBelow_add (tbv 704) hSB)) (tbv 11) (tbv 10)
          (markerO_isCNF (tbv 700) (tbv 703) hSB (tbv 11) (weakHead hCa') hM11)
          (markerO_isCNF (tbv 700) (termBelow_succ (tbv 703)) tb0 (tbv 10) (weakHead hCa') (andEL (weakHead hU10)))
          hLtM (andEL (andER (weakHead hDrop)))
        haveP hCred11 := creditAt_mono (termBelow_succ (termBelow_add (tbv 704) hSB)) (termBelow_add (tbv 705) hSB) (termBelow_succ (termBelow_add (tbv 705) hSB))
          (leOfLt (leRefl _)) (andER (andER (weakHead hDrop)))
        -- 4. Instantiate IH (F) at p1 = succ (704 + S), sz1 = 705 + S, m1 = 11!
        let p1 := Term.succ (.add (.var 704) S)
        let sz1 := Term.add (.var 705) S
        have hp1B : TermBelow 800 p1 := termBelow_succ (termBelow_add (tbv 704) hSB)
        have hsz1B : TermBelow 800 sz1 := termBelow_add (tbv 705) hSB
        haveP hI1 := allE 704 p1 _ (safe_of_boundIn_below (lo := 705) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _))))
          (fun z hz => by simp [p1, S, Term.vars, term_vars_num] at hz; omega))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (706 : Nat) ≠ 704 by decide, ↓reduceIte, hSFSub _ _ _ _ _ _ 704 (Or.inl (by decide)),
          Term.subst, show (700 : Nat) ≠ 704 by decide, show (702 : Nat) ≠ 704 by decide, show (703 : Nat) ≠ 704 by decide] at hI1
        haveP hI2 := allE 705 sz1 _ (safe_of_boundIn_below (lo := 706) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _)))
          (fun z hz => by simp [sz1, S, Term.vars, term_vars_num] at hz; omega)) hI1
        simp only [Form.subst, show (706 : Nat) ≠ 705 by decide, ↓reduceIte, hSFSub _ _ _ _ _ _ 705 (Or.inl (by decide)),
          Term.subst, show (700 : Nat) ≠ 705 by decide, show (702 : Nat) ≠ 705 by decide, show (703 : Nat) ≠ 705 by decide,
          term_subst_of_not_free p1 705 _ (by simp [p1, S, Term.vars, term_vars_num])] at hI2
        haveP hI3 := allE 706 (.var 11) _ (safe_of_boundIn_below (hSFB _ _ _ _ _ _) (tbv 11)) hI2
        simp only [hSFSub _ _ _ _ _ _ 706 (Or.inl (by decide)), Term.subst, ↓reduceIte,
          show (700 : Nat) ≠ 706 by decide, show (702 : Nat) ≠ 706 by decide, show (703 : Nat) ≠ 706 by decide,
          term_subst_of_not_free p1 706 _ (by simp [p1, S, Term.vars, term_vars_num]), term_subst_of_not_free sz1 706 _ (by simp [sz1, S, Term.vars, term_vars_num])] at hI3
        haveP hResIH := impE (impE (impE (impE (impE (impE hI3
          (leTransCtx (leOfLt (leRefl (.var 703))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
          (andEL (weakHead hDrop))) hM11) hOrd11) hCred11) (leTransCtx (weakHead (weakHead assumeHead)) (leftLeAdd (.var 705) S))
        -- Unpack Res(p1, sz1) -> (p' = 12, m' = 13) and re-pack as Res(704, 705) for succ d!
        let Δ3 := (MarkerO (.var 700) (.var 703) S (.var 845)).subst 845 (.var 11) :: Δ2
        have hFr3 : ∀ z, (12 ≤ z ∧ z ≤ 13) ∨ z = 846 ∨ z = 847 → FreshInCtx z Δ3 := fun z hz =>
          freshInCtx_cons (by rw [hS11]; exact markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [S, Term.vars, term_vars_num]; omega) (by simp [Term.vars]; omega))
            (hFr2 z (by rcases hz with h | rfl | rfl; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))))
        refine exE2_as 847 846 12 13 hResIH ⟨by omega, by omega⟩ (by omega)
          (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))))
          (by omega) (by omega) (by omega)
          (hFr3 847 (Or.inr (Or.inr rfl))) (hFr3 846 (Or.inr (Or.inl rfl)))
          (hGNF 847 (Or.inr (Or.inr (Or.inr rfl)))) (hGNF 846 (Or.inr (Or.inr (Or.inl rfl))))
          (hFr3 12 (Or.inl (by omega))) (hFr3 13 (Or.inl (by omega)))
          (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, p1, S, Term.vars, term_vars_num] at hm)
            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
            (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, term_vars_num]) (by simp [Term.vars]))
            (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))
              (creditAt_not_free (by simp [Term.vars]) (by simp [sz1, S, Term.vars, term_vars_num]) (by decide) (by decide))))))
          (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, p1, S, Term.vars, term_vars_num] at hm)
            (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
            (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, term_vars_num]) (by simp [Term.vars]))
            (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))
              (creditAt_not_free (by simp [Term.vars]) (by simp [sz1, S, Term.vars, term_vars_num]) (by decide) (by decide)))))) ?_
        haveP hU : Form.and (.le (.add p1 (.mul (.var 703) S)) (.var 12)) (.and (.le (.var 12) (.var 5))
            (.and (MarkerO (.var 700) .zero S (.var 13)) (.and (OrdLtAt (.var 12) (.var 13)) (CreditAt (.var 12) (.add sz1 (.mul (.var 703) S)))))) := by
          simpa only [Form.and, Form.le, Form.subst, markerO_subst _ _ _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
            markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
            ordLtAt_subst _ _ 847 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
            ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
            creditAt_subst _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
            creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
            p1, sz1, S, Term.subst, term_subst_num, ↓reduceIte,
            show (846 : Nat) ≠ 847 by decide, show (12 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 847 by decide, show (5 : Nat) ≠ 846 by decide,
            show (700 : Nat) ≠ 847 by decide, show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 847 by decide, show (702 : Nat) ≠ 846 by decide,
            show (703 : Nat) ≠ 847 by decide, show (703 : Nat) ≠ 846 by decide, show (704 : Nat) ≠ 847 by decide, show (704 : Nat) ≠ 846 by decide,
            show (705 : Nat) ≠ 847 by decide, show (705 : Nat) ≠ 846 by decide] using assumeHead
        let hMulStep {Δ : List Form} (x : Term) : Prov Δ (Form.eq (.add (.add x S) (.mul (.var 703) S)) (.add x (.mul (.succ (.var 703)) S))) :=
          eqTrans (addAssoc x S (.mul (.var 703) S)) (congrAddR x (eqTrans (addComm S _) (eqSymm (succMul (.var 703) S))))
        haveP hLeP : Form.le (.add (.var 704) (.mul (.succ (.var 703)) S)) (.var 12) :=
          leTransCtx (leRwL _ (hMulStep (.var 704)) (WormMarkerPA.addLeAdd (leOfLt (leRefl (.add (.var 704) S))) (leRefl _))) (andEL hU)
        haveP hCredFinal := creditAt_congr (tbv 12) (termBelow_add hsz1B (termBelow_mul (tbv 703) hSB))
          (tbv 12) (termBelow_add (tbv 705) (termBelow_mul (termBelow_succ (tbv 703)) hSB)) (eqRefl _) (hMulStep (.var 705)) (andER (andER (andER (andER hU))))
        refine exI_below 847 (.var 12) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))))) (tbv 12) ?_
        simp only [Form.ex, Form.and, Form.le, Form.subst, show (846 : Nat) ≠ 847 by decide, ↓reduceIte,
          markerO_subst _ _ _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide)⟩, ordLtAt_subst _ _ 847 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, term_subst_num,
          show (700 : Nat) ≠ 847 by decide, show (702 : Nat) ≠ 847 by decide, show (703 : Nat) ≠ 847 by decide, show (704 : Nat) ≠ 847 by decide, show (705 : Nat) ≠ 847 by decide, show (5 : Nat) ≠ 847 by decide]
        refine exI_below 846 (.var 13) _ (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _))))) (tbv 13) ?_
        simp only [Form.subst, markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
          ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
          creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩, Term.subst, term_subst_num, ↓reduceIte,
          show (12 : Nat) ≠ 846 by decide, show (700 : Nat) ≠ 846 by decide, show (702 : Nat) ≠ 846 by decide, show (703 : Nat) ≠ 846 by decide, show (704 : Nat) ≠ 846 by decide, show (705 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 846 by decide]
        exact andI hLeP (andI (andEL (andER hU)) (andI (andEL (andER (andER hU))) (andI (andEL (andER (andER (andER hU)))) hCredFinal)))
    refine allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (allI 706 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))
    exact allE_self 706 _ (allE_self 705 _ (allE_self 704 _ (allE_self 703 _ hCore)))
  have hI := inst_hi7 (Γ := Γ) inner
    (fun _ _ _ _ _ _ _ => allBoundIn_imp wb_boundIn (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isCNF_boundIn _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (norm0_boundIn _ _))
      (allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_mono (by omega) (by omega) (hSFB _ _ _ _ _ _)))))))
    (fun _ _ _ _ _ _ _ v hv _ => by
      have hv9 : v < 900 ∨ 906 ≤ v := by omega
      simp only [inner, Form.le, Form.subst, wb_subst hv, isCNF_subst (x := v) hv9, norm0_subst _ _ v ⟨hv9, by omega⟩, hSFSub _ _ _ _ _ _ v hv, Term.subst])
    ha hna hL hd hp hsz hm hCl
  exact impE (impE (impE (impE (impE (impE (impE (impE (impE (impE (impE hI hWB) hCa) hne) hN0) hNaL) hdLe) hLeD) hM) hOrd) hCred) hSzL

/-! ## 5. Hardy Prefix Existence and Main Theorem (`wormBattle_forces_hardy`) -/

/-- Valid `k`-step Hardy prefix encoded by `(bH, cH)` starting at `(α, x)`.
    Matches the first two conjuncts of `PAKit.CNF.HardyRun` verbatim. -/
def HardyPrefix (bH cH k α x : Term) : Form :=
  .and (betaAt hrQ bH cH .zero (pairT α x))
    (.bAll hrI k
      (.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
        (.and (betaAt hrQ bH cH (.var hrI) (pairT (.var hrA1) (.var hrX1)))
        (.and (betaAt hrQ bH cH (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
              (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))))

theorem hardyPrefix_boundIn (bH cH k α x : Term) : AllBoundIn 800 906 (HardyPrefix bH cH k α x) :=
  allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
    (allBoundIn_bAll (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
            (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))))))

theorem hardyPrefix_not_free {z : Nat} {bH cH k α x : Term}
    (hb : z ∉ bH.vars) (hc : z ∉ cH.vars) (hk : z ∉ k.vars) (hα : z ∉ α.vars) (hx : z ∉ x.vars) :
    z ∉ (HardyPrefix bH cH k α x).freeVars := by
  refine not_mem_freeVars_and (betaAt_not_free hb hc (by simp [Term.vars]) (by simp [pairT_vars, hα, hx])) ?_
  by_cases hzI : z = hrI
  · subst hzI; exact not_mem_freeVars_bAll (Or.inl rfl)
  · refine not_mem_freeVars_bAll (Or.inr ⟨hk, ?_⟩)
    by_cases hzA1 : z = hrA1; · subst hzA1; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases hzX1 : z = hrX1; · subst hzX1; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases hzA2 : z = hrA2; · subst hzA2; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases hzX2 : z = hrX2; · subst hzX2; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (betaAt_not_free hb hc (by simp [Term.vars]; exact hzI) (by simp [pairT_vars, Term.vars]; exact ⟨hzA1, hzX1⟩))
      (not_mem_freeVars_and
        (betaAt_not_free hb hc (by simp [Term.vars]; exact hzI) (by simp [pairT_vars, Term.vars]; exact ⟨hzA2, hzX2⟩))
        (hardyStepO_not_free (by simp [Term.vars]; exact hzA1) (by simp [Term.vars]; exact hzX1)
          (by simp [Term.vars]; exact hzA2) (by simp [Term.vars]; exact hzX2)))))

theorem hardyPrefix_subst (v : Nat)
    (hv : v < 800 ∨ (870 ≤ v ∧ v < 900) ∨ 906 ≤ v)
    (bH cH k α x s : Term) :
    (HardyPrefix bH cH k α x).subst v s =
      HardyPrefix (bH.subst v s) (cH.subst v s) (k.subst v s) (α.subst v s) (x.subst v s) := by
  have hv9 : v < 900 ∨ 906 ≤ v := by omega
  have hneI : hrI ≠ v := by omega
  have hneA1 : hrA1 ≠ v := by omega
  have hneX1 : hrX1 ≠ v := by omega
  have hneA2 : hrA2 ≠ v := by omega
  have hneX2 : hrX2 ≠ v := by omega
  have hneQ : hrQ ≠ v := by omega
  simp only [HardyPrefix, Form.bAll, form_subst_and, Form.subst, form_subst_ex_ne hneA1,
    form_subst_ex_ne hneX1, form_subst_ex_ne hneA2, form_subst_ex_ne hneX2,
    betaAt_subst hneQ, PAKit.Code.pairT_subst, hardyStepO_subst (x := v) hv9, Term.subst,
    hneI, hneA1, hneX1, hneA2, hneX2, ↓reduceIte]

private theorem hardyPrefix_step_pack {Γ : List Form} {bH cH i a1 x1 a2 x2 : Term}
    (ha1 : TermBelow 800 a1) (hx1 : TermBelow 800 x1) (ha2 : TermBelow 800 a2) (hx2 : TermBelow 800 x2)
    (hi : hrA1 ∉ i.vars ∧ hrX1 ∉ i.vars ∧ hrA2 ∉ i.vars ∧ hrX2 ∉ i.vars)
    (hb : TermBelow 800 bH) (hc : TermBelow 800 cH)
    (h1 : Prov Γ (betaAt hrQ bH cH i (pairT a1 x1)))
    (h2 : Prov Γ (betaAt hrQ bH cH (.succ i) (pairT a2 x2)))
    (hS : Prov Γ (HardyStepO a1 x1 a2 x2)) :
    Prov Γ (.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
      (.and (betaAt hrQ bH cH i (pairT (.var hrA1) (.var hrX1)))
      (.and (betaAt hrQ bH cH (.succ i) (pairT (.var hrA2) (.var hrX2)))
            (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))) := by
  have hB : ∀ t1 t2 t3 t4, AllBoundIn 800 906 (.and (betaAt hrQ bH cH i (pairT t1 t2))
      (.and (betaAt hrQ bH cH (.succ i) (pairT t3 t4)) (HardyStepO t1 t2 t3 t4))) := fun _ _ _ _ =>
    allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))
  refine exI_below hrA1 a1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)))) ha1 ?_
  simp only [form_subst_ex_ne (show hrX1 ≠ hrA1 by decide), form_subst_ex_ne (show hrA2 ≠ hrA1 by decide), form_subst_ex_ne (show hrX2 ≠ hrA1 by decide),
    form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by decide), PAKit.Code.pairT_subst, hardyStepO_subst (x := hrA1) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    show hrX1 ≠ hrA1 by decide, show hrA2 ≠ hrA1 by decide, show hrX2 ≠ hrA1 by decide,
    term_subst_of_not_free bH hrA1 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH hrA1 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free i hrA1 _ hi.1]
  refine exI_below hrX1 x1 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _))) hx1 ?_
  simp only [form_subst_ex_ne (show hrA2 ≠ hrX1 by decide), form_subst_ex_ne (show hrX2 ≠ hrX1 by decide),
    form_subst_and, betaAt_subst (show hrQ ≠ hrX1 by decide), PAKit.Code.pairT_subst, hardyStepO_subst (x := hrX1) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    show hrA2 ≠ hrX1 by decide, show hrX2 ≠ hrX1 by decide,
    term_subst_of_not_free bH hrX1 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH hrX1 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free i hrX1 _ hi.2.1, term_subst_of_not_free a1 hrX1 _ (termBelow_not_mem ha1 (by omega))]
  refine exI_below hrA2 a2 _ (allBoundIn_ex (by omega) (by omega) (hB _ _ _ _)) ha2 ?_
  simp only [form_subst_ex_ne (show hrX2 ≠ hrA2 by decide),
    form_subst_and, betaAt_subst (show hrQ ≠ hrA2 by decide), PAKit.Code.pairT_subst, hardyStepO_subst (x := hrA2) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    show hrX2 ≠ hrA2 by decide,
    term_subst_of_not_free bH hrA2 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH hrA2 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free i hrA2 _ hi.2.2.1, term_subst_of_not_free a1 hrA2 _ (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free x1 hrA2 _ (termBelow_not_mem hx1 (by omega))]
  refine exI_below hrX2 x2 _ (hB _ _ _ _) hx2 ?_
  simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrX2 by decide), PAKit.Code.pairT_subst, hardyStepO_subst (x := hrX2) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free bH hrX2 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH hrX2 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free i hrX2 _ hi.2.2.2, term_subst_of_not_free a1 hrX2 _ (termBelow_not_mem ha1 (by omega)),
    term_subst_of_not_free x1 hrX2 _ (termBelow_not_mem hx1 (by omega)), term_subst_of_not_free a2 hrX2 _ (termBelow_not_mem ha2 (by omega))]
  exact andI h1 (andI h2 hS)

/-- Existence of a `k`-step Hardy prefix from `(var 1, var 0)` when `IsCNF (var 1)`. -/
theorem hardyPrefix_exists :
    Prov [IsCNF (.var 1)] (.all 700 (.ex 870 (.ex 871 (.and (HardyPrefix (.var 870) (.var 871) (.var 700) (.var 1) (.var 0))
      (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 870) (.var 871) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))))))))) := by
  let P (k : Term) : Form :=
    .ex 870 (.ex 871 (.and (HardyPrefix (.var 870) (.var 871) k (.var 1) (.var 0))
      (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 870) (.var 871) k (pairT (.var 872) (.var 873))) (IsCNF (.var 872)))))))
  have hPSub : ∀ k, (P (.var 700)).subst 700 k = P k := fun k => by
    simp only [P, form_subst_ex_ne (show (870 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (871 : Nat) ≠ 700 by decide),
      form_subst_ex_ne (show (872 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 700 by decide),
      form_subst_and, hardyPrefix_subst 700 (by decide),
      betaAt_subst (show hrQ ≠ 700 by decide), PAKit.Code.pairT_subst, isCNF_subst (x := 700) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (870 : Nat) ≠ 700 by decide, show (871 : Nat) ≠ 700 by decide, show (872 : Nat) ≠ 700 by decide, show (873 : Nat) ≠ 700 by decide,
      show (0 : Nat) ≠ 700 by decide, show (1 : Nat) ≠ 700 by decide]
  have hPNF : ∀ k z, z ∉ k.vars → z ≠ 0 → z ≠ 1 → z ∉ (P k).freeVars := fun k z hk h0 h1 => by
    by_cases h70 : z = 870; · subst h70; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases h71 : z = 871; · subst h71; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (hardyPrefix_not_free (by simp [Term.vars]; exact h70) (by simp [Term.vars]; exact h71) hk (by simp [Term.vars]; exact h1) (by simp [Term.vars]; exact h0)) ?_))
    by_cases h72 : z = 872; · subst h72; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases h73 : z = 873; · subst h73; exact not_mem_freeVars_ex (Or.inl rfl)
    exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
      (betaAt_not_free (by simp [Term.vars]; exact h70) (by simp [Term.vars]; exact h71) hk (by simp [pairT_vars, Term.vars]; exact ⟨h72, h73⟩))
      (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; exact h72))))
  have hPack : ∀ {Δ : List Form} {k bH cH a x : Term},
      TermBelow 800 k → TermBelow 800 bH → TermBelow 800 cH → TermBelow 800 a → TermBelow 800 x →
      Prov Δ (HardyPrefix bH cH k (.var 1) (.var 0)) →
      Prov Δ (betaAt hrQ bH cH k (pairT a x)) →
      Prov Δ (IsCNF a) → Prov Δ (P k) := by
    intro Δ k bH cH a x hk hb hc ha hx hHP hAt hCa
    have hBi : ∀ t0 t1, AllBoundIn 800 906 (.and (HardyPrefix t0 t1 k (.var 1) (.var 0))
        (.ex 872 (.ex 873 (.and (betaAt hrQ t0 t1 k (pairT (.var 872) (.var 873))) (IsCNF (.var 872)))))) := fun _ _ =>
      allBoundIn_and (hardyPrefix_boundIn _ _ _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _))))
    refine exI_below 870 bH _ (allBoundIn_ex (by omega) (by omega) (hBi _ _)) hb ?_
    simp only [form_subst_ex_ne (show (871 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (872 : Nat) ≠ 870 by decide),
      form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide), form_subst_and,
      hardyPrefix_subst 870 (by decide),
      betaAt_subst (show hrQ ≠ 870 by decide), PAKit.Code.pairT_subst, isCNF_subst (x := 870) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 870 by decide,
      show (0 : Nat) ≠ 870 by decide, show (1 : Nat) ≠ 870 by decide, term_subst_of_not_free k 870 _ (termBelow_not_mem hk (by omega))]
    refine exI_below 871 cH _ (hBi _ _) hc ?_
    simp only [form_subst_ex_ne (show (872 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide),
      form_subst_and, hardyPrefix_subst 871 (by decide),
      betaAt_subst (show hrQ ≠ 871 by decide), PAKit.Code.pairT_subst, isCNF_subst (x := 871) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (872 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 871 by decide, show (0 : Nat) ≠ 871 by decide, show (1 : Nat) ≠ 871 by decide,
      term_subst_of_not_free bH 871 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free k 871 _ (termBelow_not_mem hk (by omega))]
    refine andI hHP ?_
    refine exI_below 872 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _))) ha ?_
    simp only [form_subst_ex_ne (show (873 : Nat) ≠ 872 by decide), form_subst_and, betaAt_subst (show hrQ ≠ 872 by decide),
      PAKit.Code.pairT_subst, isCNF_subst (x := 872) (Or.inl (by decide)), Term.subst, ↓reduceIte, show (873 : Nat) ≠ 872 by decide,
      term_subst_of_not_free bH 872 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH 872 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free k 872 _ (termBelow_not_mem hk (by omega))]
    refine exI_below 873 x _ (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _)) hx ?_
    simp only [form_subst_and, betaAt_subst (show hrQ ≠ 873 by decide), PAKit.Code.pairT_subst, isCNF_subst (x := 873) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free bH 873 _ (termBelow_not_mem hb (by omega)), term_subst_of_not_free cH 873 _ (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free k 873 _ (termBelow_not_mem hk (by omega)), term_subst_of_not_free a 873 _ (termBelow_not_mem ha (by omega))]
    exact andI hAt hCa
  refine indOn 700 (P (.var 700)) (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _)) ?_ ?_
  · -- Base k = 0
    rw [hPSub .zero]
    let v0 := pairT (.var 1) (.var 0)
    have hv0B : TermBelow 800 v0 := termBelow_pairT (tbv 1) (tbv 0)
    haveP hInit := beta_init hrQ v0 (termBelow_not_mem hv0B (by omega))
    haveP hLoop : Form.bAll hrI .zero (.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
        (.and (betaAt hrQ v0 (.succ v0) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
        (.and (betaAt hrQ v0 (.succ v0) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
              (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))) :=
      bAllI hrI .zero (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])) (freshInCtx_nil _))
        (botE (negE (ltZeroCtx (.var hrI)) assumeHead))
    exact hPack tb0 hv0B (termBelow_succ hv0B) (tbv 1) (tbv 0) (andI hInit hLoop) hInit assumeHead
  · -- Step k -> succ k
    rw [hPSub (.succ (.var 700))]
    let Δ0 := [P (.var 700), IsCNF (.var 1)]
    have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
      freshInCtx_cons (hPNF (.var 700) z (by simp [Term.vars]; omega) (by omega) (by omega))
        (freshInCtx_cons (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → z ∉ (P (.succ (.var 700))).freeVars := fun z hz =>
      hPNF (.succ (.var 700)) z (by simp [Term.vars]; omega) (by omega) (by omega)
    -- 1. Unpack (b, c) = (10, 11)
    refine exE2_as 870 871 10 11 assumeHead ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (hardyPrefix_boundIn _ _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _)))))
      (by omega) (by omega) (by omega)
      (hFr0 870 (Or.inr (by omega))) (hFr0 871 (Or.inr (by omega))) (hGNF 870 (Or.inr (by omega))) (hGNF 871 (Or.inr (by omega)))
      (hFr0 10 (Or.inl (by omega))) (hFr0 11 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega))) (hGNF 11 (Or.inl (by omega)))
      (not_mem_freeVars_and (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))))))))
      (not_mem_freeVars_and (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])))))))) ?_
    have hS1011 : ((Form.and (HardyPrefix (.var 870) (.var 871) (.var 700) (.var 1) (.var 0))
        (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 870) (.var 871) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872)))))).subst 870 (.var 10)).subst 871 (.var 11) =
        .and (HardyPrefix (.var 10) (.var 11) (.var 700) (.var 1) (.var 0))
        (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))))) := by
      simp only [form_subst_and, form_subst_ex_ne (show (872 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide),
        form_subst_ex_ne (show (872 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide),
        hardyPrefix_subst 870 (by decide), hardyPrefix_subst 871 (by decide),
        betaAt_subst (show hrQ ≠ 870 by decide), betaAt_subst (show hrQ ≠ 871 by decide), PAKit.Code.pairT_subst,
        isCNF_subst (x := 870) (Or.inl (by decide)), isCNF_subst (x := 871) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 870 by decide,
        show (872 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 871 by decide, show (10 : Nat) ≠ 871 by decide,
        show (700 : Nat) ≠ 870 by decide, show (700 : Nat) ≠ 871 by decide, show (0 : Nat) ≠ 870 by decide, show (0 : Nat) ≠ 871 by decide,
        show (1 : Nat) ≠ 870 by decide, show (1 : Nat) ≠ 871 by decide]
    haveP hU1 : Form.and (HardyPrefix (.var 10) (.var 11) (.var 700) (.var 1) (.var 0))
        (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))))) := by rw [← hS1011]; exact assumeHead
    let Δ1 := ((Form.and (HardyPrefix (.var 870) (.var 871) (.var 700) (.var 1) (.var 0))
        (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 870) (.var 871) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872)))))).subst 870 (.var 10)).subst 871 (.var 11) :: Δ0
    have hFr1 : ∀ z, (12 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
      freshInCtx_cons (by
        rw [hS1011]
        refine not_mem_freeVars_and (hardyPrefix_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) ?_
        by_cases h72 : z = 872; · subst h72; exact not_mem_freeVars_ex (Or.inl rfl)
        refine not_mem_freeVars_ex (Or.inr ?_)
        by_cases h73 : z = 873; · subst h73; exact not_mem_freeVars_ex (Or.inl rfl)
        exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; exact ⟨h72, h73⟩)) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; exact h72)))))
        (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- 2. Unpack (a, x) = (12, 13)
    refine exE2_as 872 873 12 13 (andER hU1) ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _)) (by omega) (by omega) (by omega)
      (hFr1 872 (Or.inr (by omega))) (hFr1 873 (Or.inr (by omega))) (hGNF 872 (Or.inr (by omega))) (hGNF 873 (Or.inr (by omega)))
      (hFr1 12 (Or.inl (by omega))) (hFr1 13 (Or.inl (by omega))) (hGNF 12 (Or.inl (by omega))) (hGNF 13 (Or.inl (by omega)))
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])))
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))) ?_
    have hS1213 : ((Form.and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))).subst 872 (.var 12)).subst 873 (.var 13) =
        .and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 12) (.var 13))) (IsCNF (.var 12)) := by
      simp only [form_subst_and, betaAt_subst (show hrQ ≠ 872 by decide), betaAt_subst (show hrQ ≠ 873 by decide), PAKit.Code.pairT_subst,
        isCNF_subst (x := 872) (Or.inl (by decide)), isCNF_subst (x := 873) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (873 : Nat) ≠ 872 by decide, show (10 : Nat) ≠ 872 by decide, show (10 : Nat) ≠ 873 by decide,
        show (11 : Nat) ≠ 872 by decide, show (11 : Nat) ≠ 873 by decide, show (700 : Nat) ≠ 872 by decide, show (700 : Nat) ≠ 873 by decide,
        show (12 : Nat) ≠ 873 by decide]
    haveP hU2 : Form.and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 12) (.var 13))) (IsCNF (.var 12)) := by rw [← hS1213]; exact assumeHead
    let Δ2 := ((Form.and (betaAt hrQ (.var 10) (.var 11) (.var 700) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))).subst 872 (.var 12)).subst 873 (.var 13) :: Δ1
    have hFr2 : ∀ z, (14 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
      freshInCtx_cons (by rw [hS1213]; exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega)) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]; omega)))
        (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- 3. Next Hardy step (a', x') = (14, 15)
    refine exE2_as 800 801 14 15 (hardyStepO_total (tbv 12) (tbv 13) (isCNF_to_raw (tbv 12) (andER hU2))) ⟨by omega, by omega⟩ (by omega)
      (hardyStepO_boundIn _ _ _ _) (by omega) (by omega) (by omega)
      (hFr2 800 (Or.inr (by omega))) (hFr2 801 (Or.inr (by omega))) (hGNF 800 (Or.inr (by omega))) (hGNF 801 (Or.inr (by omega)))
      (hFr2 14 (Or.inl (by omega))) (hFr2 15 (Or.inl (by omega))) (hGNF 14 (Or.inl (by omega))) (hGNF 15 (Or.inl (by omega)))
      (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
    have hS1415 : ((HardyStepO (.var 12) (.var 13) (.var 800) (.var 801)).subst 800 (.var 14)).subst 801 (.var 15) =
        HardyStepO (.var 12) (.var 13) (.var 14) (.var 15) := by
      simp only [hardyStepO_subst (x := 800) (Or.inl (by decide)), hardyStepO_subst (x := 801) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (801 : Nat) ≠ 800 by decide, show (12 : Nat) ≠ 800 by decide, show (12 : Nat) ≠ 801 by decide,
        show (13 : Nat) ≠ 800 by decide, show (13 : Nat) ≠ 801 by decide, show (14 : Nat) ≠ 801 by decide]
    haveP hStep : HardyStepO (.var 12) (.var 13) (.var 14) (.var 15) := by rw [← hS1415]; exact assumeHead
    haveP hCa14 : IsCNF (.var 14) := hardyStepO_isCNF (tbv 12) (tbv 13) (tbv 14) (andER (weakHead hU2)) hStep
    let Δ3 := ((HardyStepO (.var 12) (.var 13) (.var 800) (.var 801)).subst 800 (.var 14)).subst 801 (.var 15) :: Δ2
    have hFr3 : ∀ z, (16 ≤ z ∧ z ≤ 24) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
      freshInCtx_cons (by rw [hS1415]; exact hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
    -- 4. Append (14, 15) at index succ 700 -> (b', c') = (16, 17)
    haveP hApp := beta_append_any 880 881 882 883 hrQ (.var 10) (.var 11) (.succ (.var 700)) (pairT (.var 14) (.var 15))
      (by simp [List.nodup_cons])
      (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [pairT_vars, Term.vars]⟩)
    refine exE2_as 880 881 16 17 hApp ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (allBoundIn_bAll (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_betaAt (by omega) (by omega)))))
        (allBoundIn_betaAt (by omega) (by omega))) (by omega) (by omega) (by omega)
      (hFr3 880 (Or.inr (by omega))) (hFr3 881 (Or.inr (by omega))) (hGNF 880 (Or.inr (by omega))) (hGNF 881 (Or.inr (by omega)))
      (hFr3 16 (Or.inl (by omega))) (hFr3 17 (Or.inl (by omega))) (hGNF 16 (Or.inl (by omega))) (hGNF 17 (Or.inl (by omega)))
      (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])))
      (not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))⟩))
        (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]))) ?_
    have hS1617 : ((Form.and (.bAll 882 (.succ (.var 700)) (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883))
        (betaAt hrQ (.var 880) (.var 881) (.var 882) (.var 883)))))
        (betaAt hrQ (.var 880) (.var 881) (.succ (.var 700)) (pairT (.var 14) (.var 15)))).subst 880 (.var 16)).subst 881 (.var 17) =
        .and (.bAll 882 (.succ (.var 700)) (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883))
        (betaAt hrQ (.var 16) (.var 17) (.var 882) (.var 883)))))
        (betaAt hrQ (.var 16) (.var 17) (.succ (.var 700)) (pairT (.var 14) (.var 15))) := by
      simp only [Form.bAll, form_subst_and, Form.subst, betaAt_subst (show hrQ ≠ 880 by decide), betaAt_subst (show hrQ ≠ 881 by decide), PAKit.Code.pairT_subst, Term.subst, ↓reduceIte,
        show (881 : Nat) ≠ 880 by decide, show (882 : Nat) ≠ 880 by decide, show (882 : Nat) ≠ 881 by decide,
        show (883 : Nat) ≠ 880 by decide, show (883 : Nat) ≠ 881 by decide, show (16 : Nat) ≠ 881 by decide,
        show (10 : Nat) ≠ 880 by decide, show (10 : Nat) ≠ 881 by decide, show (11 : Nat) ≠ 880 by decide, show (11 : Nat) ≠ 881 by decide,
        show (700 : Nat) ≠ 880 by decide, show (700 : Nat) ≠ 881 by decide, show (14 : Nat) ≠ 880 by decide, show (14 : Nat) ≠ 881 by decide,
        show (15 : Nat) ≠ 880 by decide, show (15 : Nat) ≠ 881 by decide]
    haveP hAppU : Form.and (.bAll 882 (.succ (.var 700)) (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883))
        (betaAt hrQ (.var 16) (.var 17) (.var 882) (.var 883)))))
        (betaAt hrQ (.var 16) (.var 17) (.succ (.var 700)) (pairT (.var 14) (.var 15))) := by rw [← hS1617]; exact assumeHead
    let hPres : ∀ {Δ : List Form} {i v : Term}, 883 ∉ i.vars → hrQ ∉ i.vars → hrQ ∉ v.vars →
        Prov Δ (.bAll 882 (.succ (.var 700)) (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883))
          (betaAt hrQ (.var 16) (.var 17) (.var 882) (.var 883))))) →
        Prov Δ (.lt i (.succ (.var 700))) → Prov Δ (betaAt hrQ (.var 10) (.var 11) i v) → Prov Δ (betaAt hrQ (.var 16) (.var 17) i v) := by
      intro Δ i v hi83 hiQ hvQ hAll hLt hAt
      have h1 := bAllE 882 (.succ (.var 700)) i
        (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883)) (betaAt hrQ (.var 16) (.var 17) (.var 882) (.var 883))))
        (by simp [Term.vars])
        (Or.inr ⟨hi83, ⟨betaAt_safe (Or.inr hiQ), betaAt_safe (Or.inr hiQ)⟩⟩) hAll hLt
      simp only [Form.subst, betaAt_subst (show hrQ ≠ 882 by decide), Term.subst, ↓reduceIte,
        show (883 : Nat) ≠ 882 by decide, show (10 : Nat) ≠ 882 by decide, show (11 : Nat) ≠ 882 by decide,
        show (16 : Nat) ≠ 882 by decide, show (17 : Nat) ≠ 882 by decide] at h1
      have h2 := allE 883 v
        (.imp (betaAt hrQ (.var 10) (.var 11) i (.var 883)) (betaAt hrQ (.var 16) (.var 17) i (.var 883)))
        ⟨betaAt_safe (Or.inr hvQ), betaAt_safe (Or.inr hvQ)⟩ h1
      simp only [Form.subst, betaAt_subst (show hrQ ≠ 883 by decide), Term.subst, ↓reduceIte,
        show (10 : Nat) ≠ 883 by decide, show (11 : Nat) ≠ 883 by decide, show (16 : Nat) ≠ 883 by decide, show (17 : Nat) ≠ 883 by decide,
        term_subst_of_not_free i 883 _ hi83] at h2
      exact impE h2 hAt
    haveP hAt0 : betaAt hrQ (.var 16) (.var 17) .zero (pairT (.var 1) (.var 0)) :=
      hPres (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
        (andEL hAppU) (zeroLtSucc _) (andEL (andEL (weakHead (weakHead (weakHead hU1)))))
    let Δ4 := ((Form.and (.bAll 882 (.succ (.var 700)) (.all 883 (.imp (betaAt hrQ (.var 10) (.var 11) (.var 882) (.var 883))
        (betaAt hrQ (.var 880) (.var 881) (.var 882) (.var 883)))))
        (betaAt hrQ (.var 880) (.var 881) (.succ (.var 700)) (pairT (.var 14) (.var 15)))).subst 880 (.var 16)).subst 881 (.var 17) :: Δ3
    have hFr4 : ∀ z, (18 ≤ z ∧ z ≤ 24) ∨ (850 ≤ z ∧ z ≤ 860) → FreshInCtx z Δ4 := fun z hz =>
      freshInCtx_cons (by
        rw [hS1617]
        exact not_mem_freeVars_and (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩))
          (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega)))
        (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega)))
    haveP hLoop : Form.bAll hrI (.succ (.var 700)) (.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
        (.and (betaAt hrQ (.var 16) (.var 17) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
        (.and (betaAt hrQ (.var 16) (.var 17) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
              (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))) := by
      refine bAllI hrI (.succ (.var 700)) (hFr4 hrI (Or.inr (by omega))) ?_
      refine ltSuccE assumeHead ?_ ?_
      · -- Case hrI < 700: transport from HardyPrefix (10, 11)
        haveP hOld := bAllE_self hrI (.var 700) _ (andER (andEL (weakHead (weakHead (weakHead (weakHead (weakHead hU1))))))) assumeHead
        let Δ5 := Form.lt (.var hrI) (.var 700) :: Form.lt (.var hrI) (.succ (.var 700)) :: Δ4
        have hFr5 : ∀ z, (20 ≤ z ∧ z ≤ 23) ∨ (853 ≤ z ∧ z ≤ 856) → FreshInCtx z Δ5 := fun z hz =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
              (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (by omega))))
        have hLNF : ∀ z, (20 ≤ z ∧ z ≤ 23) ∨ (853 ≤ z ∧ z ≤ 856) → z ∉ (Form.ex hrA1 (.ex hrX1 (.ex hrA2 (.ex hrX2
            (.and (betaAt hrQ (.var 16) (.var 17) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
            (.and (betaAt hrQ (.var 16) (.var 17) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
                  (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))))))).freeVars := fun z hz => by
          by_cases h1 : z = hrA1; · subst h1; exact not_mem_freeVars_ex (Or.inl rfl)
          refine not_mem_freeVars_ex (Or.inr ?_)
          by_cases h2 : z = hrX1; · subst h2; exact not_mem_freeVars_ex (Or.inl rfl)
          refine not_mem_freeVars_ex (Or.inr ?_)
          by_cases h3 : z = hrA2; · subst h3; exact not_mem_freeVars_ex (Or.inl rfl)
          refine not_mem_freeVars_ex (Or.inr ?_)
          by_cases h4 : z = hrX2; · subst h4; exact not_mem_freeVars_ex (Or.inl rfl)
          exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
            (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; exact ⟨h1, h2⟩))
            (not_mem_freeVars_and
              (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; exact ⟨h3, h4⟩))
              (hardyStepO_not_free (by simp [Term.vars]; exact h1) (by simp [Term.vars]; exact h2) (by simp [Term.vars]; exact h3) (by simp [Term.vars]; exact h4)))))
        have hBodyNF : ∀ z, 20 ≤ z → z ≤ 23 → z ∉ (Form.and (betaAt hrQ (.var 10) (.var 11) (.var hrI) (pairT (.var hrA1) (.var hrX1)))
            (.and (betaAt hrQ (.var 10) (.var 11) (.succ (.var hrI)) (pairT (.var hrA2) (.var hrX2)))
                  (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).freeVars := fun z h1 h2 =>
          not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
            (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
              (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        refine exE4_as hrA1 hrX1 hrA2 hrX2 20 21 22 23 hOld ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega, by omega⟩
          (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))
          ⟨by omega, by omega, by omega, by omega⟩
          ⟨hFr5 hrA1 (Or.inr (by omega)), hFr5 hrX1 (Or.inr (by omega)), hFr5 hrA2 (Or.inr (by omega)), hFr5 hrX2 (Or.inr (by omega))⟩
          ⟨hLNF hrA1 (Or.inr (by omega)), hLNF hrX1 (Or.inr (by omega)), hLNF hrA2 (Or.inr (by omega)), hLNF hrX2 (Or.inr (by omega))⟩
          ⟨hFr5 20 (Or.inl (by omega)), hFr5 21 (Or.inl (by omega)), hFr5 22 (Or.inl (by omega)), hFr5 23 (Or.inl (by omega))⟩
          ⟨hLNF 20 (Or.inl (by omega)), hLNF 21 (Or.inl (by omega)), hLNF 22 (Or.inl (by omega)), hLNF 23 (Or.inl (by omega))⟩
          ⟨hBodyNF 20 (by omega) (by omega), hBodyNF 21 (by omega) (by omega), hBodyNF 22 (by omega) (by omega), hBodyNF 23 (by omega) (by omega)⟩ ?_
        haveP hUO : Form.and (betaAt hrQ (.var 10) (.var 11) (.var hrI) (pairT (.var 20) (.var 21)))
            (.and (betaAt hrQ (.var 10) (.var 11) (.succ (.var hrI)) (pairT (.var 22) (.var 23)))
                  (HardyStepO (.var 20) (.var 21) (.var 22) (.var 23))) := by
          simpa only [form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by decide), betaAt_subst (show hrQ ≠ hrX1 by decide),
            betaAt_subst (show hrQ ≠ hrA2 by decide), betaAt_subst (show hrQ ≠ hrX2 by decide), PAKit.Code.pairT_subst,
            hardyStepO_subst (x := hrA1) (Or.inl (by decide)), hardyStepO_subst (x := hrX1) (Or.inl (by decide)),
            hardyStepO_subst (x := hrA2) (Or.inl (by decide)), hardyStepO_subst (x := hrX2) (Or.inl (by decide)), Term.subst, ↓reduceIte,
            show (10 : Nat) ≠ hrA1 by decide, show (10 : Nat) ≠ hrX1 by decide, show (10 : Nat) ≠ hrA2 by decide, show (10 : Nat) ≠ hrX2 by decide,
            show (11 : Nat) ≠ hrA1 by decide, show (11 : Nat) ≠ hrX1 by decide, show (11 : Nat) ≠ hrA2 by decide, show (11 : Nat) ≠ hrX2 by decide,
            show hrI ≠ hrA1 by decide, show hrI ≠ hrX1 by decide, show hrI ≠ hrA2 by decide, show hrI ≠ hrX2 by decide,
            show hrX1 ≠ hrA1 by decide, show hrA2 ≠ hrA1 by decide, show hrX2 ≠ hrA1 by decide,
            show hrA2 ≠ hrX1 by decide, show hrX2 ≠ hrX1 by decide, show hrX2 ≠ hrA2 by decide,
            show (20 : Nat) ≠ hrX1 by decide, show (20 : Nat) ≠ hrA2 by decide, show (20 : Nat) ≠ hrX2 by decide,
            show (21 : Nat) ≠ hrA2 by decide, show (21 : Nat) ≠ hrX2 by decide, show (22 : Nat) ≠ hrX2 by decide] using assumeHead
        haveP hNew1 := hPres (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (andEL (weakHead (weakHead (weakHead hAppU)))) (weakHead (weakHead assumeHead)) (andEL hUO)
        haveP hNew2 := hPres (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (andEL (weakHead (weakHead (weakHead hAppU)))) (succLtSucc (weakHead assumeHead)) (andEL (andER hUO))
        exact hardyPrefix_step_pack (tbv 20) (tbv 21) (tbv 22) (tbv 23) ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (tbv 16) (tbv 17) hNew1 hNew2 (andER (andER hUO))
      · -- Case hrI = 700: witness (12, 13, 14, 15)!
        haveP hAtK := hPres (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (andEL (weakHead (weakHead hAppU))) (ltSuccSelf _) (andEL (weakHead (weakHead (weakHead (weakHead hU2)))))
        haveP hAtHrI := beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (eqRefl _) (eqRefl _) (eqSymm assumeHead) (eqRefl _) hAtK
        haveP hAtSHrI := beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
          (eqRefl _) (eqRefl _) (congrSucc (eqSymm assumeHead)) (eqRefl _) (andER (weakHead (weakHead hAppU)))
        exact hardyPrefix_step_pack (tbv 12) (tbv 13) (tbv 14) (tbv 15) ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (tbv 16) (tbv 17) hAtHrI hAtSHrI (weakHead (weakHead (weakHead hStep)))
    exact hPack (termBelow_succ (tbv 700)) (tbv 16) (tbv 17) (tbv 14) (tbv 15) (andI hAt0 hLoop) (andER hAppU) (weakHead hCa14)

/-! ### 5b. Arithmetic Helpers for Base and Step Bounds -/

private theorem oneMulEq {Γ : List Form} (x : Term) : Prov Γ (.eq (.mul (.num 1) x) x) :=
  eqTrans (succMul .zero x) (eqTrans (congrAddL x (zeroMul x)) (zeroAdd x))

private theorem twoMulEq {Γ : List Form} (x : Term) : Prov Γ (.eq (.mul (.num 2) x) (.add x x)) :=
  eqTrans (succMul (.num 1) x) (congrAddL x (oneMulEq x))

private theorem le_twoMul {Γ : List Form} (x : Term) : Prov Γ (.le x (.mul (.num 2) x)) :=
  leRwR x (eqSymm (twoMulEq x)) (leftLeAdd x x)

private theorem arith_base_bounds {Γ : List Form} (n : Term) :
    let L := Term.add (.mul (.num 2) n) (.num 20)
    Prov Γ (.and (.le (.succ (.succ (.succ n))) L)
      (.and (.le (.succ n) L)
      (.and (.le (.num 20) L)
      (.and (.lt (.succ (.succ (.succ n))) (seedTerm n))
        (.eq (seedTerm n) (.succ (.add (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (.num 639)))))))) := by
  intro L
  haveP hEq3 : Form.eq (.succ (.succ (.succ n))) (.add n (.num 3)) :=
    eqSymm (eqTrans (addSucc n (.num 2)) (congrSucc (eqTrans (addSucc n (.num 1)) (congrSucc (eqTrans (addSucc n .zero) (congrSucc (addZero n)))))))
  haveP hEq4 : Form.eq (.succ (.succ (.succ (.succ n)))) (.add n (.num 4)) :=
    eqTrans (congrSucc hEq3) (eqSymm (addSucc n (.num 3)))
  haveP hEq1 : Form.eq (.succ n) (.add n (.num 1)) :=
    eqSymm (eqTrans (addSucc n .zero) (congrSucc (addZero n)))
  haveP h3LeL : Form.le (.succ (.succ (.succ n))) L :=
    leRwL L (eqSymm hEq3) (WormMarkerPA.addLeAdd (le_twoMul n) (numLeOfLe (a := 3) (b := 20) (by omega)))
  haveP h4LeL : Form.le (.succ (.succ (.succ (.succ n)))) L :=
    leRwL L (eqSymm hEq4) (WormMarkerPA.addLeAdd (le_twoMul n) (numLeOfLe (a := 4) (b := 20) (by omega)))
  haveP h1LeL : Form.le (.succ n) L :=
    leRwL L (eqSymm hEq1) (WormMarkerPA.addLeAdd (le_twoMul n) (numLeOfLe (a := 1) (b := 20) (by omega)))
  haveP hLleSeed : Form.le L (seedTerm n) :=
    leRwL (seedTerm n) (oneMulEq L) (mulLeMulR L (numLeOfLe (a := 1) (b := 640) (by omega)))
  haveP hLtSeed : Form.lt (.succ (.succ (.succ n))) (seedTerm n) :=
    ltLeTransCtx (succLtCancel h4LeL) hLleSeed
  haveP hSeedSucc : Form.eq (seedTerm n) (.succ (.add (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (.num 639))) :=
    eqTrans (congrMulR (.num 640) (addSucc (.mul (.num 2) n) (.num 19)))
      (eqTrans (mulSucc (.num 640) (.add (.mul (.num 2) n) (.num 19)))
        (addSucc (.mul (.num 640) (.add (.mul (.num 2) n) (.num 19))) (.num 639)))
  exact andI h3LeL (andI h1LeL (andI (rightLeAdd _ _) (andI hLtSeed hSeedSucc)))

private theorem arith_step_bounds {Γ : List Form} {L x x' na na' : Term}
    (h20 : Prov Γ (.le (.num 20) L)) (hSX : Prov Γ (.le (.succ x) L))
    (hX' : Prov Γ (.le x' (.succ x))) (hNa : Prov Γ (.le na L))
    (hNa' : Prov Γ (.le na' (.mul (.succ x) na))) :
    Prov Γ (.and (.le na' (.mul L L))
      (.and (.le (.succ x') (.mul L L))
      (.and (.le (.num 20) (.mul L L))
        (.le (.mul (.num 640) (.mul L L)) (.succ (.add (.mul (.num 640) L) (.mul (.mul (.num 32) L) (.mul (.num 32) L)))))))) := by
  haveP hNa'L' : Form.le na' (.mul L L) :=
    leTransCtx hNa' (leTransCtx (mulLeMulR na hSX) (mulLeMulL L hNa))
  haveP h1L : Form.le (.num 1) L := leTransCtx (numLeOfLe (a := 1) (b := 20) (by omega)) h20
  haveP h2L : Form.le (.num 2) L := leTransCtx (numLeOfLe (a := 2) (b := 20) (by omega)) h20
  haveP hSL : Form.le (.succ L) (.mul L L) :=
    leTransCtx (leRwR (.succ L) (eqSymm (twoMulEq L))
      (leRwL (L.add L) (eqTrans (addSucc L .zero) (congrSucc (addZero L))) (WormMarkerPA.addLeAdd (leRefl L) h1L)))
      (mulLeMulR L h2L)
  haveP hSX'L' : Form.le (.succ x') (.mul L L) :=
    leTransCtx (succLeSucc (leTransCtx hX' hSX)) hSL
  haveP h20L' : Form.le (.num 20) (.mul L L) :=
    leTransCtx h20 (leTransCtx (leRwL _ (oneMulEq L) (mulLeMulR L h1L)) (leRefl _))
  haveP hSq : Form.eq (.mul (.mul (.num 32) L) (.mul (.num 32) L)) (.mul (.num 1024) (.mul L L)) :=
    eqTrans (mulAssoc (.num 32) L (.mul (.num 32) L))
      (eqTrans (congrMulR (.num 32) (eqTrans (eqSymm (mulAssoc L (.num 32) L)) (eqTrans (congrMulL L (mulComm L (.num 32))) (mulAssoc (.num 32) L L))))
        (eqTrans (eqSymm (mulAssoc (.num 32) (.num 32) (.mul L L))) (congrMulL (.mul L L) (numMulEq 32 32))))
  haveP hCred : Form.le (.mul (.num 640) (.mul L L)) (.succ (.add (.mul (.num 640) L) (.mul (.mul (.num 32) L) (.mul (.num 32) L)))) :=
    leTransCtx (leRwR _ (eqSymm hSq) (mulLeMulR (.mul L L) (numLeOfLe (a := 640) (b := 1024) (by omega))))
      (leTransCtx (rightLeAdd (.mul (.num 640) L) _) (leOfLt (ltSuccSelf _)))
  exact andI hNa'L' (andI hSX'L' (andI h20L' hCred))

/-! ### 5c. Hardy Replay Invariant and Main Proof -/

/-- Canonical outer Hardy prefix assumption (`bH = 6, cH = 7, D = 5, τ = 1, n = 0`). -/
abbrev HP : Form := HardyPrefix (.var 6) (.var 7) (.var 5) (.var 1) (.var 0)

/-- Halting witness within `D = var 5` steps along `(6, 7)`. -/
abbrev Hit : Form := .ex 2 (.and (.le (.var 2) (.var 5)) (.ex hrY (betaAt hrQ (.var 6) (.var 7) (.var 2) (pairT zeroO (.var hrY)))))

theorem hit_not_free {z : Nat} (h5 : z ≠ 5) (h6 : z ≠ 6) (h7 : z ≠ 7) : z ∉ Hit.freeVars := by
  by_cases h2 : z = 2; · subst h2; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega) ?_))
  by_cases hY : z = hrY; · subst hY; exact not_mem_freeVars_ex (Or.inl rfl)
  exact not_mem_freeVars_ex (Or.inr (betaAt_not_free (by simp [Term.vars]; exact h6) (by simp [Term.vars]; exact h7)
    (by simp [Term.vars]; exact h2) (by simp [pairT_vars, Term.vars]; exact hY)))

/-- Matrix of the Hardy replay invariant at step `i`. -/
def InvBody (i a x na L p m : Term) : Form :=
  .and (betaAt hrQ (.var 6) (.var 7) i (pairT a x))
  (.and (IsCNF a)
  (.and (Norm0 a na)
  (.and (.le na L)
  (.and (.le (.succ x) L)
  (.and (.le (.num 20) L)
  (.and (.le i p)
  (.and (.le p (.var 5))
  (.and (CreditAt p (.mul (.num 640) L))
  (.and (MarkerO a (.mul (.num 32) L) (.mul (.num 32) L) m)
        (OrdLtAt p m))))))))))

/-- Existential replay invariant `Inv i` (binders `870..875`). -/
def Inv (i : Term) : Form :=
  .ex 870 (.ex 871 (.ex 872 (.ex 873 (.ex 874 (.ex 875
    (InvBody i (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875)))))))

theorem invBody_boundIn (i a x na L p m : Term) : AllBoundIn 800 906 (InvBody i a x na L p m) :=
  allBoundIn_and (allBoundIn_betaAt (by omega) (by omega))
  (allBoundIn_and (isCNF_boundIn _)
  (allBoundIn_and (norm0_boundIn _ _)
  (allBoundIn_and (allBoundIn_le _ _ _ _)
  (allBoundIn_and (allBoundIn_le _ _ _ _)
  (allBoundIn_and (allBoundIn_le _ _ _ _)
  (allBoundIn_and (allBoundIn_le _ _ _ _)
  (allBoundIn_and (allBoundIn_le _ _ _ _)
  (allBoundIn_and (creditAt_boundIn _ _)
  (allBoundIn_and (markerO_boundIn _ _ _ _) (ordLtAt_boundIn _ _))))))))))

theorem invBody_not_free {z : Nat} {i a x na L p m : Term}
    (hi : z ∉ i.vars) (ha : z ∉ a.vars) (hx : z ∉ x.vars) (hna : z ∉ na.vars)
    (hL : z ∉ L.vars) (hp : z ∉ p.vars) (hm : z ∉ m.vars)
    (h3 : z ≠ 3) (h4 : z ≠ 4) (h5 : z ≠ 5) (h6 : z ≠ 6) (h7 : z ≠ 7) :
    z ∉ (InvBody i a x na L p m).freeVars :=
  not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; exact h6) (by simp [Term.vars]; exact h7) hi (by simp [pairT_vars, ha, hx]))
  (not_mem_freeVars_and (hornDerivable_not_free isCNFBody_valid ha)
  (not_mem_freeVars_and (norm0_not_free ha hna)
  (not_mem_freeVars_and (by intro h; simp [Form.le, Form.freeVars, Term.vars, hna, hL] at h)
  (not_mem_freeVars_and (by intro h; simp [Form.le, Form.freeVars, Term.vars, hx, hL] at h)
  (not_mem_freeVars_and (by intro h; simp [Form.le, Form.freeVars, Term.vars, term_vars_num, hL] at h)
  (not_mem_freeVars_and (by intro h; simp [Form.le, Form.freeVars, Term.vars, hi, hp] at h)
  (not_mem_freeVars_and (by intro h; simp [Form.le, Form.freeVars, Term.vars, hp, h5] at h)
  (not_mem_freeVars_and (creditAt_not_free hp (by simp [Term.vars, term_vars_num, hL]) h3 h4)
  (not_mem_freeVars_and (markerO_not_free ha (by simp [Term.vars, term_vars_num, hL]) (by simp [Term.vars, term_vars_num, hL]) hm)
    (ordLtAt_not_free hp hm h3 h4))))))))))

theorem invBody_subst (v : Nat)
    (hv : (700 ≤ v ∧ v < 800) ∨ (870 ≤ v ∧ v < 900))
    (i a x na L p m s : Term) :
    (InvBody i a x na L p m).subst v s =
      InvBody (i.subst v s) (a.subst v s) (x.subst v s) (na.subst v s) (L.subst v s) (p.subst v s) (m.subst v s) := by
  have hv9 : v < 900 ∨ 906 ≤ v := Or.inl (by omega)
  have h5 : (5 : Nat) ≠ v := by omega
  have h6 : (6 : Nat) ≠ v := by omega
  have h7 : (7 : Nat) ≠ v := by omega
  have hQ : hrQ ≠ v := by omega
  simp only [InvBody, Form.le, form_subst_and, Form.subst, betaAt_subst hQ, PAKit.Code.pairT_subst,
    isCNF_subst (x := v) hv9, norm0_subst _ _ v ⟨hv9, by omega⟩,
    creditAt_subst _ _ v ⟨hv9, by omega, by omega, by omega, by omega⟩,
    markerO_subst _ _ _ _ v ⟨hv9, by omega⟩,
    ordLtAt_subst _ _ v ⟨by omega, by omega, by omega, by omega⟩,
    Term.subst, term_subst_num, h5, h6, h7, ↓reduceIte]

theorem inv_not_free {z : Nat} {i : Term}
    (hi : z ∉ i.vars) (h3 : z ≠ 3) (h4 : z ≠ 4) (h5 : z ≠ 5) (h6 : z ≠ 6) (h7 : z ≠ 7) :
    z ∉ (Inv i).freeVars := by
  by_cases h0 : z = 870; · subst h0; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h1 : z = 871; · subst h1; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h2 : z = 872; · subst h2; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h3' : z = 873; · subst h3'; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h4' : z = 874; · subst h4'; exact not_mem_freeVars_ex (Or.inl rfl)
  refine not_mem_freeVars_ex (Or.inr ?_)
  by_cases h5' : z = 875; · subst h5'; exact not_mem_freeVars_ex (Or.inl rfl)
  exact not_mem_freeVars_ex (Or.inr (invBody_not_free hi (by simp [Term.vars]; exact h0) (by simp [Term.vars]; exact h1)
    (by simp [Term.vars]; exact h2) (by simp [Term.vars]; exact h3') (by simp [Term.vars]; exact h4') (by simp [Term.vars]; exact h5')
    h3 h4 h5 h6 h7))

theorem inv_subst_700 (i s : Term) : (Inv i).subst 700 s = Inv (i.subst 700 s) := by
  simp only [Inv, form_subst_ex_ne (show (870 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (871 : Nat) ≠ 700 by decide),
    form_subst_ex_ne (show (872 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 700 by decide),
    form_subst_ex_ne (show (874 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 700 by decide),
    invBody_subst 700 (by decide),
    Term.subst, show (870 : Nat) ≠ 700 by decide, show (871 : Nat) ≠ 700 by decide, show (872 : Nat) ≠ 700 by decide,
    show (873 : Nat) ≠ 700 by decide, show (874 : Nat) ≠ 700 by decide, show (875 : Nat) ≠ 700 by decide, ↓reduceIte]

theorem inv_intro {Γ : List Form} {i a x na L p m : Term}
    (hi : TermBelow 800 i) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hna : TermBelow 800 na)
    (hL : TermBelow 800 L) (hp : TermBelow 800 p) (hm : TermBelow 800 m)
    (h : Prov Γ (InvBody i a x na L p m)) : Prov Γ (Inv i) := by
  refine exI_below 870 a _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)))))) ha ?_
  simp only [form_subst_ex_ne (show (871 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (872 : Nat) ≠ 870 by decide),
    form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 870 by decide),
    invBody_subst 870 (by decide),
    Term.subst, ↓reduceIte, show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 870 by decide,
    show (874 : Nat) ≠ 870 by decide, show (875 : Nat) ≠ 870 by decide, term_subst_of_not_free i 870 _ (termBelow_not_mem hi (by omega))]
  refine exI_below 871 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _))))) hx ?_
  simp only [form_subst_ex_ne (show (872 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide),
    form_subst_ex_ne (show (874 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 871 by decide),
    invBody_subst 871 (by decide),
    Term.subst, ↓reduceIte, show (872 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 871 by decide, show (874 : Nat) ≠ 871 by decide,
    show (875 : Nat) ≠ 871 by decide, term_subst_of_not_free i 871 _ (termBelow_not_mem hi (by omega)), term_subst_of_not_free a 871 _ (termBelow_not_mem ha (by omega))]
  refine exI_below 872 na _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)))) hna ?_
  simp only [form_subst_ex_ne (show (873 : Nat) ≠ 872 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 872 by decide),
    form_subst_ex_ne (show (875 : Nat) ≠ 872 by decide),
    invBody_subst 872 (by decide),
    Term.subst, ↓reduceIte, show (873 : Nat) ≠ 872 by decide, show (874 : Nat) ≠ 872 by decide, show (875 : Nat) ≠ 872 by decide,
    term_subst_of_not_free i 872 _ (termBelow_not_mem hi (by omega)), term_subst_of_not_free a 872 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 872 _ (termBelow_not_mem hx (by omega))]
  refine exI_below 873 L _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _))) hL ?_
  simp only [form_subst_ex_ne (show (874 : Nat) ≠ 873 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 873 by decide),
    invBody_subst 873 (by decide),
    Term.subst, ↓reduceIte, show (874 : Nat) ≠ 873 by decide, show (875 : Nat) ≠ 873 by decide,
    term_subst_of_not_free i 873 _ (termBelow_not_mem hi (by omega)), term_subst_of_not_free a 873 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 873 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free na 873 _ (termBelow_not_mem hna (by omega))]
  refine exI_below 874 p _ (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)) hp ?_
  simp only [form_subst_ex_ne (show (875 : Nat) ≠ 874 by decide),
    invBody_subst 874 (by decide),
    Term.subst, ↓reduceIte, show (875 : Nat) ≠ 874 by decide,
    term_subst_of_not_free i 874 _ (termBelow_not_mem hi (by omega)), term_subst_of_not_free a 874 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 874 _ (termBelow_not_mem hx (by omega)), term_subst_of_not_free na 874 _ (termBelow_not_mem hna (by omega)),
    term_subst_of_not_free L 874 _ (termBelow_not_mem hL (by omega))]
  refine exI_below 875 m _ (invBody_boundIn _ _ _ _ _ _ _) hm ?_
  simp only [invBody_subst 875 (by decide),
    Term.subst, ↓reduceIte, term_subst_of_not_free i 875 _ (termBelow_not_mem hi (by omega)),
    term_subst_of_not_free a 875 _ (termBelow_not_mem ha (by omega)), term_subst_of_not_free x 875 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free na 875 _ (termBelow_not_mem hna (by omega)), term_subst_of_not_free L 875 _ (termBelow_not_mem hL (by omega)),
    term_subst_of_not_free p 875 _ (termBelow_not_mem hp (by omega))]
  exact h

/-- Base case `i = 0` of the Hardy replay invariant. -/
private theorem hardy_base_inv :
    Prov [HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB] (Inv .zero) := by
  let Δ0 := [HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB]
  have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
    freshInCtx_cons (hardyPrefix_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
    (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _)))
  have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 12) ∨ 800 ≤ z → z ∉ (Inv .zero).freeVars := fun z hz =>
    inv_not_free (by simp [Term.vars]) (by omega) (by omega) (by omega) (by omega) (by omega)
  let L0 := Term.add (.mul (.num 2) (.var 0)) (.num 20)
  have hL0B : TermBelow 800 L0 := termBelow_add (termBelow_mul (termBelow_num 800 2) (tbv 0)) (termBelow_num 800 20)
  let S0 := Term.mul (.num 32) L0
  have hS0B : TermBelow 800 S0 := termBelow_mul (termBelow_num 800 32) hL0B
  have hS0NF : ∀ z, 10 ≤ z → z ∉ S0.vars := fun z hz => termBelow_not_mem (termBelow_mul (termBelow_num 10 32) (termBelow_add (termBelow_mul (termBelow_num 10 2) (termBelow_var (by omega))) (termBelow_num 10 20))) hz
  haveP hC1 : IsCNF (.var 1) := tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) (tbv 1) (weakHead assumeHead)
  -- 1. Marker m = var 10 for MarkerO (var 1) S0 S0 10
  refine exE_as 845 10 (markerO_total (tbv 1) hS0B hS0B (isCNF_to_raw (tbv 1) hC1)) (markerO_boundIn _ _ _ _) (by decide)
    (hFr0 845 (Or.inr (by omega))) (hGNF 845 (Or.inr (by omega))) (hFr0 10 (Or.inl (by omega))) (hGNF 10 (Or.inl (by omega)))
    (markerO_not_free (by simp [Term.vars]) (hS0NF 10 (by omega)) (hS0NF 10 (by omega)) (by simp [Term.vars])) ?_
  have hS10 : (MarkerO (.var 1) S0 S0 (.var 845)).subst 845 (.var 10) = MarkerO (.var 1) S0 S0 (.var 10) := by
    simp only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ 845 by decide, term_subst_of_not_free S0 845 _ (hS0NF 845 (by omega))]
  haveP hM10 : MarkerO (.var 1) S0 S0 (.var 10) := by rw [← hS10]; exact assumeHead
  let Δ1 := (MarkerO (.var 1) S0 S0 (.var 845)).subst 845 (.var 10) :: Δ0
  have hFr1 : ∀ z, z = 11 ∨ z = 820 → FreshInCtx z Δ1 := fun z hz =>
    freshInCtx_cons (by rw [hS10]; exact markerO_not_free (by simp [Term.vars]; omega) (hS0NF z (by omega)) (hS0NF z (by omega)) (by simp [Term.vars]; omega))
      (hFr0 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
  haveP hCM10 : IsCNF (.var 10) := markerO_isCNF (tbv 1) hS0B hS0B (tbv 10) (weakHead hC1) hM10
  -- 2. RawCanonWorm of m = var 10 -> M = var 11
  refine exE_as 820 11 (rawCanonWorm_total (tbv 10) (isCNF_to_raw (tbv 10) hCM10)) (rawCanonWorm_boundIn _ _) (by decide)
    (hFr1 820 (Or.inr rfl)) (hGNF 820 (Or.inr (by omega))) (hFr1 11 (Or.inl rfl)) (hGNF 11 (Or.inl (by omega)))
    (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
  haveP hR11 : RawCanonWorm (.var 10) (.var 11) := by
    simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (10 : Nat) ≠ 820 by decide] using assumeHead
  -- 3. Assemble Norm0, OrdLtAt 0 10, and InvBody!
  haveP hBnd := arith_base_bounds (.var 0)
  haveP hRW1 : RawCanonWorm (.var 1) (consT (.succ (.succ (.var 0))) .zero) :=
    rawCanonWorm_tau_succ (termBelow_succ (termBelow_succ (tbv 0))) (tbv 1) (weakHead (weakHead (weakHead assumeHead)))
  haveP hSS1 : SumSizeJ (consT (.succ (.succ (.var 0))) .zero) .zero (.succ (.succ (.succ (.var 0)))) :=
    sumSizeJ_congr (to900 (termBelow_consT (termBelow_succ (termBelow_succ (tbv 0))) tb0)) (to900 tb0)
      (to900 (termBelow_add (termBelow_succ (termBelow_add (termBelow_succ (termBelow_succ (tbv 0))) tb0)) tb0))
      (to900 (termBelow_consT (termBelow_succ (termBelow_succ (tbv 0))) tb0)) (to900 tb0)
      (to900 (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))))
      (eqRefl _) (eqRefl _) (eqTrans (addZero _) (congrSucc (addZero _)))
      (sumSizeJ_cons (termBelow_succ (termBelow_succ (tbv 0))) tb0 tb0 tb0 (sumSizeJ_nil tb0))
  haveP hNorm1 : Norm0 (.var 1) (.succ (.succ (.succ (.var 0)))) :=
    norm0_intro (tbv 1) (termBelow_consT (termBelow_succ (termBelow_succ (tbv 0))) tb0) (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) hRW1 hSS1
  -- OrdLtAt 0 10 via tower TauO (n+4) (omegaPowO 1)
  let b4 := omegaPowO (.var 1)
  have hb4B : TermBelow 800 b4 := termBelow_omegaPowO (tbv 1)
  haveP hTb4 : TauO (.succ (.succ (.succ (.succ (.var 0))))) b4 :=
    tauO_succ (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) (tbv 1) (weakHead (weakHead (weakHead assumeHead)))
  haveP hLtB4 : LtO (.var 10) b4 :=
    markerO_tower (tbv 0) (tbv 1) hb4B hS0B hS0B (tbv 10) (weakHead (weakHead (weakHead assumeHead))) hTb4 (weakHead hM10)
  haveP hRb4 : RawCanonWorm b4 (consT (.succ (.succ (.succ (.var 0)))) .zero) :=
    rawCanonWorm_tau_succ (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) hb4B hTb4
  haveP hLtW1 : WormLtLex (.var 11) (consT (.succ (.succ (.succ (.var 0)))) .zero) :=
    rawCanonWorm_mono (tbv 10) hb4B (tbv 11) (termBelow_consT (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) tb0)
      (weakHead hCM10) (tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0))))) hb4B hTb4) hLtB4 hR11 hRb4
  haveP hLtW2 : WormLtLex (consT (.succ (.succ (.succ (.var 0)))) .zero) (consT (seedTerm (.var 0)) .zero) :=
    wormLtLex_cons_lt (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) tb0 (termBelow_seedTerm (tbv 0)) tb0 (andEL (andER (andER (andER hBnd))))
  haveP hLtW : WormLtLex (.var 11) (consT (seedTerm (.var 0)) .zero) :=
    wormLtLex_trans (tbv 11) (termBelow_consT (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) tb0)
      (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0)
      (rawCanonWorm_isWord (tbv 10) (tbv 11) (isCNF_to_raw (tbv 10) (weakHead hCM10)) hR11)
      (isWord_cons (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) tb0 isWord_nil)
      (isWord_cons (termBelow_seedTerm (tbv 0)) tb0 isWord_nil) hLtW1 hLtW2
  let Spred := Term.add (.mul (.num 640) (.add (.mul (.num 2) (.var 0)) (.num 19))) (.num 639)
  have hSpredB : TermBelow 800 Spred :=
    termBelow_add (termBelow_mul (termBelow_num 800 640) (termBelow_add (termBelow_mul (termBelow_num 800 2) (tbv 0)) (termBelow_num 800 19))) (termBelow_num 800 639)
  haveP hEqSeedW : Form.eq (consT (.succ Spred) .zero) (consT (seedTerm (.var 0)) .zero) :=
    pair_congr (congrSucc (eqSymm (andER (andER (andER (andER hBnd)))))) (eqRefl _)
  haveP hStrip0 : StripOf (consT (seedTerm (.var 0)) .zero) (consT (seedTerm (.var 0)) .zero) :=
    stripOf_congr (termBelow_consT (termBelow_succ hSpredB) tb0) (termBelow_consT (termBelow_succ hSpredB) tb0)
      (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0) (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0)
      hEqSeedW hEqSeedW (stripOf_singleton_succ hSpredB)
  haveP hOrd0 : OrdLtAt .zero (.var 10) :=
    ordLtAt_intro tb0 (tbv 10) (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0) (termBelow_consT (termBelow_seedTerm (tbv 0)) tb0) (tbv 11)
      (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))) hStrip0 hR11 hLtW
  haveP hCred0 : CreditAt .zero (.mul (.num 640) L0) :=
    creditAt_zero (weakHead (weakHead (weakHead (weakHead assumeHead))))
  exact inv_intro tb0 (tbv 1) (tbv 0) (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) hL0B tb0 (tbv 10)
    (andI (andEL (weakHead (weakHead assumeHead)))
    (andI (weakHead (weakHead hC1))
    (andI hNorm1
    (andI (andEL hBnd)
    (andI (andEL (andER hBnd))
    (andI (andEL (andER (andER hBnd)))
    (andI (leRefl .zero)
    (andI (zeroLe (.var 5))
    (andI hCred0 (andI (weakHead hM10) hOrd0))))))))))

/-- Induction step `i -> succ i` of the Hardy replay invariant under `¬ Hit`. -/
private theorem hardy_step_inv :
    Prov [.le (.succ (.var 700)) (.var 5), Inv (.var 700), .neg Hit, HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB]
      (Inv (.succ (.var 700))) := by
  let Δ0 := [Form.le (.succ (.var 700)) (.var 5), Inv (.var 700), .neg Hit, HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB]
  have hFr0 : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ0 := fun z hz =>
    freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
    (freshInCtx_cons (inv_not_free (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (freshInCtx_cons (hit_not_free (by omega) (by omega) (by omega))
    (freshInCtx_cons (hardyPrefix_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
    (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
    (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _))))))
  have hGNF : ∀ z, (10 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → z ∉ (Inv (.succ (.var 700))).freeVars := fun z hz =>
    inv_not_free (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- 1. Unpack Inv (var 700) into (a,x,na) = (10,11,12) and (L,p,m) = (13,14,15)
  have hB3 : AllBoundIn 800 906 (.ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))) :=
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)))
  have hNF3 : ∀ z, 10 ≤ z → z ≤ 12 → z ∉ (Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).freeVars := fun z h1 h2 =>
    not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
      (invBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))))
  refine exE3_as 870 871 872 10 11 12 (weakHead assumeHead) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB3 ⟨by omega, by omega, by omega⟩
    ⟨hFr0 870 (Or.inr (by omega)), hFr0 871 (Or.inr (by omega)), hFr0 872 (Or.inr (by omega))⟩
    ⟨hGNF 870 (Or.inr (by omega)), hGNF 871 (Or.inr (by omega)), hGNF 872 (Or.inr (by omega))⟩
    ⟨hFr0 10 (Or.inl (by omega)), hFr0 11 (Or.inl (by omega)), hFr0 12 (Or.inl (by omega))⟩
    ⟨hGNF 10 (Or.inl (by omega)), hGNF 11 (Or.inl (by omega)), hGNF 12 (Or.inl (by omega))⟩
    ⟨hNF3 10 (by omega) (by omega), hNF3 11 (by omega) (by omega), hNF3 12 (by omega) (by omega)⟩ ?_
  have hS10 : (((Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).subst 870 (.var 10)).subst 871 (.var 11)).subst 872 (.var 12) =
      .ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)))) := by
    simp only [form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 870 by decide),
      form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 871 by decide),
      form_subst_ex_ne (show (873 : Nat) ≠ 872 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 872 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 872 by decide),
      invBody_subst 870 (by decide),
      invBody_subst 871 (by decide),
      invBody_subst 872 (by decide),
      Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 870 by decide, show (700 : Nat) ≠ 871 by decide, show (700 : Nat) ≠ 872 by decide,
      show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 871 by decide,
      show (873 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 872 by decide,
      show (874 : Nat) ≠ 870 by decide, show (874 : Nat) ≠ 871 by decide, show (874 : Nat) ≠ 872 by decide,
      show (875 : Nat) ≠ 870 by decide, show (875 : Nat) ≠ 871 by decide, show (875 : Nat) ≠ 872 by decide,
      show (10 : Nat) ≠ 871 by decide, show (10 : Nat) ≠ 872 by decide, show (11 : Nat) ≠ 872 by decide]
  haveP hEx2 : Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)))) := by rw [← hS10]; exact assumeHead
  let Δ1 := (((Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 700) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).subst 870 (.var 10)).subst 871 (.var 11)).subst 872 (.var 12) :: Δ0
  have hFr1 : ∀ z, (13 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ1 := fun z hz =>
    freshInCtx_cons (by
      rw [hS10]
      by_cases h3 : z = 873; · subst h3; exact not_mem_freeVars_ex (Or.inl rfl)
      refine not_mem_freeVars_ex (Or.inr ?_)
      by_cases h4 : z = 874; · subst h4; exact not_mem_freeVars_ex (Or.inl rfl)
      refine not_mem_freeVars_ex (Or.inr ?_)
      by_cases h5 : z = 875; · subst h5; exact not_mem_freeVars_ex (Or.inl rfl)
      exact not_mem_freeVars_ex (Or.inr (invBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; exact h3) (by simp [Term.vars]; exact h4) (by simp [Term.vars]; exact h5)
        (by omega) (by omega) (by omega) (by omega) (by omega))))
      (hFr0 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  refine exE3_as 873 874 875 13 14 15 hEx2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (invBody_boundIn _ _ _ _ _ _ _) ⟨by omega, by omega, by omega⟩
    ⟨hFr1 873 (Or.inr (by omega)), hFr1 874 (Or.inr (by omega)), hFr1 875 (Or.inr (by omega))⟩
    ⟨hGNF 873 (Or.inr (by omega)), hGNF 874 (Or.inr (by omega)), hGNF 875 (Or.inr (by omega))⟩
    ⟨hFr1 13 (Or.inl (by omega)), hFr1 14 (Or.inl (by omega)), hFr1 15 (Or.inl (by omega))⟩
    ⟨hGNF 13 (Or.inl (by omega)), hGNF 14 (Or.inl (by omega)), hGNF 15 (Or.inl (by omega))⟩
    ⟨invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide),
     invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide),
     invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide)⟩ ?_
  have hS13 : (((InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)).subst 873 (.var 13)).subst 874 (.var 14)).subst 875 (.var 15) =
      InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) := by
    simp only [invBody_subst 873 (by decide),
      invBody_subst 874 (by decide),
      invBody_subst 875 (by decide),
      Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ 873 by decide, show (700 : Nat) ≠ 874 by decide, show (700 : Nat) ≠ 875 by decide,
      show (10 : Nat) ≠ 873 by decide, show (10 : Nat) ≠ 874 by decide, show (10 : Nat) ≠ 875 by decide,
      show (11 : Nat) ≠ 873 by decide, show (11 : Nat) ≠ 874 by decide, show (11 : Nat) ≠ 875 by decide,
      show (12 : Nat) ≠ 873 by decide, show (12 : Nat) ≠ 874 by decide, show (12 : Nat) ≠ 875 by decide,
      show (13 : Nat) ≠ 874 by decide, show (13 : Nat) ≠ 875 by decide, show (14 : Nat) ≠ 875 by decide,
      show (874 : Nat) ≠ 873 by decide, show (875 : Nat) ≠ 873 by decide, show (875 : Nat) ≠ 874 by decide]
  haveP hInv : InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) := by rw [← hS13]; exact assumeHead
  let Δ2 := (((InvBody (.var 700) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)).subst 873 (.var 13)).subst 874 (.var 14)).subst 875 (.var 15) :: Δ1
  have hFr2 : ∀ z, (16 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ2 := fun z hz =>
    freshInCtx_cons (by
      rw [hS13]
      exact invBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (hFr1 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  -- Convenient accessors into Δ2
  haveP hSuccLeD : Form.le (.succ (.var 700)) (.var 5) := weakHead (weakHead assumeHead)
  haveP hLtD : Form.lt (.var 700) (.var 5) := ltLeTransCtx (ltSuccSelf _) hSuccLeD
  haveP hLeD : Form.le (.var 700) (.var 5) := leOfLt hLtD
  haveP hNotHit : Form.neg Hit := weakHead (weakHead (weakHead (weakHead assumeHead)))
  haveP hHP : HP := weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
  haveP hWB : WB := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
  -- a = 10 is nonzero (otherwise Hit holds!)
  haveP hNe0 : Form.neg (.eq (.var 10) zeroO) := negI (negE (weakHead hNotHit) (by
    haveP hAt0 := beta_congr hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
      (eqRefl _) (eqRefl _) (eqRefl _) (pair_congr assumeHead (eqRefl _)) (andEL (weakHead hInv))
    refine exI_below 2 (.var 700) _ (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_betaAt (by omega) (by omega)))) (tbv 700) ?_
    simp only [Form.le, form_subst_and, form_subst_ex_ne (show hrY ≠ 2 by decide), Form.subst, betaAt_subst (show hrQ ≠ 2 by decide), PAKit.Code.pairT_subst,
      Term.subst, ↓reduceIte, show (5 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 2 by decide, show hrY ≠ 2 by decide]
    refine andI (weakHead hLeD) (exI_below hrY (.var 11) _ (allBoundIn_betaAt (by omega) (by omega)) (tbv 11) ?_)
    simp only [betaAt_subst (show hrQ ≠ hrY by decide), PAKit.Code.pairT_subst, Term.subst, ↓reduceIte,
      show (6 : Nat) ≠ hrY by decide, show (7 : Nat) ≠ hrY by decide, show (700 : Nat) ≠ hrY by decide]
    exact hAt0))
  -- 2. Unpack HP at i = 700 < D into (a1, x1, a', x') = (16, 17, 18, 19)
  haveP hHPi := bAllE hrI (.var 5) (.var 700) _ (by simp [Term.vars])
    (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _))))))) (tbv 700))
    (andER hHP) hLtD
  simp only [form_subst_ex_ne (show hrA1 ≠ hrI by decide), form_subst_ex_ne (show hrX1 ≠ hrI by decide),
    form_subst_ex_ne (show hrA2 ≠ hrI by decide), form_subst_ex_ne (show hrX2 ≠ hrI by decide),
    form_subst_and, betaAt_subst (show hrQ ≠ hrI by decide), PAKit.Code.pairT_subst, hardyStepO_subst (x := hrI) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    show (6 : Nat) ≠ hrI by decide, show (7 : Nat) ≠ hrI by decide, show hrA1 ≠ hrI by decide, show hrX1 ≠ hrI by decide,
    show hrA2 ≠ hrI by decide, show hrX2 ≠ hrI by decide] at hHPi
  have hBodyNF : ∀ z, 16 ≤ z → z ≤ 19 → z ∉ (Form.and (betaAt hrQ (.var 6) (.var 7) (.var 700) (pairT (.var hrA1) (.var hrX1)))
      (.and (betaAt hrQ (.var 6) (.var 7) (.succ (.var 700)) (pairT (.var hrA2) (.var hrX2)))
            (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).freeVars := fun z h1 h2 =>
    not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
      (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
        (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  refine exE4_as hrA1 hrX1 hrA2 hrX2 16 17 18 19 hHPi ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (hardyStepO_boundIn _ _ _ _)))
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨hFr2 hrA1 (Or.inr (by omega)), hFr2 hrX1 (Or.inr (by omega)), hFr2 hrA2 (Or.inr (by omega)), hFr2 hrX2 (Or.inr (by omega))⟩
    ⟨hGNF hrA1 (Or.inr (by omega)), hGNF hrX1 (Or.inr (by omega)), hGNF hrA2 (Or.inr (by omega)), hGNF hrX2 (Or.inr (by omega))⟩
    ⟨hFr2 16 (Or.inl (by omega)), hFr2 17 (Or.inl (by omega)), hFr2 18 (Or.inl (by omega)), hFr2 19 (Or.inl (by omega))⟩
    ⟨hGNF 16 (Or.inl (by omega)), hGNF 17 (Or.inl (by omega)), hGNF 18 (Or.inl (by omega)), hGNF 19 (Or.inl (by omega))⟩
    ⟨hBodyNF 16 (by omega) (by omega), hBodyNF 17 (by omega) (by omega), hBodyNF 18 (by omega) (by omega), hBodyNF 19 (by omega) (by omega)⟩ ?_
  have hS16 : ((((Form.and (betaAt hrQ (.var 6) (.var 7) (.var 700) (pairT (.var hrA1) (.var hrX1)))
      (.and (betaAt hrQ (.var 6) (.var 7) (.succ (.var 700)) (pairT (.var hrA2) (.var hrX2)))
            (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).subst hrA1 (.var 16)).subst hrX1 (.var 17)).subst hrA2 (.var 18)).subst hrX2 (.var 19) =
      .and (betaAt hrQ (.var 6) (.var 7) (.var 700) (pairT (.var 16) (.var 17)))
      (.and (betaAt hrQ (.var 6) (.var 7) (.succ (.var 700)) (pairT (.var 18) (.var 19)))
            (HardyStepO (.var 16) (.var 17) (.var 18) (.var 19))) := by
    simp only [form_subst_and, betaAt_subst (show hrQ ≠ hrA1 by decide), betaAt_subst (show hrQ ≠ hrX1 by decide),
      betaAt_subst (show hrQ ≠ hrA2 by decide), betaAt_subst (show hrQ ≠ hrX2 by decide), PAKit.Code.pairT_subst,
      hardyStepO_subst (x := hrA1) (Or.inl (by decide)), hardyStepO_subst (x := hrX1) (Or.inl (by decide)),
      hardyStepO_subst (x := hrA2) (Or.inl (by decide)), hardyStepO_subst (x := hrX2) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (6 : Nat) ≠ hrA1 by decide, show (6 : Nat) ≠ hrX1 by decide, show (6 : Nat) ≠ hrA2 by decide, show (6 : Nat) ≠ hrX2 by decide,
      show (7 : Nat) ≠ hrA1 by decide, show (7 : Nat) ≠ hrX1 by decide, show (7 : Nat) ≠ hrA2 by decide, show (7 : Nat) ≠ hrX2 by decide,
      show (700 : Nat) ≠ hrA1 by decide, show (700 : Nat) ≠ hrX1 by decide, show (700 : Nat) ≠ hrA2 by decide, show (700 : Nat) ≠ hrX2 by decide,
      show hrX1 ≠ hrA1 by decide, show hrA2 ≠ hrA1 by decide, show hrX2 ≠ hrA1 by decide,
      show hrA2 ≠ hrX1 by decide, show hrX2 ≠ hrX1 by decide, show hrX2 ≠ hrA2 by decide,
      show (16 : Nat) ≠ hrX1 by decide, show (16 : Nat) ≠ hrA2 by decide, show (16 : Nat) ≠ hrX2 by decide,
      show (17 : Nat) ≠ hrA2 by decide, show (17 : Nat) ≠ hrX2 by decide, show (18 : Nat) ≠ hrX2 by decide]
  haveP hHSU : Form.and (betaAt hrQ (.var 6) (.var 7) (.var 700) (pairT (.var 16) (.var 17)))
      (.and (betaAt hrQ (.var 6) (.var 7) (.succ (.var 700)) (pairT (.var 18) (.var 19)))
            (HardyStepO (.var 16) (.var 17) (.var 18) (.var 19))) := by rw [← hS16]; exact assumeHead
  let Δ3 := ((((Form.and (betaAt hrQ (.var 6) (.var 7) (.var 700) (pairT (.var hrA1) (.var hrX1)))
      (.and (betaAt hrQ (.var 6) (.var 7) (.succ (.var 700)) (pairT (.var hrA2) (.var hrX2)))
            (HardyStepO (.var hrA1) (.var hrX1) (.var hrA2) (.var hrX2)))).subst hrA1 (.var 16)).subst hrX1 (.var 17)).subst hrA2 (.var 18)).subst hrX2 (.var 19) :: Δ2
  have hFr3 : ∀ z, (20 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ3 := fun z hz =>
    freshInCtx_cons (by
      rw [hS16]
      exact not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
        (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [pairT_vars, Term.vars]; omega))
          (hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
      (hFr2 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  -- Identify (16, 17) = (10, 11) and extract FundO, IsCNF a', LtO a' a, x' ≤ succ x
  haveP hPairEq := pair_inj (beta_unique hrQ hrQ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars]) (andEL hHSU) (andEL (weakHead hInv)))
  haveP hHStep : HardyStepO (.var 10) (.var 11) (.var 18) (.var 19) :=
    hardyStepO_congr (tbv 16) (tbv 17) (tbv 18) (tbv 19) (tbv 10) (tbv 11) (tbv 18) (tbv 19)
      (andEL hPairEq) (andER hPairEq) (eqRefl _) (eqRefl _) (andER (andER hHSU))
  haveP hInv3 := weakHead hInv
  haveP hFundProps := fundO_props (tbv 10) (tbv 11) (tbv 18) (andEL (andER hInv3)) (weakHead hNe0) (andEL hHStep)
  haveP hX'Le : Form.le (.var 19) (.succ (.var 11)) :=
    orE (andER hHStep)
      (leRwL _ (eqSymm (andER assumeHead)) (leRefl _))
      (leRwL _ (eqSymm (andER assumeHead)) (leOfLt (ltSuccSelf _)))
  -- 3. Run battle_grid at d = 32 * L -> (p1, m1) = (20, 21)
  let S := Term.mul (.num 32) (.var 13)
  have hSB : TermBelow 800 S := termBelow_mul (termBelow_num 800 32) (tbv 13)
  let sz0 := Term.mul (.num 640) (.var 13)
  have hsz0B : TermBelow 800 sz0 := termBelow_mul (termBelow_num 800 640) (tbv 13)
  haveP hGrid := battle_grid (tbv 10) (tbv 12) (tbv 13) hSB (tbv 14) hsz0B (tbv 15)
    (weakHead hWB) (andEL (andER hInv3)) (weakHead hNe0) (andEL (andER (andER hInv3)))
    (andEL (andER (andER (andER hInv3)))) (leRefl S)
    (andEL (andER (andER (andER (andER (andER (andER (andER hInv3))))))))
    (andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER hInv3))))))))))
    (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hInv3))))))))))
    (andEL (andER (andER (andER (andER (andER (andER (andER (andER hInv3)))))))))
    (leRefl sz0)
  refine exE2_as 847 846 20 21 hGrid ⟨by omega, by omega⟩ (by omega)
    (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (allBoundIn_le _ _ _ _) (allBoundIn_and (markerO_boundIn _ _ _ _) (allBoundIn_and (ordLtAt_boundIn _ _) (creditAt_boundIn _ _)))))
    (by omega) (by omega) (by omega)
    (hFr3 847 (Or.inr (by omega))) (hFr3 846 (Or.inr (by omega))) (hGNF 847 (Or.inr (by omega))) (hGNF 846 (Or.inr (by omega)))
    (hFr3 20 (Or.inl (by omega))) (hFr3 21 (Or.inl (by omega))) (hGNF 20 (Or.inl (by omega))) (hGNF 21 (Or.inl (by omega)))
    (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm)
      (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
      (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, term_vars_num]) (by simp [Term.vars]))
      (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))
        (creditAt_not_free (by simp [Term.vars]) (by simp [sz0, S, Term.vars, term_vars_num]) (by decide) (by decide))))))
    (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm)
      (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
      (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars, term_vars_num]) (by simp [Term.vars]))
      (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide))
        (creditAt_not_free (by simp [Term.vars]) (by simp [sz0, S, Term.vars, term_vars_num]) (by decide) (by decide)))))) ?_
  have hS20 : ((Form.and (.le (.add (.var 14) (.mul S S)) (.var 847)) (.and (.le (.var 847) (.var 5))
      (.and (MarkerO (.var 10) .zero S (.var 846)) (.and (OrdLtAt (.var 847) (.var 846)) (CreditAt (.var 847) (.add sz0 (.mul S S))))))).subst 847 (.var 20)).subst 846 (.var 21) =
      .and (.le (.add (.var 14) (.mul S S)) (.var 20)) (.and (.le (.var 20) (.var 5))
      (.and (MarkerO (.var 10) .zero S (.var 21)) (.and (OrdLtAt (.var 20) (.var 21)) (CreditAt (.var 20) (.add sz0 (.mul S S)))))) := by
    simp only [Form.le, form_subst_and, Form.subst, markerO_subst _ _ _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
      markerO_subst _ _ _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide)⟩,
      ordLtAt_subst _ _ 847 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
      ordLtAt_subst _ _ 846 ⟨Or.inr (Or.inl (by decide)), by decide, by decide, by decide⟩,
      creditAt_subst _ _ 847 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
      creditAt_subst _ _ 846 ⟨Or.inl (by decide), Or.inr (by decide), by decide, by decide, by decide⟩,
      S, sz0, Term.subst, term_subst_num, ↓reduceIte,
      show (846 : Nat) ≠ 847 by decide, show (20 : Nat) ≠ 846 by decide, show (5 : Nat) ≠ 847 by decide, show (5 : Nat) ≠ 846 by decide,
      show (10 : Nat) ≠ 847 by decide, show (10 : Nat) ≠ 846 by decide, show (13 : Nat) ≠ 847 by decide, show (13 : Nat) ≠ 846 by decide,
      show (14 : Nat) ≠ 847 by decide, show (14 : Nat) ≠ 846 by decide]
  haveP hGU : Form.and (.le (.add (.var 14) (.mul S S)) (.var 20)) (.and (.le (.var 20) (.var 5))
      (.and (MarkerO (.var 10) .zero S (.var 21)) (.and (OrdLtAt (.var 20) (.var 21)) (CreditAt (.var 20) (.add sz0 (.mul S S)))))) := by rw [← hS20]; exact assumeHead
  let Δ4 := ((Form.and (.le (.add (.var 14) (.mul S S)) (.var 847)) (.and (.le (.var 847) (.var 5))
      (.and (MarkerO (.var 10) .zero S (.var 846)) (.and (OrdLtAt (.var 847) (.var 846)) (CreditAt (.var 847) (.add sz0 (.mul S S))))))).subst 847 (.var 20)).subst 846 (.var 21) :: Δ3
  have hFr4 : ∀ z, (22 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ4 := fun z hz =>
    freshInCtx_cons (by
      rw [hS20]
      exact not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, S, Term.vars, term_vars_num] at hm; omega)
        (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega)
        (not_mem_freeVars_and (markerO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [S, Term.vars, term_vars_num]; omega) (by simp [Term.vars]; omega))
        (not_mem_freeVars_and (ordLtAt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega))
          (creditAt_not_free (by simp [Term.vars]; omega) (by simp [sz0, S, Term.vars, term_vars_num]; omega) (by omega) (by omega))))))
      (hFr3 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  -- 4. One marker_battle_step at (20, 21) -> succ 20 ≤ 5, OrdLeAt (succ 20) 21, CreditAt (succ 20) (succ (sz0 + S*S))
  haveP hDropBnd := leTransCtx (norm_grid_le (andEL (andER (andER (andER (weakHead hInv3))))) (zeroLe S) (leRefl S)) (leftLeAdd sz0 (.mul S S))
  haveP hDrop := marker_battle_step (tbv 10) (tbv 12) tb0 hSB (tbv 20) (termBelow_add hsz0B (termBelow_mul hSB hSB)) (tbv 21)
    (weakHead (weakHead hWB)) (andEL (andER (weakHead hInv3))) (weakHead (weakHead hNe0))
    (andEL (andER (andER (weakHead hInv3)))) (andEL (andER hGU)) (andEL (andER (andER hGU)))
    (andEL (andER (andER (andER hGU)))) (andER (andER (andER (andER hGU)))) hDropBnd
  -- 5. Unpack Norm0 10 12 (wa = 22), build RawCanonWorm 18 (wb = 23), SumSizeJ 23 0 (nb = 24), MarkerO 18 (32*L') (32*L') (m' = 25)
  refine exE_as 828 22 (andEL (andER (andER (weakHead hInv3)))) (allBoundIn_and (rawCanonWorm_boundIn _ _) (sumSizeJ_boundIn _ _ _)) (by decide)
    (hFr4 828 (Or.inr (by omega))) (hGNF 828 (Or.inr (by omega))) (hFr4 22 (Or.inl (by omega))) (hGNF 22 (Or.inl (by omega)))
    (not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
  have hS22 : (Form.and (RawCanonWorm (.var 10) (.var 828)) (SumSizeJ (.var 828) .zero (.var 12))).subst 828 (.var 22) =
      .and (RawCanonWorm (.var 10) (.var 22)) (SumSizeJ (.var 22) .zero (.var 12)) := by
    simp only [form_subst_and, rawCanonWorm_subst _ _ 828 (Or.inl (by decide)), sumSizeJ_subst _ _ _ 828 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (10 : Nat) ≠ 828 by decide, show (12 : Nat) ≠ 828 by decide]
  haveP hN10 : Form.and (RawCanonWorm (.var 10) (.var 22)) (SumSizeJ (.var 22) .zero (.var 12)) := by rw [← hS22]; exact assumeHead
  let Δ5 := (Form.and (RawCanonWorm (.var 10) (.var 828)) (SumSizeJ (.var 828) .zero (.var 12))).subst 828 (.var 22) :: Δ4
  have hFr5 : ∀ z, (23 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ5 := fun z hz =>
    freshInCtx_cons (by
      rw [hS22]
      exact not_mem_freeVars_and (rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))
      (hFr4 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  haveP hCa18 : IsCNF (.var 18) := andEL (weakHead (weakHead hFundProps))
  refine exE_as 820 23 (rawCanonWorm_total (tbv 18) (isCNF_to_raw (tbv 18) hCa18)) (rawCanonWorm_boundIn _ _) (by decide)
    (hFr5 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr5 23 (Or.inl (by omega))) (hGNF 23 (Or.inl (by omega)))
    (rawCanonWorm_not_free (by simp [Term.vars]) (by simp [Term.vars])) ?_
  haveP hR23 : RawCanonWorm (.var 18) (.var 23) := by
    simpa only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide] using assumeHead
  let Δ6 := (RawCanonWorm (.var 18) (.var 820)).subst 820 (.var 23) :: Δ5
  have hFr6 : ∀ z, (24 ≤ z ∧ z ≤ 26) ∨ 800 ≤ z → FreshInCtx z Δ6 := fun z hz =>
    freshInCtx_cons (by
      simp only [rawCanonWorm_subst _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (18 : Nat) ≠ 820 by decide]
      exact rawCanonWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (hFr5 z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr h))
  refine exE_as 820 24 (sumSizeJ_total (tbv 23) tb0 (rawCanonWorm_isWord (tbv 18) (tbv 23) (isCNF_to_raw (tbv 18) (weakHead hCa18)) hR23))
    (sumSizeJ_boundIn _ _ _) (by decide)
    (hFr6 820 (Or.inr (by omega))) (hGNF 820 (Or.inr (by omega))) (hFr6 24 (Or.inl (by omega))) (hGNF 24 (Or.inl (by omega)))
    (sumSizeJ_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) ?_
  haveP hSJ24 : SumSizeJ (.var 23) .zero (.var 24) := by
    simpa only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (23 : Nat) ≠ 820 by decide] using assumeHead
  let Δ7 := (SumSizeJ (.var 23) .zero (.var 820)).subst 820 (.var 24) :: Δ6
  have hFr7 : ∀ z, z = 25 ∨ z = 845 → FreshInCtx z Δ7 := fun z hz =>
    freshInCtx_cons (by
      simp only [sumSizeJ_subst _ _ _ 820 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (23 : Nat) ≠ 820 by decide]
      exact sumSizeJ_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
      (hFr6 z (by rcases hz with rfl | rfl; exact Or.inl (by omega); exact Or.inr (by omega)))
  let L' := Term.mul (.var 13) (.var 13)
  have hL'B : TermBelow 800 L' := termBelow_mul (tbv 13) (tbv 13)
  let S' := Term.mul (.num 32) L'
  have hS'B : TermBelow 800 S' := termBelow_mul (termBelow_num 800 32) hL'B
  refine exE_as 845 25 (markerO_total (tbv 18) hS'B hS'B (isCNF_to_raw (tbv 18) (weakHead (weakHead hCa18))))
    (markerO_boundIn _ _ _ _) (by decide)
    (hFr7 845 (Or.inr rfl)) (hGNF 845 (Or.inr (by omega))) (hFr7 25 (Or.inl rfl)) (hGNF 25 (Or.inl (by omega)))
    (markerO_not_free (by simp [Term.vars]) (by simp [S', L', Term.vars, term_vars_num]) (by simp [S', L', Term.vars, term_vars_num]) (by simp [Term.vars])) ?_
  haveP hM25 : MarkerO (.var 18) S' S' (.var 25) := by
    simpa only [markerO_subst _ _ _ _ 845 ⟨Or.inl (by decide), Or.inr (by decide)⟩, S', L', Term.subst, term_subst_num, ↓reduceIte,
      show (18 : Nat) ≠ 845 by decide, show (13 : Nat) ≠ 845 by decide] using assumeHead
  -- 6. Finalize all 11 conjuncts of InvBody (succ 700) 18 19 24 L' (succ 20) 25!
  let Δ8 := (MarkerO (.var 18) S' S' (.var 845)).subst 845 (.var 25) :: Δ7
  let lift4 : ∀ {f : Form}, Prov Δ4 f → Prov Δ8 f := fun h => weakHead (weakHead (weakHead (weakHead h)))
  haveP hInvF := lift4 (weakHead hInv3)
  haveP hFundF := lift4 (weakHead hFundProps)
  haveP hHStepF := lift4 (weakHead hHStep)
  haveP hNa'Bound : Form.le (.var 24) (.mul (.succ (.var 11)) (.var 12)) :=
    wormNormJ_fund_le (tbv 10) (tbv 11) (tbv 18) (tbv 22) tb0 (tbv 12) (tbv 23) (tbv 24)
      (andEL (andER hInvF)) (andEL hHStepF) (andEL (weakHead (weakHead (weakHead hN10))))
      (andER (weakHead (weakHead (weakHead hN10)))) (weakHead (weakHead hR23)) (weakHead hSJ24)
  haveP hArith := arith_step_bounds
    (andEL (andER (andER (andER (andER (andER hInvF))))))
    (andEL (andER (andER (andER (andER hInvF)))))
    (lift4 (weakHead hX'Le))
    (andEL (andER (andER (andER hInvF))))
    hNa'Bound
  haveP hLtM := markerO_stage (tbv 18) (tbv 10) hS'B tb0 hS'B hSB (tbv 25) (tbv 21)
    (isCNF_to_raw (tbv 18) (andEL hFundF)) (isCNF_to_raw (tbv 10) (andEL (andER hInvF)))
    (andER hFundF) hM25 (andEL (andER (andER (lift4 hGU))))
  haveP hOrd' := ordLtAt_of_ltO_ordLeAt (termBelow_succ (tbv 20)) (tbv 25) (tbv 21)
    (markerO_isCNF (tbv 18) hS'B hS'B (tbv 25) (andEL hFundF) hM25)
    (markerO_isCNF (tbv 10) tb0 hSB (tbv 21) (andEL (andER hInvF)) (andEL (andER (andER (lift4 hGU)))))
    hLtM (andEL (andER (lift4 hDrop)))
  haveP hCred' := creditAt_mono (termBelow_succ (tbv 20)) (termBelow_mul (termBelow_num 800 640) hL'B)
    (termBelow_succ (termBelow_add hsz0B (termBelow_mul hSB hSB)))
    (andER (andER (andER hArith))) (andER (andER (lift4 hDrop)))
  haveP hSuccILeP' : Form.le (.succ (.var 700)) (.succ (.var 20)) :=
    succLeSucc (leTransCtx (andEL (andER (andER (andER (andER (andER (andER hInvF)))))))
      (leTransCtx (leftLeAdd (.var 14) (.mul S S)) (andEL (lift4 hGU))))
  exact inv_intro (termBelow_succ (tbv 700)) (tbv 18) (tbv 19) (tbv 24) hL'B (termBelow_succ (tbv 20)) (tbv 25)
    (andI (andEL (andER (lift4 (weakHead hHSU))))
    (andI (andEL hFundF)
    (andI (norm0_intro (tbv 18) (tbv 23) (tbv 24) (weakHead (weakHead hR23)) (weakHead hSJ24))
    (andI (andEL hArith)
    (andI (andEL (andER hArith))
    (andI (andEL (andER (andER hArith)))
    (andI hSuccILeP'
    (andI (andEL (lift4 hDrop))
    (andI hCred' (andI hM25 hOrd'))))))))))

/-- Main theorem: inside PA, a β-coded terminating `CandStepWorm` battle from `[seedTerm n]`
    forces `PAKit.CNF.H_Hardy`. -/
theorem wormBattle_forces_hardy :
    Derives (.all 0 (.imp (.ex 3 (.ex 4 (.ex 5 (WormBattleRun (.var 3) (.var 4) (.var 5) (.var 0)))))
      (.all 1 (.imp (TauO (.succ (.succ (.succ (.var 0)))) (.var 1))
        (.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2))))))) := by
  refine allI 0 (freshInCtx_nil _) (impI ?_)
  have hExWBNF : ∀ z, z ≠ 0 → z ∉ (Form.ex 3 (.ex 4 (.ex 5 WB))).freeVars := fun z hz => by
    by_cases h3 : z = 3; · subst h3; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases h4 : z = 4; · subst h4; exact not_mem_freeVars_ex (Or.inl rfl)
    refine not_mem_freeVars_ex (Or.inr ?_)
    by_cases h5 : z = 5; · subst h5; exact not_mem_freeVars_ex (Or.inl rfl)
    exact not_mem_freeVars_ex (Or.inr (wb_not_free hz h3 h4 h5))
  refine allI 1 (freshInCtx_cons (hExWBNF 1 (by decide)) (freshInCtx_nil _)) (impI ?_)
  -- Unpack ∃ 3 4 5, WB
  have hGoalNF : ∀ z, 2 ≤ z → z ∉ (Form.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2))).freeVars := fun z hz => by
    by_cases h2 : z = 2; · subst h2; exact not_mem_freeVars_ex (Or.inl rfl)
    exact not_mem_freeVars_ex (Or.inr (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
  have hTauNF : ∀ z, 2 ≤ z → z ∉ (TauO (.succ (.succ (.succ (.var 0)))) (.var 1)).freeVars := fun z hz =>
    hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
  refine exE 3 (freshInCtx_cons (hTauNF 3 (by omega)) (freshInCtx_cons (hExWBNF 3 (by decide)) (freshInCtx_nil _))) (hGoalNF 3 (by omega)) (weakHead assumeHead) ?_
  refine exE 4 (freshInCtx_cons (not_mem_freeVars_ex (Or.inl rfl)) (freshInCtx_cons (hTauNF 4 (by omega)) (freshInCtx_cons (hExWBNF 4 (by decide)) (freshInCtx_nil _)))) (hGoalNF 4 (by omega)) assumeHead ?_
  refine exE 5 (freshInCtx_cons (not_mem_freeVars_ex (Or.inl rfl)) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inl rfl))))
    (freshInCtx_cons (hTauNF 5 (by omega)) (freshInCtx_cons (hExWBNF 5 (by decide)) (freshInCtx_nil _))))) (hGoalNF 5 (by omega)) assumeHead ?_
  -- Build a D-step Hardy prefix (bH, cH) = (6, 7) from (var 1, var 0)
  haveP hTau : TauO (.succ (.succ (.succ (.var 0)))) (.var 1) := weakHead (weakHead (weakHead assumeHead))
  haveP hC1 : IsCNF (.var 1) := tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_succ (tbv 0)))) (tbv 1) hTau
  haveP hAllP := cut hC1 (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm; exact List.mem_cons_self; exact nomatch hm) hardyPrefix_exists)
  haveP hP5 := allE 700 (.var 5) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (hardyPrefix_boundIn _ _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _))))))) (tbv 5)) hAllP
  simp only [form_subst_ex_ne (show (870 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (871 : Nat) ≠ 700 by decide),
    form_subst_ex_ne (show (872 : Nat) ≠ 700 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 700 by decide),
    form_subst_and, hardyPrefix_subst 700 (by decide),
    betaAt_subst (show hrQ ≠ 700 by decide), PAKit.Code.pairT_subst, isCNF_subst (x := 700) (Or.inl (by decide)), Term.subst, ↓reduceIte,
    show (870 : Nat) ≠ 700 by decide, show (871 : Nat) ≠ 700 by decide, show (872 : Nat) ≠ 700 by decide, show (873 : Nat) ≠ 700 by decide,
    show (0 : Nat) ≠ 700 by decide, show (1 : Nat) ≠ 700 by decide] at hP5
  have hFrW : ∀ z, 6 ≤ z → FreshInCtx z [WB, .ex 5 WB, .ex 4 (.ex 5 WB), TauO (.succ (.succ (.succ (.var 0)))) (.var 1), .ex 3 (.ex 4 (.ex 5 WB))] := fun z hz =>
    freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (wb_not_free (by omega) (by omega) (by omega) (by omega))))
    (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (wb_not_free (by omega) (by omega) (by omega) (by omega))))))
    (freshInCtx_cons (hTauNF z (by omega)) (freshInCtx_cons (hExWBNF z (by omega)) (freshInCtx_nil _)))))
  refine exE2_as 870 871 6 7 hP5 ⟨by omega, by omega⟩ (by omega)
    (allBoundIn_and (hardyPrefix_boundIn _ _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_betaAt (by omega) (by omega)) (isCNF_boundIn _)))))
    (by omega) (by omega) (by omega)
    (hFrW 870 (by omega)) (hFrW 871 (by omega)) (hGoalNF 870 (by omega)) (hGoalNF 871 (by omega))
    (hFrW 6 (by omega)) (hFrW 7 (by omega)) (hGoalNF 6 (by omega)) (hGoalNF 7 (by omega))
    (not_mem_freeVars_and (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars]))))))))
    (not_mem_freeVars_and (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])) (hornDerivable_not_free isCNFBody_valid (by simp [Term.vars])))))))) ?_
  have hS67 : ((Form.and (HardyPrefix (.var 870) (.var 871) (.var 5) (.var 1) (.var 0))
      (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 870) (.var 871) (.var 5) (pairT (.var 872) (.var 873))) (IsCNF (.var 872)))))).subst 870 (.var 6)).subst 871 (.var 7) =
      .and HP (.ex 872 (.ex 873 (.and (betaAt hrQ (.var 6) (.var 7) (.var 5) (pairT (.var 872) (.var 873))) (IsCNF (.var 872))))) := by
    simp only [HP, form_subst_and, form_subst_ex_ne (show (872 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide),
      form_subst_ex_ne (show (872 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide),
      hardyPrefix_subst 870 (by decide), hardyPrefix_subst 871 (by decide),
      betaAt_subst (show hrQ ≠ 870 by decide), betaAt_subst (show hrQ ≠ 871 by decide), PAKit.Code.pairT_subst,
      isCNF_subst (x := 870) (Or.inl (by decide)), isCNF_subst (x := 871) (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 870 by decide,
      show (872 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 871 by decide, show (6 : Nat) ≠ 871 by decide,
      show (5 : Nat) ≠ 870 by decide, show (5 : Nat) ≠ 871 by decide, show (0 : Nat) ≠ 870 by decide, show (0 : Nat) ≠ 871 by decide,
      show (1 : Nat) ≠ 870 by decide, show (1 : Nat) ≠ 871 by decide]
  haveP hHP : HP := andEL (by rw [← hS67]; exact assumeHead)
  -- Move to clean 3-element context [HP, TauO (n+3) τ, WB]
  have hMain : Prov [HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB] (.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2))) := by
    refine orE (em Hit) ?_ ?_
    · -- Branch 1: Hit holds -> witness T = 2, hrB = 6, hrC = 7!
      refine exE 2 (freshInCtx_cons (not_mem_freeVars_ex (Or.inl rfl))
        (freshInCtx_cons (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hTauNF 2 (by omega)) (freshInCtx_cons (wb_not_free (by decide) (by decide) (by decide) (by decide)) (freshInCtx_nil _)))))
        (hGoalNF 2 (by omega)) assumeHead ?_
      refine exI 2 (.var 2) _ (safe_self 2 _) ?_
      rw [form_subst_self]
      refine exI_below hrB (.var 6) _ (allBoundIn_ex (by omega) (by omega) (hardyRun_boundIn _ _ _ _ _)) (tbv 6) ?_
      simp only [form_subst_ex_ne (show hrC ≠ hrB by decide), hardyRun_subst (x := hrB) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show hrC ≠ hrB by decide, show (0 : Nat) ≠ hrB by decide, show (1 : Nat) ≠ hrB by decide, show (2 : Nat) ≠ hrB by decide]
      refine exI_below hrC (.var 7) _ (hardyRun_boundIn _ _ _ _ _) (tbv 7) ?_
      simp only [hardyRun_subst (x := hrC) (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (6 : Nat) ≠ hrC by decide, show (0 : Nat) ≠ hrC by decide, show (1 : Nat) ≠ hrC by decide, show (2 : Nat) ≠ hrC by decide]
      refine andI (andEL (weakHead (weakHead assumeHead))) (andI ?_ (andER assumeHead))
      refine bAllI hrI (.var 2)
        (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
          (not_mem_freeVars_ex (Or.inr (betaAt_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [pairT_vars, Term.vars])))))
        (freshInCtx_cons (hit_not_free (by decide) (by decide) (by decide))
        (freshInCtx_cons (hardyPrefix_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hTauNF hrI (by omega)) (freshInCtx_cons (wb_not_free (by decide) (by decide) (by decide) (by decide)) (freshInCtx_nil _)))))) ?_
      exact bAllE_self hrI (.var 5) _ (andER (weakHead (weakHead (weakHead assumeHead)))) (ltLeTransCtx assumeHead (andEL (weakHead assumeHead)))
    · -- Branch 2: ¬ Hit -> derive .bot by induction on i ≤ D!
      refine botE ?_
      let Δb := [Form.neg Hit, HP, TauO (.succ (.succ (.succ (.var 0)))) (.var 1), WB]
      have hFrB : ∀ z, (10 ≤ z ∧ z ≤ 15) ∨ z = 700 ∨ 800 ≤ z → FreshInCtx z Δb := fun z hz =>
        freshInCtx_cons (hit_not_free (by omega) (by omega) (by omega))
        (freshInCtx_cons (hardyPrefix_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (hTauNF z (by omega)) (freshInCtx_cons (wb_not_free (by omega) (by omega) (by omega) (by omega)) (freshInCtx_nil _))))
      let F := Form.imp (.le (.var 700) (.var 5)) (Inv (.var 700))
      have hFSub : ∀ s, F.subst 700 s = .imp (.le s (.var 5)) (Inv s) := fun s => by
        simp only [F, Form.le, Form.subst, inv_subst_700, Term.subst, show (5 : Nat) ≠ 700 by decide, ↓reduceIte]
      haveP hAllInv : Form.all 700 F := by
        refine indOn 700 F (hFrB 700 (Or.inr (Or.inl rfl))) ?_ ?_
        · rw [hFSub .zero]; exact impI (weakHead (weakHead hardy_base_inv))
        · rw [hFSub (.succ (.var 700))]
          refine impI ?_
          haveP hIH := impE (weakHead assumeHead) (leOfLt (ltLeTransCtx (ltSuccSelf _) assumeHead))
          exact cut hIH (weakSub (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf; exact List.mem_cons_of_mem _ List.mem_cons_self
            rcases List.mem_cons.mp hf with rfl | hf; exact List.mem_cons_self
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))) hardy_step_inv)
      haveP hInvD : Inv (.var 5) := by
        have h1 := allE 700 (.var 5) F (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_le _ _ _ _)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)))))))) (tbv 5)) hAllInv
        rw [hFSub (.var 5)] at h1
        exact impE h1 (leRefl (.var 5))
      have hBotNF : ∀ z, z ∉ Form.bot.freeVars := fun _ hm => by simp [Form.bot, Form.freeVars, Term.vars] at hm
      have hB3 : AllBoundIn 800 906 (.ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))) :=
        allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (invBody_boundIn _ _ _ _ _ _ _)))
      have hNF3 : ∀ z, 10 ≤ z → z ≤ 12 → z ∉ (Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).freeVars := fun z h1 h2 =>
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (invBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))))
      refine exE3_as 870 871 872 10 11 12 hInvD ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB3 ⟨by omega, by omega, by omega⟩
        ⟨hFrB 870 (Or.inr (Or.inr (by omega))), hFrB 871 (Or.inr (Or.inr (by omega))), hFrB 872 (Or.inr (Or.inr (by omega)))⟩
        ⟨hBotNF 870, hBotNF 871, hBotNF 872⟩
        ⟨hFrB 10 (Or.inl (by omega)), hFrB 11 (Or.inl (by omega)), hFrB 12 (Or.inl (by omega))⟩
        ⟨hBotNF 10, hBotNF 11, hBotNF 12⟩
        ⟨hNF3 10 (by omega) (by omega), hNF3 11 (by omega) (by omega), hNF3 12 (by omega) (by omega)⟩ ?_
      have hSD1 : (((Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).subst 870 (.var 10)).subst 871 (.var 11)).subst 872 (.var 12) =
          .ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)))) := by
        simp only [form_subst_ex_ne (show (873 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 870 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 870 by decide),
          form_subst_ex_ne (show (873 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 871 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 871 by decide),
          form_subst_ex_ne (show (873 : Nat) ≠ 872 by decide), form_subst_ex_ne (show (874 : Nat) ≠ 872 by decide), form_subst_ex_ne (show (875 : Nat) ≠ 872 by decide),
          invBody_subst 870 (by decide),
          invBody_subst 871 (by decide),
          invBody_subst 872 (by decide),
          Term.subst, ↓reduceIte, show (5 : Nat) ≠ 870 by decide, show (5 : Nat) ≠ 871 by decide, show (5 : Nat) ≠ 872 by decide,
          show (871 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 870 by decide, show (872 : Nat) ≠ 871 by decide,
          show (873 : Nat) ≠ 870 by decide, show (873 : Nat) ≠ 871 by decide, show (873 : Nat) ≠ 872 by decide,
          show (874 : Nat) ≠ 870 by decide, show (874 : Nat) ≠ 871 by decide, show (874 : Nat) ≠ 872 by decide,
          show (875 : Nat) ≠ 870 by decide, show (875 : Nat) ≠ 871 by decide, show (875 : Nat) ≠ 872 by decide,
          show (10 : Nat) ≠ 871 by decide, show (10 : Nat) ≠ 872 by decide, show (11 : Nat) ≠ 872 by decide]
      haveP hExD2 : Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 10) (.var 11) (.var 12) (.var 873) (.var 874) (.var 875)))) := by rw [← hSD1]; exact assumeHead
      let Δb1 := (((Form.ex 873 (.ex 874 (.ex 875 (InvBody (.var 5) (.var 870) (.var 871) (.var 872) (.var 873) (.var 874) (.var 875))))).subst 870 (.var 10)).subst 871 (.var 11)).subst 872 (.var 12) :: Δb
      have hFrB1 : ∀ z, (13 ≤ z ∧ z ≤ 15) ∨ (873 ≤ z ∧ z ≤ 875) → FreshInCtx z Δb1 := fun z hz =>
        freshInCtx_cons (by
          rw [hSD1]
          by_cases h3 : z = 873; · subst h3; exact not_mem_freeVars_ex (Or.inl rfl)
          refine not_mem_freeVars_ex (Or.inr ?_)
          by_cases h4 : z = 874; · subst h4; exact not_mem_freeVars_ex (Or.inl rfl)
          refine not_mem_freeVars_ex (Or.inr ?_)
          by_cases h5 : z = 875; · subst h5; exact not_mem_freeVars_ex (Or.inl rfl)
          exact not_mem_freeVars_ex (Or.inr (invBody_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; exact h3) (by simp [Term.vars]; exact h4) (by simp [Term.vars]; exact h5)
            (by omega) (by omega) (by omega) (by omega) (by omega))))
          (hFrB z (by rcases hz with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr (by omega))))
      refine exE3_as 873 874 875 13 14 15 hExD2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (invBody_boundIn _ _ _ _ _ _ _) ⟨by omega, by omega, by omega⟩
        ⟨hFrB1 873 (Or.inr (by omega)), hFrB1 874 (Or.inr (by omega)), hFrB1 875 (Or.inr (by omega))⟩
        ⟨hBotNF 873, hBotNF 874, hBotNF 875⟩
        ⟨hFrB1 13 (Or.inl (by omega)), hFrB1 14 (Or.inl (by omega)), hFrB1 15 (Or.inl (by omega))⟩
        ⟨hBotNF 13, hBotNF 14, hBotNF 15⟩
        ⟨invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide),
         invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide),
         invBody_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by decide) (by decide) (by decide) (by decide) (by decide)⟩ ?_
      haveP hInvDF : InvBody (.var 5) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) := by
        simpa only [invBody_subst 873 (by decide),
          invBody_subst 874 (by decide),
          invBody_subst 875 (by decide),
          Term.subst, ↓reduceIte, show (5 : Nat) ≠ 873 by decide, show (5 : Nat) ≠ 874 by decide, show (5 : Nat) ≠ 875 by decide,
          show (10 : Nat) ≠ 873 by decide, show (10 : Nat) ≠ 874 by decide, show (10 : Nat) ≠ 875 by decide,
          show (11 : Nat) ≠ 873 by decide, show (11 : Nat) ≠ 874 by decide, show (11 : Nat) ≠ 875 by decide,
          show (12 : Nat) ≠ 873 by decide, show (12 : Nat) ≠ 874 by decide, show (12 : Nat) ≠ 875 by decide,
          show (13 : Nat) ≠ 874 by decide, show (13 : Nat) ≠ 875 by decide, show (14 : Nat) ≠ 875 by decide,
          show (874 : Nat) ≠ 873 by decide, show (875 : Nat) ≠ 873 by decide, show (875 : Nat) ≠ 874 by decide] using assumeHead
      haveP hEqD : Form.eq (.var 14) (.var 5) :=
        leAntisymmCtx (andEL (andER (andER (andER (andER (andER (andER (andER hInvDF))))))))
          (andEL (andER (andER (andER (andER (andER (andER hInvDF)))))))
      haveP hOrdD : OrdLtAt (.var 5) (.var 15) :=
        ordLtAt_congr (tbv 14) (tbv 15) (tbv 5) (tbv 15) hEqD (eqRefl _)
          (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hInvDF))))))))))
      exact ordLtAt_not_D (tbv 15) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hOrdD
  exact cut hHP (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf; exact List.mem_cons_self
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact nomatch hf) hMain)

end Stair28ToHardy.WormBattlePA

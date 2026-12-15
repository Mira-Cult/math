import Stair28ToHardy.WormOpsPA

/-!
# Reversal, Zero-Runs, Sum/Size, `Plan`, `TruncStreamCycle`, and `CandStep` in PA

Builds on `Stair28ToHardy.WormOpsPA` to provide the complete shared word/battle library
used by both `GuardSimulationPA` (machine simulation) and `WormBattlePA` (LexNF/Hardy descent):
- Section 1: Generic high-variable instantiation combinators (`inst_closed1..5`) and `app_cancel_right`.
- Section 2: `RevAcc`, `Rev`, and reversal laws (`revAcc_eq_app`, `rev_app`, `rev_rev`).
- Section 3: `RepZero` (`repZero_add`, `repZero_rev`) and `AllZero` / `splitLeadingZeros`.
- Section 4: `SumSize` (`sumSize_app`, `sumSize_rev`, `sumSize_repZero`, positivity).
- Section 5: `Plan`, `TruncStreamCycle`, and `CandStep`.
-/
namespace Stair28ToHardy.BattleOpsPA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA Stair28ToHardy.WormOpsPA
set_option autoImplicit false

/-! ## 1. Generic High-Variable Instantiation Combinators & `app_cancel_right` -/

theorem boundIn_subst {lo hi x : Nat} {s : Term} {f : Form}
    (hf : AllBoundIn lo hi f) : AllBoundIn lo hi (f.subst x s) := fun y hy => by
  rw [boundVars_subst] at hy; exact hf y hy

/-- Instantiate a closed 1-quantifier sentence `∀ x1, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800 t1`. -/
theorem inst_closed1 {Γ : List Form} (x1 : Nat) (body : Form) (t1 : Term)
    (hB : AllBoundIn 800 906 body) (ht1 : TermBelow 800 t1)
    (h : Prov [] (.all x1 body)) : Prov Γ (body.subst x1 t1) :=
  allE_below (lo := 800) (hi := 906) x1 t1 body hB ht1 (ofDerives (Γ := Γ) h)

/-- Instantiate a closed 2-quantifier sentence `∀ x1 x2, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800 t1 t2`
    via high-variable bounce `910, 911` (completely immune to `x2 ∈ t1.vars`). -/
theorem inst_closed2 {Γ : List Form} (x1 x2 : Nat) (body : Form) (t1 t2 : Term)
    (h12 : x1 ≠ x2) (hx2 : x2 < 800)
    (hB : AllBoundIn 800 906 body)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (h : Prov [] (.all x1 (.all x2 body))) :
    Prov Γ ((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst 910 t1).subst 911 t2) := by
  have e1 := allE_ge906 (lo := min x2 800) x1 910 (.all x2 body)
    (allBoundIn_all (Nat.min_le_left _ _) (by omega) (allBoundIn_mono (Nat.min_le_right _ _) (by omega) hB))
    (by omega) h
  rw [show (Form.all x2 body).subst x1 (.var 910) = .all x2 (body.subst x1 (.var 910)) by
    simp [Form.subst, Ne.symm h12]] at e1
  have e2 := allE_ge906 (lo := 800) x2 911 (body.subst x1 (.var 910)) (boundIn_subst hB) (by omega) e1
  have hHigh : Prov [] (.all 910 (.all 911 ((body.subst x1 (.var 910)).subst x2 (.var 911)))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) e2)
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  rw [show (Form.all 911 ((body.subst x1 (.var 910)).subst x2 (.var 911))).subst 910 t1 =
      .all 911 (((body.subst x1 (.var 910)).subst x2 (.var 911)).subst 910 t1) by
    simp [Form.subst]] at i1
  exact allE_below (lo := 800) (hi := 906) 911 t2 _ (boundIn_subst (boundIn_subst (boundIn_subst hB))) ht2 i1

/-- Instantiate a closed 3-quantifier sentence `∀ x1 x2 x3, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800`. -/
theorem inst_closed3 {Γ : List Form} (x1 x2 x3 : Nat) (body : Form) (t1 t2 t3 : Term)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hx2 : x2 < 800) (hx3 : x3 < 800)
    (hB : AllBoundIn 800 906 body)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (h : Prov [] (.all x1 (.all x2 (.all x3 body)))) :
    Prov Γ ((((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst 910 t1).subst 911 t2).subst 912 t3) := by
  have e1 := allE_ge906 (lo := 0) x1 910 (.all x2 (.all x3 body))
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)))
    (by omega) h
  rw [show (Form.all x2 (.all x3 body)).subst x1 (.var 910) = .all x2 (.all x3 (body.subst x1 (.var 910))) by
    simp [Form.subst, Ne.symm h12, Ne.symm h13]] at e1
  have e2 := allE_ge906 (lo := 0) x2 911 (.all x3 (body.subst x1 (.var 910)))
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB)))
    (by omega) e1
  rw [show (Form.all x3 (body.subst x1 (.var 910))).subst x2 (.var 911) =
      .all x3 ((body.subst x1 (.var 910)).subst x2 (.var 911)) by
    simp [Form.subst, Ne.symm h23]] at e2
  have e3 := allE_ge906 (lo := 800) x3 912 _ (boundIn_subst (boundIn_subst hB)) (by omega) e2
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912))))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) e3))
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst hB))))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB))))))
    ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte] at i2
  exact allE_below (lo := 800) (hi := 906) 912 t3 _
    (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB))))) ht3 i2

/-- Instantiate a closed 4-quantifier sentence `∀ x1 x2 x3 x4, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800`. -/
theorem inst_closed4 {Γ : List Form} (x1 x2 x3 x4 : Nat) (body : Form) (t1 t2 t3 t4 : Term)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hx2 : x2 < 800) (hx3 : x3 < 800) (hx4 : x4 < 800)
    (hB : AllBoundIn 800 906 body)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4)
    (h : Prov [] (.all x1 (.all x2 (.all x3 (.all x4 body))))) :
    Prov Γ ((((((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)).subst 910 t1).subst 911 t2).subst 912 t3).subst 913 t4) := by
  have e1 := allE_ge906 (lo := 0) x1 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)))) (by omega) h
  simp only [Form.subst, Ne.symm h12, Ne.symm h13, Ne.symm h14, ↓reduceIte] at e1
  have e2 := allE_ge906 (lo := 0) x2 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB)))) (by omega) e1
  simp only [Form.subst, Ne.symm h23, Ne.symm h24, ↓reduceIte] at e2
  have e3 := allE_ge906 (lo := 0) x3 912 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB)))) (by omega) e2
  simp only [Form.subst, Ne.symm h34, ↓reduceIte] at e3
  have e4 := allE_ge906 (lo := 800) x4 913 _ (boundIn_subst (boundIn_subst (boundIn_subst hB))) (by omega) e3
  let B4 := (((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)
  have hB4 : AllBoundIn 800 906 B4 := boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB)))
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 B4)))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _) e4)))
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB4)))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, ↓reduceIte] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB4)))) ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB4)))) ht3 i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte] at i3
  exact allE_below (lo := 800) (hi := 906) 913 t4 _ (boundIn_subst (boundIn_subst (boundIn_subst hB4))) ht4 i3

/-- Instantiate a closed 5-quantifier sentence `∀ x1..x5, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800`. -/
theorem inst_closed5 {Γ : List Form} (x1 x2 x3 x4 x5 : Nat) (body : Form) (t1 t2 t3 t4 t5 : Term)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5)
    (hx2 : x2 < 800) (hx3 : x3 < 800) (hx4 : x4 < 800) (hx5 : x5 < 800)
    (hB : AllBoundIn 800 906 body)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5)
    (h : Prov [] (.all x1 (.all x2 (.all x3 (.all x4 (.all x5 body)))))) :
    Prov Γ ((((((((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)).subst x5 (.var 914)).subst 910 t1).subst 911 t2).subst 912 t3).subst 913 t4).subst 914 t5) := by
  have e1 := allE_ge906 (lo := 0) x1 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) hB))))) (by omega) h
  simp only [Form.subst, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, ↓reduceIte] at e1
  have e2 := allE_ge906 (lo := 0) x2 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB))))) (by omega) e1
  simp only [Form.subst, Ne.symm h23, Ne.symm h24, Ne.symm h25, ↓reduceIte] at e2
  have e3 := allE_ge906 (lo := 0) x3 912 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB))))) (by omega) e2
  simp only [Form.subst, Ne.symm h34, Ne.symm h35, ↓reduceIte] at e3
  have e4 := allE_ge906 (lo := 0) x4 913 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (boundIn_subst (boundIn_subst (boundIn_subst hB))))) (by omega) e3
  simp only [Form.subst, Ne.symm h45, ↓reduceIte] at e4
  have e5 := allE_ge906 (lo := 800) x5 914 _ (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB)))) (by omega) e4
  let B5 := ((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)).subst x5 (.var 914)
  have hB5 : AllBoundIn 800 906 B5 := boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB))))
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 B5))))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) e5))))
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) hB5))))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB5))))) ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, ↓reduceIte] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB5))))) ht3 i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (boundIn_subst (boundIn_subst (boundIn_subst hB5))))) ht4 i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte] at i4
  exact allE_below (lo := 800) (hi := 906) 914 t5 _
    (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB5)))) ht5 i4

/-- Instantiate a closed 6-quantifier sentence `∀ x1..x6, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800`. -/
theorem inst_closed6 {Γ : List Form} (x1 x2 x3 x4 x5 x6 : Nat) (body : Form) (t1 t2 t3 t4 t5 t6 : Term)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6)
    (hx2 : x2 < 800) (hx3 : x3 < 800) (hx4 : x4 < 800) (hx5 : x5 < 800) (hx6 : x6 < 800)
    (hB : AllBoundIn 800 906 body)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) (ht6 : TermBelow 800 t6)
    (h : Prov [] (.all x1 (.all x2 (.all x3 (.all x4 (.all x5 (.all x6 body))))))) :
    Prov Γ ((((((((((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)).subst x5 (.var 914)).subst x6 (.var 915)).subst 910 t1).subst 911 t2).subst 912 t3).subst 913 t4).subst 914 t5).subst 915 t6) := by
  have e1 := allE_ge906 (lo := 0) x1 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)))))) (by omega) h
  simp only [Form.subst, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, ↓reduceIte] at e1
  have e2 := allE_ge906 (lo := 0) x2 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB)))))) (by omega) e1
  simp only [Form.subst, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, ↓reduceIte] at e2
  have e3 := allE_ge906 (lo := 0) x3 912 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB)))))) (by omega) e2
  simp only [Form.subst, Ne.symm h34, Ne.symm h35, Ne.symm h36, ↓reduceIte] at e3
  have e4 := allE_ge906 (lo := 0) x4 913 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst hB)))))) (by omega) e3
  simp only [Form.subst, Ne.symm h45, Ne.symm h46, ↓reduceIte] at e4
  have e5 := allE_ge906 (lo := 0) x5 914 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB)))))) (by omega) e4
  simp only [Form.subst, Ne.symm h56, ↓reduceIte] at e5
  have e6 := allE_ge906 (lo := 800) x6 915 _
    (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB))))) (by omega) e5
  let B6 := (((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst x3 (.var 912)).subst x4 (.var 913)).subst x5 (.var 914)).subst x6 (.var 915)
  have hB6 : AllBoundIn 800 906 B6 :=
    boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB)))))
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913 (.all 914 (.all 915 B6)))))) :=
    allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (allI 913 (freshInCtx_nil _) (allI 914 (freshInCtx_nil _) (allI 915 (freshInCtx_nil _) e6)))))
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB6)))))) ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide, ↓reduceIte] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB6)))))) ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide, ↓reduceIte] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB6)))))) ht3 i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
    show (915 : Nat) ≠ 912 by decide, ↓reduceIte] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 t4 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst hB6)))))) ht4 i3
  simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, ↓reduceIte] at i4
  have i5 := allE_below (lo := 800) (hi := 920) 914 t5 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB6)))))) ht5 i4
  simp only [Form.subst, show (915 : Nat) ≠ 914 by decide, ↓reduceIte] at i5
  exact allE_below (lo := 800) (hi := 906) 915 t6 _
    (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB6))))) ht6 i5

/-- Right cancellation for `App`: `IsWord zs → App xs zs w → App ys zs w → xs = ys`. -/
theorem app_cancel_right {Γ : List Form} {xs ys zs w : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hzs : TermBelow 800 zs) (hw : TermBelow 800 w)
    (hWz : Prov Γ (IsWord zs))
    (h1 : Prov Γ (App xs zs w)) (h2 : Prov Γ (App ys zs w)) : Prov Γ (.eq xs ys) := by
  let core (z x y o : Term) : Form := .imp (App x z o) (.imp (App y z o) (.eq x y))
  let P : Form := .all 710 (.all 711 (.all 712 (core (.var 700) (.var 710) (.var 711) (.var 712))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, core, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨hA | hB | hE, h12⟩, h11⟩, h10⟩
    · rcases app_freeVars _ _ _ z hA with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases app_freeVars _ _ _ z hB with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at hE; rcases hE with rfl | rfl <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (core s (.var 710) (.var 711) (.var 712)))) := fun s => by
    simp only [P, core, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, app_subst _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 700)) (core (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    have hW := word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
        (allI 712 (freshInCtx_nil _) (impI ?_))))
      have h0 := impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW)) assumeHead
      exact allE_self 712 _ (allE_self 711 _ (allE_self 710 _ h0))
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI ?_))))
      let Δ0 := [App (.var 711) .zero (.var 712), App (.var 710) .zero (.var 712)]
      have hWx : Prov Δ0 (IsWord (.var 710)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega)) (weakHead assumeHead)
      have hWy : Prov Δ0 (IsWord (.var 711)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega)) assumeHead
      have ex1 : Prov Δ0 (.eq (.var 710) (.var 712)) :=
        app_unique' (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (app_nil_right (termBelow_var (by omega)) hWx) (weakHead assumeHead)
      have ex2 : Prov Δ0 (.eq (.var 711) (.var 712)) :=
        app_unique' (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega)) (termBelow_var (by omega))
          (app_nil_right (termBelow_var (by omega)) hWy) assumeHead
      exact eqTrans ex1 (eqSymm ex2)
    · rw [hPsub (consT (.var 702) (.var 703))]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
          (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega)) (allI 712 (hFrC 712 (by omega)) (impI (impI ?_))))
      let Δ := [App (.var 711) (consT (.var 702) (.var 703)) (.var 712),
                App (.var 710) (consT (.var 702) (.var 703)) (.var 712),
                P.subst 700 (.var 703), IsWord (.var 703)]
      have hFrD : ∀ u, 713 ≤ u → FreshInCtx u Δ := fun u hu =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega)
          (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]; omega)
            (not_mem_consT_vars (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (hFrC u (by omega)))
      -- Get `713 = 710 ++ [702]` and `714 = 711 ++ [702]` via `app_total`, then re-associate!
      have hWx : Prov Δ (IsWord (.var 710)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (weakHead assumeHead)
      have hWy : Prov Δ (IsWord (.var 711)) :=
        app_left_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) assumeHead
      have hEx1 := app_total 713 (by omega) (xs := .var 710) (ys := consT (.var 702) .zero)
        (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
        (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) hWx
      refine exE 713 (hFrD 713 (by omega)) (by simp [Form.freeVars, Term.vars]) hEx1 ?_
      let Δ1 := App (.var 710) (consT (.var 702) .zero) (.var 713) :: Δ
      have hEx2 : Prov Δ1 _ := app_total 714 (by omega) (xs := .var 711) (ys := consT (.var 702) .zero)
        (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
        (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (weakHead hWy)
      refine exE 714 (freshInCtx_cons (app_not_free (by simp [Term.vars])
        (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])) (hFrD 714 (by omega)))
        (by simp [Form.freeVars, Term.vars]) hEx2 ?_
      let Δ2 := App (.var 711) (consT (.var 702) .zero) (.var 714) :: Δ1
      have hW713 : Prov Δ2 (IsWord (.var 713)) :=
        app_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) (weakHead (weakHead hWx)) (isWord_cons (termBelow_var (by omega)) (termBelow_zero 800) isWord_nil) (weakHead assumeHead)
      have hW714 : Prov Δ2 (IsWord (.var 714)) :=
        app_isWord (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) (weakHead (weakHead hWy)) (isWord_cons (termBelow_var (by omega)) (termBelow_zero 800) isWord_nil) assumeHead
      have hEx3 : Prov Δ2 _ := app_total 715 (by omega) (xs := .var 713) (ys := .var 703)
        (termBelow_var (by omega)) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) hW713
      have hFr15 : FreshInCtx 715 Δ2 :=
        freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (hFrD 715 (by omega)))
      refine exE 715 hFr15 (by simp [Form.freeVars, Term.vars]) hEx3 ?_
      let Δ3 := App (.var 713) (.var 703) (.var 715) :: Δ2
      have hEx4 : Prov Δ3 _ := app_total 716 (by omega) (xs := .var 714) (ys := .var 703)
        (termBelow_var (by omega)) (termBelow_var (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) (weakHead hW714)
      have hFr16 : FreshInCtx 716 Δ3 :=
        freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT_vars (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
              (hFrD 716 (by omega))))
      refine exE 716 hFr16 (by simp [Form.freeVars, Term.vars]) hEx4 ?_
      let Δ4 := App (.var 714) (.var 703) (.var 716) :: Δ3
      have hOne : Prov Δ4 (App (consT (.var 702) .zero) (.var 703) (consT (.var 702) (.var 703))) :=
        app_cons (termBelow_var (by omega)) (termBelow_zero 800) (termBelow_var (by omega))
          (termBelow_var (by omega)) (app_nil (termBelow_var (by omega)))
      have hA15 : Prov Δ4 (App (.var 710) (consT (.var 702) (.var 703)) (.var 715)) :=
        app_assoc_800 (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (weakHead (weakHead (weakHead assumeHead))) (weakHead assumeHead) hOne
      have hA16 : Prov Δ4 (App (.var 711) (consT (.var 702) (.var 703)) (.var 716)) :=
        app_assoc_800 (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_zero 800))
          (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))
          (weakHead (weakHead assumeHead)) assumeHead hOne
      have he15 : Prov Δ4 (.eq (.var 715) (.var 712)) :=
        app_unique' (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) hA15
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have he16 : Prov Δ4 (.eq (.var 716) (.var 712)) :=
        app_unique' (termBelow_var (by omega)) (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) hA16
          (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have h713_12 : Prov Δ4 (App (.var 713) (.var 703) (.var 712)) :=
        app_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (eqRefl _) (eqRefl _) he15 (weakHead assumeHead)
      have h714_12 : Prov Δ4 (App (.var 714) (.var 703) (.var 712)) :=
        app_congr (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (eqRefl _) (eqRefl _) he16 assumeHead
      have hIH : Prov Δ4 (P.subst 700 (.var 703)) :=
        weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      rw [hPsub] at hIH
      have hIH1 := allE 710 (.var 713) _
        (safe_of_not_bound fun y hy hm => by
          simp only [Term.vars, List.mem_singleton] at hm; subst hm
          simp only [boundVars, core, List.mem_cons, List.mem_append] at hy
          rcases hy with h | h | h | h | h
          · omega
          · omega
          · have := app_boundIn (.var 710) (.var 703) (.var 712) 713 h; omega
          · have := app_boundIn (.var 711) (.var 703) (.var 712) 713 h; omega
          · exact nomatch h) hIH
      simp only [core, Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
        show (703 : Nat) ≠ 710 by decide, ↓reduceIte, app_subst _ _ _ 710 (Or.inl (by decide)), Term.subst] at hIH1
      have hIH2 := allE 711 (.var 714) _
        (safe_of_not_bound fun y hy hm => by
          simp only [Term.vars, List.mem_singleton] at hm; subst hm
          simp only [boundVars, List.mem_cons, List.mem_append] at hy
          rcases hy with h | h | h | h
          · omega
          · have := app_boundIn (.var 713) (.var 703) (.var 712) 714 h; omega
          · have := app_boundIn (.var 711) (.var 703) (.var 712) 714 h; omega
          · exact nomatch h) hIH1
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (703 : Nat) ≠ 711 by decide,
        show (713 : Nat) ≠ 711 by decide, ↓reduceIte, app_subst _ _ _ 711 (Or.inl (by decide)), Term.subst] at hIH2
      have hIH3 := allE_self 712 _ hIH2
      have hEq1314 : Prov Δ4 (.eq (.var 713) (.var 714)) := impE (impE hIH3 h713_12) h714_12
      have hY13 : Prov Δ4 (App (.var 711) (consT (.var 702) .zero) (.var 713)) :=
        app_congr (termOutside_var_lt (by omega)) (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _))
          (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega))
          (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_zero _ _)) (termOutside_var_lt (by omega))
          (eqRefl _) (eqRefl _) (eqSymm hEq1314) (weakHead (weakHead assumeHead))
      exact andEL (app_snoc_inj (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (weakHead (weakHead (weakHead assumeHead))) hY13)
  have hInst := inst_closed4 (Γ := Γ) 700 710 711 712
    (.imp (IsWord (.var 700)) (core (.var 700) (.var 710) (.var 711) (.var 712)))
    zs xs ys w (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
    hzs hxs hys hw hClosed
  have hStep1 : ∀ (a b c d : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term),
      (Form.imp (IsWord a) (core a b c d)).subst x s =
      .imp (IsWord (a.subst x s)) (core (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s)) :=
    fun _ _ _ _ _ hx _ => by simp only [core, Form.subst, isWord_subst _ _ hx, app_subst _ _ _ _ hx]
  rw [hStep1 _ _ _ _ 700 (Or.inl (by decide)), hStep1 _ _ _ _ 710 (Or.inl (by decide)),
      hStep1 _ _ _ _ 711 (Or.inl (by decide)), hStep1 _ _ _ _ 712 (Or.inl (by decide)),
      hStep1 _ _ _ _ 910 (Or.inr (by decide)), hStep1 _ _ _ _ 911 (Or.inr (by decide)),
      hStep1 _ _ _ _ 912 (Or.inr (by decide)), hStep1 _ _ _ _ 913 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 711 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 912 by decide,
    term_subst_of_not_free zs 911 xs (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free zs 912 ys (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free zs 913 w (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free xs 912 ys (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 913 w (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 913 w (termBelow_not_mem hys (by omega))] at hInst
  exact impE (impE (impE hInst hWz) h1) h2

/-- Instantiate a closed `∀ x1, IsWord x1 → ∀ x2, ∃ y, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800`. -/
theorem inst_closed_ex2 {Γ : List Form} (x1 x2 y outVar : Nat) (body : Form) (t1 t2 : Term)
    (h12 : x1 ≠ x2) (h1y : x1 ≠ y) (h2y : x2 ≠ y)
    (hx1 : x1 < 800) (hx2 : x2 < 800) (hy : y < 800) (ho : outVar < 800)
    (hB : AllBoundIn 800 906 body) (h912B : 912 ∉ body.freeVars)
    (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (hoNF : outVar ∉ ((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst y (.var 912)).subst 910 t1 |>.subst 911 t2).freeVars)
    (h : Prov [] (.all x1 (.imp (IsWord (.var x1)) (.all x2 (.ex y body)))))
    (hW : Prov Γ (IsWord t1)) :
    Prov Γ (.ex outVar ((((((body.subst x1 (.var 910)).subst x2 (.var 911)).subst y (.var 912)).subst 910 t1).subst 911 t2).subst 912 (.var outVar))) := by
  have e1 := allE_ge906 (lo := 0) x1 910 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))))
    (by omega) h
  simp only [Form.ex, Form.subst, Ne.symm h12, Ne.symm h1y, ↓reduceIte,
    isWord_subst (.var x1) x1 (Or.inl (by omega)), Term.subst] at e1
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910))
      (.all 911 (.ex 912 (((body.subst x1 (.var 910)).subst x2 (.var 911)).subst y (.var 912)))))) := by
    refine allI 910 (freshInCtx_nil _) (impI (allI 911 (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)) ?_))
    have e2 := allE_ge906 (lo := 0) x2 911 _
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst hB)))
      (by omega) (impE (ofDerives (Γ := [IsWord (.var 910)]) e1) assumeHead)
    simp only [Form.ex, Form.subst, Ne.symm h2y, ↓reduceIte] at e2
    have h912NF : 912 ∉ ((body.subst x1 (.var 910)).subst x2 (.var 911)).freeVars :=
      not_mem_freeVars_subst
        (Or.inl (not_mem_freeVars_subst (Or.inl h912B) (by simp [Term.vars])))
        (by simp [Term.vars])
    exact ex_rename_to (lo := 800) (hi := 906) y 912 (boundIn_subst (boundIn_subst hB))
      (Or.inl hy) (by omega) h912NF (Or.inr (by omega)) e2
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst hB)))))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst (.var 910) 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB))))))
    ht2 (impE i1 hW)
  simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte] at i2
  exact ex_rename_to (lo := 800) (hi := 906) 912 outVar
    (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst (boundIn_subst hB)))))
    (Or.inr (by omega)) (by omega) hoNF (Or.inl ho) i2

/-! ## 2. Word Reversal (`RevAcc`, `Rev`) -/

def revAccBody : HornBody :=
  .or
    (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.pure (.eq (.var hornV) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3))))
            (.req (tup3 (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3))))))))

theorem revAccBody_valid : revAccBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def RevAcc (xs acc out : Term) : Form := hornDerivable revAccBody (tup3 xs acc out)
abbrev Rev (xs out : Term) : Form := RevAcc xs .zero out

theorem revAcc_boundIn (xs acc out : Term) : AllBoundIn 800 906 (RevAcc xs acc out) :=
  hornDerivable_boundIn revAccBody_valid (tup3 xs acc out)

theorem revAcc_freeVars (xs acc out : Term) :
    ∀ z ∈ (RevAcc xs acc out).freeVars, z ∈ xs.vars ∨ z ∈ acc.vars ∨ z ∈ out.vars := by
  intro z hz
  have hm := hornDerivable_freeVars revAccBody_valid (tup3 xs acc out) z hz
  rcases (pairT_vars xs (pairT acc out) z).mp hm with h1 | h2
  · exact Or.inl h1
  · rcases (pairT_vars acc out z).mp h2 with h3 | h4
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)

theorem revAcc_not_free {xs acc out : Term} {z : Nat}
    (h1 : z ∉ xs.vars) (h2 : z ∉ acc.vars) (h3 : z ∉ out.vars) :
    z ∉ (RevAcc xs acc out).freeVars := fun hm => by
  rcases revAcc_freeVars xs acc out z hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem revAcc_subst (xs acc out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (RevAcc xs acc out).subst x s = RevAcc (xs.subst x s) (acc.subst x s) (out.subst x s) :=
  hornDerivable_subst revAccBody_valid (tup3 xs acc out) hx s

theorem revAcc_eval_subst (t : Term) :
    (revAccBody.eval (hornDerivable revAccBody)).subst hornV t =
      .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.eq t (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                  (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (.var hornV) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
              (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide,
    show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide, ↓reduceIte,
    revAcc_subst (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3) hornV (Or.inl (by decide)),
    Term.subst, consT_subst, pairT_subst]

theorem revAcc_congr {Γ : List Form} {xs xs' acc acc' o o' : Term}
    (h1 : TermOutside 900 906 xs) (h2 : TermOutside 900 906 acc) (h3 : TermOutside 900 906 o)
    (h1' : TermOutside 900 906 xs') (h2' : TermOutside 900 906 acc') (h3' : TermOutside 900 906 o')
    (e1 : Prov Γ (.eq xs xs')) (e2 : Prov Γ (.eq acc acc')) (e3 : Prov Γ (.eq o o'))
    (h : Prov Γ (RevAcc xs acc o)) : Prov Γ (RevAcc xs' acc' o') :=
  hornDerivable_congr_any revAccBody_valid (termOutside_tup3 h1 h2 h3) (termOutside_tup3 h1' h2' h3')
    (tup3_congr e1 e2 e3) h

theorem revAcc_nil {Γ : List Form} {acc : Term} (ha : TermBelow 800 acc) :
    Prov Γ (RevAcc .zero acc acc) := by
  refine horn_intro revAccBody_valid (termBelow_tup3 (termBelow_zero 800) ha ha) ?_
  rw [revAcc_eval_subst]
  refine orIL (exI_below hv0 acc _ (allBoundIn_eq _ _ _ _) ha ?_)
  rw [show (Form.eq (tup3 .zero acc acc) (tup3 .zero (.var hv0) (.var hv0))).subst hv0 acc =
      .eq (tup3 .zero acc acc) (tup3 .zero acc acc) by
    simp only [Form.subst, pairT_subst, Term.subst, ↓reduceIte,
      term_subst_of_not_free acc hv0 acc (termBelow_not_mem ha (by omega))]]
  exact eqRefl _

theorem revAcc_cons {Γ : List Form} {x xs acc out : Term}
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (RevAcc xs (consT x acc) out)) : Prov Γ (RevAcc (consT x xs) acc out) := by
  refine horn_intro revAccBody_valid (termBelow_tup3 (termBelow_consT hx hxs) ha ho) ?_
  rw [revAcc_eval_subst]
  refine orIR ?_
  refine exI_below hv0 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (revAcc_boundIn _ _ _))))) hx ?_
  rw [show (Form.ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
        (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)))))).subst hv0 x =
      .ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x (.var hv1)) (.var hv2) (.var hv3)))
        (RevAcc (.var hv1) (consT x (.var hv2)) (.var hv3))))) by
    simp only [Form.ex, Form.and, Form.subst,
      show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide, ↓reduceIte,
      consT_subst, pairT_subst, revAcc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free x hv0 x (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv0 x (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free acc hv0 x (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free out hv0 x (termBelow_not_mem ho (by omega))]]
  refine exI_below hv1 xs _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (revAcc_boundIn _ _ _)))) hxs ?_
  rw [show (Form.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x (.var hv1)) (.var hv2) (.var hv3)))
        (RevAcc (.var hv1) (consT x (.var hv2)) (.var hv3))))).subst hv1 xs =
      .ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x xs) (.var hv2) (.var hv3)))
        (RevAcc xs (consT x (.var hv2)) (.var hv3)))) by
    simp only [Form.ex, Form.and, Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
      consT_subst, pairT_subst, revAcc_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free x hv1 xs (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv1 xs (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free acc hv1 xs (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free out hv1 xs (termBelow_not_mem ho (by omega))]]
  refine exI_below hv2 acc _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (revAcc_boundIn _ _ _))) ha ?_
  rw [show (Form.ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x xs) (.var hv2) (.var hv3)))
        (RevAcc xs (consT x (.var hv2)) (.var hv3)))).subst hv2 acc =
      .ex hv3 (.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x xs) acc (.var hv3)))
        (RevAcc xs (consT x acc) (.var hv3))) by
    simp only [Form.ex, Form.and, Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
      consT_subst, pairT_subst, revAcc_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free x hv2 acc (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv2 acc (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free acc hv2 acc (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free out hv2 acc (termBelow_not_mem ho (by omega))]]
  refine exI_below hv3 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (revAcc_boundIn _ _ _)) ho ?_
  rw [show (Form.and
        (.eq (tup3 (consT x xs) acc out) (tup3 (consT x xs) acc (.var hv3)))
        (RevAcc xs (consT x acc) (.var hv3))).subst hv3 out =
      .and (.eq (tup3 (consT x xs) acc out) (tup3 (consT x xs) acc out)) (RevAcc xs (consT x acc) out) by
    simp only [Form.and, Form.subst, consT_subst, pairT_subst, revAcc_subst _ _ _ hv3 (Or.inl (by decide)),
      Term.subst, ↓reduceIte,
      term_subst_of_not_free x hv3 out (termBelow_not_mem hx (by omega)),
      term_subst_of_not_free xs hv3 out (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free acc hv3 out (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]]
  exact andI (eqRefl _) h

theorem revAcc_elim_nil {Γ : List Form} {acc out : Term}
    (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (RevAcc .zero acc out)) : Prov Γ (.eq out acc) := by
  have hClosed : Prov [] (.imp (RevAcc .zero acc out) (.eq out acc)) := by
    refine impI ?_
    have he := horn_elim revAccBody_valid (termBelow_tup3 (termBelow_zero 800) ha ho)
      (assumeHead (Γ := []) (p := RevAcc .zero acc out))
    rw [revAcc_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (RevAcc .zero acc out).freeVars ∧ z ∉ (Form.eq out acc).freeVars := fun z hz =>
      ⟨revAcc_not_free (by simp [Term.vars]) (termBelow_not_mem ha hz) (termBelow_not_mem ho hz),
       not_mem_freeVars_eq_pair (termBelow_not_mem ho hz) (termBelow_not_mem ha hz)⟩
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      let Δ0 := Form.eq (tup3 .zero acc out) (tup3 .zero (.var hv0) (.var hv0)) ::
        Form.ex hv0 (.eq (tup3 .zero acc out) (tup3 .zero (.var hv0) (.var hv0))) :: [RevAcc .zero acc out]
      have hi := tup3_inj (assumeHead : Prov Δ0 _)
      exact eqTrans (andER (andER hi)) (eqSymm (andEL (andER hi)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let Δ1 := Form.and (.eq (tup3 .zero acc out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
          (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)) ::
        Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 .zero acc out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)))))) :: [RevAcc .zero acc out]
      exact negE (cons_ne_zero (.var hv0) (.var hv1)) (eqSymm (andEL (tup3_inj (andEL (assumeHead : Prov Δ1 _)))))
  exact impE (ofDerives hClosed) h

theorem revAcc_elim_cons {Γ : List Form} {x xs acc out : Term}
    (hx : TermBelow 800 x) (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (RevAcc (consT x xs) acc out)) : Prov Γ (RevAcc xs (consT x acc) out) := by
  have hClosed : Prov [] (.imp (RevAcc (consT x xs) acc out) (RevAcc xs (consT x acc) out)) := by
    refine impI ?_
    have he := horn_elim revAccBody_valid (termBelow_tup3 (termBelow_consT hx hxs) ha ho)
      (assumeHead (Γ := []) (p := RevAcc (consT x xs) acc out))
    rw [revAcc_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (RevAcc (consT x xs) acc out).freeVars ∧ z ∉ (RevAcc xs (consT x acc) out).freeVars := fun z hz =>
      ⟨revAcc_not_free (termBelow_not_mem (termBelow_consT hx hxs) hz) (termBelow_not_mem ha hz) (termBelow_not_mem ho hz),
       revAcc_not_free (termBelow_not_mem hxs hz) (termBelow_not_mem (termBelow_consT hx ha) hz) (termBelow_not_mem ho hz)⟩
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      let Δ0 := Form.eq (tup3 (consT x xs) acc out) (tup3 .zero (.var hv0) (.var hv0)) ::
        Form.ex hv0 (.eq (tup3 (consT x xs) acc out) (tup3 .zero (.var hv0) (.var hv0))) :: [RevAcc (consT x xs) acc out]
      exact negE (cons_ne_zero x xs) (andEL (tup3_inj (assumeHead : Prov Δ0 _)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let Δ1 := Form.and (.eq (tup3 (consT x xs) acc out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
          (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)) ::
        Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup3 (consT x xs) acc out) (tup3 (consT (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                (RevAcc (.var hv1) (consT (.var hv0) (.var hv2)) (.var hv3)))))) :: [RevAcc (consT x xs) acc out]
      have hi := tup3_inj (andEL (assumeHead : Prov Δ1 _))
      have hxEq : Prov Δ1 (.eq (.var hv0) x) := eqSymm (andEL (cons_inj (andEL hi)))
      have hxsEq : Prov Δ1 (.eq (.var hv1) xs) := eqSymm (andER (cons_inj (andEL hi)))
      have haEq : Prov Δ1 (.eq (.var hv2) acc) := eqSymm (andEL (andER hi))
      have hoEq : Prov Δ1 (.eq (.var hv3) out) := eqSymm (andER (andER hi))
      exact revAcc_congr (termOutside_var_lt (by omega))
        (termOutside_consT (termOutside_var_lt (by omega)) (termOutside_var_lt (by omega)))
        (termOutside_var_lt (by omega))
        (termOutside_of_below (termBelow_mono (by omega) hxs))
        (termOutside_consT (termOutside_of_below (termBelow_mono (by omega) hx)) (termOutside_of_below (termBelow_mono (by omega) ha)))
        (termOutside_of_below (termBelow_mono (by omega) ho))
        hxsEq (cons_congr hxEq haEq) hoEq (andER (assumeHead : Prov Δ1 _))
  exact impE (ofDerives hClosed) h

theorem revAcc_total {Γ : List Form} (outVar : Nat) {xs acc : Term}
    (ho : outVar < 800) (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc)
    (ho_xs : outVar ∉ xs.vars) (ho_acc : outVar ∉ acc.vars)
    (hW : Prov Γ (IsWord xs)) : Prov Γ (.ex outVar (RevAcc xs acc (.var outVar))) := by
  let P : Form := .all 710 (.ex 711 (RevAcc (.var 700) (.var 710) (.var 711)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _)))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨hr, h11⟩, h10⟩
    rcases revAcc_freeVars _ _ _ z hr with h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.ex 711 (RevAcc s (.var 710) (.var 711))) := fun s => by
    simp only [P, Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      revAcc_subst (.var 700) (.var 710) (.var 711) 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (exI_below 711 (.var 710) _ (revAcc_boundIn _ _ _) (termBelow_var (by omega)) ?_)
      rw [revAcc_subst _ _ _ 711 (Or.inl (by decide))]
      simp only [Term.subst, ↓reduceIte, show (710 : Nat) ≠ 711 by decide]
      exact revAcc_nil (termBelow_var (by omega))
    · rw [hPsub (consT (.var 702) (.var 703))]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
          (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) ?_
      have hIH : Prov [P.subst 700 (.var 703), IsWord (.var 703)] (P.subst 700 (.var 703)) := assumeHead
      rw [hPsub] at hIH
      have hEx := allE 710 (consT (.var 702) (.var 710)) _
        (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _)))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))) hIH
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte,
        revAcc_subst (.var 703) (.var 710) (.var 711) 710 (Or.inl (by decide)), Term.subst] at hEx
      refine exE 711 (hFrC 711 (by omega)) (not_mem_freeVars_ex_self 711 _) hEx ?_
      exact exI_self 711 _ (revAcc_cons (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) assumeHead)
  have hInst := inst_closed_ex2 (Γ := Γ) 700 710 711 outVar (RevAcc (.var 700) (.var 710) (.var 711))
    xs acc (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) ho (revAcc_boundIn _ _ _)
    (revAcc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hxs ha ?_ hClosed hW
  · simp only [revAcc_subst _ _ _ 700 (Or.inl (by decide)), revAcc_subst _ _ _ 710 (Or.inl (by decide)),
      revAcc_subst _ _ _ 711 (Or.inl (by decide)), revAcc_subst _ _ _ 910 (Or.inr (by decide)),
      revAcc_subst _ _ _ 911 (Or.inr (by decide)), revAcc_subst _ _ _ 912 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 710 by decide,
      show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide,
      show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
      term_subst_of_not_free xs 911 acc (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free xs 912 (.var outVar) (termBelow_not_mem hxs (by omega)),
      term_subst_of_not_free acc 912 (.var outVar) (termBelow_not_mem ha (by omega))] at hInst
    exact hInst
  · simp only [revAcc_subst _ _ _ 700 (Or.inl (by decide)), revAcc_subst _ _ _ 710 (Or.inl (by decide)),
      revAcc_subst _ _ _ 711 (Or.inl (by decide)), revAcc_subst _ _ _ 910 (Or.inr (by decide)),
      revAcc_subst _ _ _ 911 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 710 by decide,
      show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide,
      show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
      term_subst_of_not_free xs 911 acc (termBelow_not_mem hxs (by omega))]
    exact revAcc_not_free ho_xs ho_acc (by simp [Term.vars]; omega)

theorem revAcc_unique {Γ : List Form} {xs acc o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord xs)) (h1 : Prov Γ (RevAcc xs acc o1)) (h2 : Prov Γ (RevAcc xs acc o2)) :
    Prov Γ (.eq o1 o2) := by
  let core (x a r1 r2 : Term) : Form := .imp (RevAcc x a r1) (.imp (RevAcc x a r2) (.eq r1 r2))
  let P : Form := .all 710 (.all 711 (.all 712 (core (.var 700) (.var 710) (.var 711) (.var 712))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
  have hPfree : FormBelow 701 P := by
    intro z hz
    simp only [P, core, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨hA | hB | hE, h12⟩, h11⟩, h10⟩
    · rcases revAcc_freeVars _ _ _ z hA with h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases revAcc_freeVars _ _ _ z hB with h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at hE; rcases hE with rfl | rfl <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (core s (.var 710) (.var 711) (.var 712)))) := fun s => by
    simp only [P, core, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, revAcc_subst _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 700)) (core (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    have hW := word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
        (allI 712 (freshInCtx_nil _) (impI ?_))))
      exact allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW)) assumeHead)))
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI ?_))))
      let Δ0 := [RevAcc .zero (.var 710) (.var 712), RevAcc .zero (.var 710) (.var 711)]
      exact eqTrans (revAcc_elim_nil (termBelow_var (by omega)) (termBelow_var (by omega)) (weakHead assumeHead : Prov Δ0 _))
        (eqSymm (revAcc_elim_nil (termBelow_var (by omega)) (termBelow_var (by omega)) (assumeHead : Prov Δ0 _)))
    · rw [hPsub (consT (.var 702) (.var 703))]
      have hFrC : ∀ u, 710 ≤ u → FreshInCtx u [P.subst 700 (.var 703), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (formBelow_not_mem (N := 704) (formBelow_subst (N := 704) (x := 700) (s := .var 703)
          (fun z hz => Or.inl (Nat.lt_trans (hPfree z hz) (by omega))) (termBelow_var (by omega))) (by omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFrC 710 (by omega)) (allI 711 (hFrC 711 (by omega)) (allI 712 (hFrC 712 (by omega)) (impI (impI ?_))))
      let Δ := [RevAcc (consT (.var 702) (.var 703)) (.var 710) (.var 712),
                RevAcc (consT (.var 702) (.var 703)) (.var 710) (.var 711),
                P.subst 700 (.var 703), IsWord (.var 703)]
      have hr1 : Prov Δ (RevAcc (.var 703) (consT (.var 702) (.var 710)) (.var 711)) :=
        revAcc_elim_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (weakHead assumeHead)
      have hr2 : Prov Δ (RevAcc (.var 703) (consT (.var 702) (.var 710)) (.var 712)) :=
        revAcc_elim_cons (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) assumeHead
      have hIH : Prov Δ (P.subst 700 (.var 703)) := weakHead (weakHead assumeHead)
      rw [hPsub] at hIH
      have hIH1 := allE 710 (consT (.var 702) (.var 710)) _
        (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (revAcc_boundIn _ _ _)) (allBoundIn_eq _ _ _ _)))))
          (termBelow_consT (termBelow_var (by omega)) (termBelow_var (by omega)))) hIH
      simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
        show (703 : Nat) ≠ 710 by decide, ↓reduceIte, revAcc_subst _ _ _ 710 (Or.inl (by decide)), Term.subst] at hIH1
      exact impE (impE (allE_self 712 _ (allE_self 711 _ hIH1)) hr1) hr2
  have hInst := inst_closed4 (Γ := Γ) 700 710 711 712
    (.imp (IsWord (.var 700)) (core (.var 700) (.var 710) (.var 711) (.var 712)))
    xs acc o1 o2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (revAcc_boundIn _ _ _)
      (allBoundIn_imp (revAcc_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
    hxs ha ho1 ho2 hClosed
  have hS : ∀ (a b c d : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term),
      (Form.imp (IsWord a) (core a b c d)).subst x s =
      .imp (IsWord (a.subst x s)) (core (a.subst x s) (b.subst x s) (c.subst x s) (d.subst x s)) :=
    fun _ _ _ _ _ hx _ => by simp only [core, Form.subst, isWord_subst _ _ hx, revAcc_subst _ _ _ _ hx]
  rw [hS _ _ _ _ 700 (Or.inl (by decide)), hS _ _ _ _ 710 (Or.inl (by decide)),
      hS _ _ _ _ 711 (Or.inl (by decide)), hS _ _ _ _ 712 (Or.inl (by decide)),
      hS _ _ _ _ 910 (Or.inr (by decide)), hS _ _ _ _ 911 (Or.inr (by decide)),
      hS _ _ _ _ 912 (Or.inr (by decide)), hS _ _ _ _ 913 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 711 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 912 by decide,
    term_subst_of_not_free xs 911 acc (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 912 o1 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 913 o2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc 912 o1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free acc 913 o2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free o1 913 o2 (termBelow_not_mem ho1 (by omega))] at hInst
  exact impE (impE (impE hInst hW) h1) h2

/-! ## 1b. Functional Instantiation & Induction Combinators (Variable Band `< 800` / Bound `[800, 906)`) -/

abbrev tbv (v : Nat) (h : v < 800 := by decide) : TermBelow 800 (.var v) := termBelow_var h
abbrev tb0 : TermBelow 800 .zero := termBelow_zero 800
abbrev to900 {t : Term} (ht : TermBelow 800 t) : TermOutside 900 906 t :=
  termOutside_of_below (termBelow_mono (by omega) ht)
abbrev to900v (v : Nat) (h : v < 900 := by decide) : TermOutside 900 906 (.var v) :=
  termOutside_var_lt h

theorem not_mem_consT {v : Nat} {a b : Term} (ha : v ∉ a.vars) (hb : v ∉ b.vars) :
    v ∉ (consT a b).vars := fun hm => by
  have hp := (pairT_vars (.succ a) (.succ b) v).mp (by simpa [consT, Term.vars] using hm)
  rcases hp with h | h <;> simp [Term.vars] at h
  · exact ha h
  · exact hb h

theorem inst_closed_fn1 {Γ : List Form} (f : Term → Form)
    (hB : ∀ a, AllBoundIn 800 906 (f a))
    (hSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (f a).subst v s = f (a.subst v s))
    {t1 : Term} (ht1 : TermBelow 800 t1)
    (h : Prov [] (.all 700 (f (.var 700)))) :
    Prov Γ (f t1) := by
  have hI := inst_closed1 (Γ := Γ) 700 (f (.var 700)) t1 (hB _) ht1 h
  rw [hSub _ 700 (Or.inl (by decide))] at hI
  simpa only [Term.subst, ↓reduceIte] using hI

theorem inst_closed_fn2 {Γ : List Form} (f : Term → Term → Form)
    (hB : ∀ a b, AllBoundIn 800 906 (f a b))
    (hSub : ∀ a b v, (v < 800 ∨ 906 ≤ v) → ∀ s, (f a b).subst v s = f (a.subst v s) (b.subst v s))
    {t1 t2 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (h : Prov [] (.all 700 (.all 710 (f (.var 700) (.var 710))))) :
    Prov Γ (f t1 t2) := by
  have hI := inst_closed2 (Γ := Γ) 700 710 (f (.var 700) (.var 710)) t1 t2
    (by decide) (by decide) (hB _ _) ht1 ht2 h
  rw [hSub _ _ 700 (Or.inl (by decide)), hSub _ _ 710 (Or.inl (by decide)),
      hSub _ _ 910 (Or.inr (by decide)), hSub _ _ 911 (Or.inr (by decide))] at hI
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (910 : Nat) ≠ 710 by decide,
    show (911 : Nat) ≠ 910 by decide,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] at hI
  exact hI

theorem inst_closed_fn3 {Γ : List Form} (f : Term → Term → Term → Form)
    (hB : ∀ a b c, AllBoundIn 800 906 (f a b c))
    (hSub : ∀ a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c).subst v s = f (a.subst v s) (b.subst v s) (c.subst v s))
    {t1 t2 t3 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (h : Prov [] (.all 700 (.all 710 (.all 711 (f (.var 700) (.var 710) (.var 711)))))) :
    Prov Γ (f t1 t2 t3) := by
  have hI := inst_closed3 (Γ := Γ) 700 710 711 (f (.var 700) (.var 710) (.var 711)) t1 t2 t3
    (by decide) (by decide) (by decide) (by decide) (by decide) (hB _ _ _) ht1 ht2 ht3 h
  rw [hSub _ _ _ 700 (Or.inl (by decide)), hSub _ _ _ 710 (Or.inl (by decide)),
      hSub _ _ _ 711 (Or.inl (by decide)),
      hSub _ _ _ 910 (Or.inr (by decide)), hSub _ _ _ 911 (Or.inr (by decide)),
      hSub _ _ _ 912 (Or.inr (by decide))] at hI
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 710 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 911 by decide,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega))] at hI
  exact hI

theorem inst_closed_fn4 {Γ : List Form} (f : Term → Term → Term → Term → Form)
    (hB : ∀ a b c d, AllBoundIn 800 906 (f a b c d))
    (hSub : ∀ a b c d v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c d).subst v s = f (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    {t1 t2 t3 t4 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4)
    (h : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (f (.var 700) (.var 710) (.var 711) (.var 712))))))) :
    Prov Γ (f t1 t2 t3 t4) := by
  have hI := inst_closed4 (Γ := Γ) 700 710 711 712 (f (.var 700) (.var 710) (.var 711) (.var 712))
    t1 t2 t3 t4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (hB _ _ _ _) ht1 ht2 ht3 ht4 h
  rw [hSub _ _ _ _ 700 (Or.inl (by decide)), hSub _ _ _ _ 710 (Or.inl (by decide)),
      hSub _ _ _ _ 711 (Or.inl (by decide)), hSub _ _ _ _ 712 (Or.inl (by decide)),
      hSub _ _ _ _ 910 (Or.inr (by decide)), hSub _ _ _ _ 911 (Or.inr (by decide)),
      hSub _ _ _ _ 912 (Or.inr (by decide)), hSub _ _ _ _ 913 (Or.inr (by decide))] at hI
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 711 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 912 by decide,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 913 t4 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 913 t4 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 913 t4 (termBelow_not_mem ht3 (by omega))] at hI
  exact hI

theorem inst_closed_fn5 {Γ : List Form} (f : Term → Term → Term → Term → Term → Form)
    (hB : ∀ a b c d e, AllBoundIn 800 906 (f a b c d e))
    (hSub : ∀ a b c d e v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (f a b c d e).subst v s = f (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) (e.subst v s))
    {t1 t2 t3 t4 t5 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5)
    (h : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (f (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))))) :
    Prov Γ (f t1 t2 t3 t4 t5) := by
  have hI := inst_closed5 (Γ := Γ) 700 710 711 712 713
    (f (.var 700) (.var 710) (.var 711) (.var 712) (.var 713))
    t1 t2 t3 t4 t5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (hB _ _ _ _ _) ht1 ht2 ht3 ht4 ht5 h
  rw [hSub _ _ _ _ _ 700 (Or.inl (by decide)), hSub _ _ _ _ _ 710 (Or.inl (by decide)),
      hSub _ _ _ _ _ 711 (Or.inl (by decide)), hSub _ _ _ _ _ 712 (Or.inl (by decide)),
      hSub _ _ _ _ _ 713 (Or.inl (by decide)),
      hSub _ _ _ _ _ 910 (Or.inr (by decide)), hSub _ _ _ _ _ 911 (Or.inr (by decide)),
      hSub _ _ _ _ _ 912 (Or.inr (by decide)), hSub _ _ _ _ _ 913 (Or.inr (by decide)),
      hSub _ _ _ _ _ 914 (Or.inr (by decide))] at hI
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
    show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 712 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 713 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 713 by decide,
    show (912 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 713 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 913 by decide,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 913 t4 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t1 914 t5 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 913 t4 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t2 914 t5 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 913 t4 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t3 914 t5 (termBelow_not_mem ht3 (by omega)),
    term_subst_of_not_free t4 914 t5 (termBelow_not_mem ht4 (by omega))] at hI
  exact hI

/-- Instantiate `∀ 710, G (.var 710)` at ANY `TermBelow 800 t1` in ANY context `Γ`. -/
theorem inst_all_fn1 {Γ : List Form} (G : Term → Form)
    (hB : ∀ a, AllBoundIn 800 906 (G a))
    (hSub : ∀ a v, ((710 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s, (G a).subst v s = G (a.subst v s))
    {t1 : Term} (ht1 : TermBelow 800 t1)
    (h : Prov Γ (.all 710 (G (.var 710)))) :
    Prov Γ (G t1) := by
  have hI := allE_below (lo := 800) (hi := 906) 710 t1 (G (.var 710)) (hB _) ht1 h
  rw [hSub _ 710 (Or.inl ⟨by decide, by decide⟩)] at hI
  simpa only [Term.subst, ↓reduceIte] using hI

/-- Instantiate `∀ 710 711, G (.var 710) (.var 711)` at ANY `TermBelow 800 t1 t2` in ANY context `Γ`. -/
theorem inst_all_fn2 {Γ : List Form} (G : Term → Term → Form)
    (hB : ∀ a b, AllBoundIn 800 906 (G a b))
    (hFV : FormBelow 800 (G (.var 710) (.var 711)))
    (hSub : ∀ a b v, ((710 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s, (G a b).subst v s = G (a.subst v s) (b.subst v s))
    {t1 t2 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (h : Prov Γ (.all 710 (.all 711 (G (.var 710) (.var 711))))) :
    Prov Γ (G t1 t2) := by
  let H := Form.all 710 (.all 711 (G (.var 710) (.var 711)))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.freeVars, List.mem_filter] at hm
      exact Nat.lt_asymm (hFV u hm.1.1) (by omega)) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.all 910 (.all 911 (G (.var 910) (.var 911))))) := by
    refine impI (allI 910 (hFr 910 (by omega)) (allI 911 (hFr 911 (by omega)) ?_))
    have e1 := allE_ge906 (lo := 0) 710 910 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))) (by omega) (assumeHead : Prov [H] H)
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 800) 711 911 _ (hB _ _) (by omega) e1
    simpa only [hSub _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst, show (910 : Nat) ≠ 711 by decide, ↓reduceIte] using e2
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) h
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))) ht1 hHigh
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 906) 911 t2 _ (hB _ _) ht2 i1
  rw [hSub _ _ 911 (Or.inr (by decide))] at i2
  simpa only [Term.subst, ↓reduceIte, term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] using i2

/-- Instantiate `∀ 710 711 712, G (.var 710) (.var 711) (.var 712)` at ANY `TermBelow 800` in ANY `Γ`. -/
theorem inst_all_fn3 {Γ : List Form} (G : Term → Term → Term → Form)
    (hB : ∀ a b c, AllBoundIn 800 906 (G a b c))
    (hFV : FormBelow 800 (G (.var 710) (.var 711) (.var 712)))
    (hSub : ∀ a b c v, ((710 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (G a b c).subst v s = G (a.subst v s) (b.subst v s) (c.subst v s))
    {t1 t2 t3 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2) (ht3 : TermBelow 800 t3)
    (h : Prov Γ (.all 710 (.all 711 (.all 712 (G (.var 710) (.var 711) (.var 712)))))) :
    Prov Γ (G t1 t2 t3) := by
  let H := Form.all 710 (.all 711 (.all 712 (G (.var 710) (.var 711) (.var 712))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.freeVars, List.mem_filter] at hm
      exact Nat.lt_asymm (hFV u hm.1.1.1) (by omega)) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.all 910 (.all 911 (.all 912 (G (.var 910) (.var 911) (.var 912)))))) := by
    refine impI (allI 910 (hFr 910 (by omega)) (allI 911 (hFr 911 (by omega)) (allI 912 (hFr 912 (by omega)) ?_)))
    have e1 := allE_ge906 (lo := 0) 710 910 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _)))) (by omega) (assumeHead : Prov [H] H)
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 711 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) (by omega) e1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 711 by decide, ↓reduceIte,
      hSub _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 800) 712 912 _ (hB _ _ _) (by omega) e2
    simpa only [hSub _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, ↓reduceIte] using e3
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) h
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _)))) ht1 hHigh
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 906) 912 t3 _ (hB _ _ _) ht3 i2
  rw [hSub _ _ _ 912 (Or.inr (by decide))] at i3
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega))] using i3

/-- Instantiate `∀ 710 711 712 713, G` at ANY `TermBelow 800` in ANY `Γ`. -/
theorem inst_all_fn4 {Γ : List Form} (G : Term → Term → Term → Term → Form)
    (hB : ∀ a b c d, AllBoundIn 800 906 (G a b c d))
    (hFV : FormBelow 800 (G (.var 710) (.var 711) (.var 712) (.var 713)))
    (hSub : ∀ a b c d v, ((710 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (G a b c d).subst v s = G (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    {t1 t2 t3 t4 : Term} (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4)
    (h : Prov Γ (.all 710 (.all 711 (.all 712 (.all 713 (G (.var 710) (.var 711) (.var 712) (.var 713))))))) :
    Prov Γ (G t1 t2 t3 t4) := by
  let H := Form.all 710 (.all 711 (.all 712 (.all 713 (G (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.freeVars, List.mem_filter] at hm
      exact Nat.lt_asymm (hFV u hm.1.1.1.1) (by omega)) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.all 910 (.all 911 (.all 912 (.all 913 (G (.var 910) (.var 911) (.var 912) (.var 913))))))) := by
    refine impI (allI 910 (hFr 910 (by omega)) (allI 911 (hFr 911 (by omega))
      (allI 912 (hFr 912 (by omega)) (allI 913 (hFr 913 (by omega)) ?_))))
    have e1 := allE_ge906 (lo := 0) 710 910 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))))
      (by omega) (assumeHead : Prov [H] H)
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (713 : Nat) ≠ 710 by decide, ↓reduceIte, hSub _ _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 711 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))) (by omega) e1
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
      show (910 : Nat) ≠ 711 by decide, ↓reduceIte, hSub _ _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 0) 712 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))) (by omega) e2
    simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 712 by decide,
      show (911 : Nat) ≠ 712 by decide, ↓reduceIte, hSub _ _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE_ge906 (lo := 800) 713 913 _ (hB _ _ _ _) (by omega) e3
    simpa only [hSub _ _ _ _ 713 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 713 by decide, ↓reduceIte] using e4
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) h
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))))) ht1 hHigh
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, ↓reduceIte, hSub _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 t2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))) ht2 i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 911 t2 (termBelow_not_mem ht1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 t3 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))) ht3 i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
    hSub _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free t1 912 t3 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 912 t3 (termBelow_not_mem ht2 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 906) 913 t4 _ (hB _ _ _ _) ht4 i3
  rw [hSub _ _ _ _ 913 (Or.inr (by decide))] at i4
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free t1 913 t4 (termBelow_not_mem ht1 (by omega)),
    term_subst_of_not_free t2 913 t4 (termBelow_not_mem ht2 (by omega)),
    term_subst_of_not_free t3 913 t4 (termBelow_not_mem ht3 (by omega))] using i4

/-- Word induction combinator (0 extra args): proves `F xs` for any `TermBelow 800 xs` with `IsWord xs`. -/
theorem word_ind_fn0 {Γ : List Form} (F : Term → Form)
    (hB : ∀ x, AllBoundIn 800 906 (F x))
    (hFV : ∀ x z, z ∈ (F x).freeVars → z ∈ x.vars)
    (hSub : ∀ x v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x).subst v s = F (x.subst v s))
    (hZero : Prov [] (F .zero))
    (hCons : Prov [F (.var 703), IsWord (.var 703)] (F (consT (.var 702) (.var 703))))
    {xs : Term} (hxs : TermBelow 800 xs) (hW : Prov Γ (IsWord xs)) :
    Prov Γ (F xs) := by
  let P := F (.var 700)
  have hPbound : AllBoundIn 710 906 P := allBoundIn_mono (by omega) (by omega) (hB _)
  have hPfree : FormBelow 701 P := fun z hz => by
    have := hFV _ z hz; simp [Term.vars] at this; omega
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) (F (.var 700)))) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [show P.subst 700 .zero = F .zero by rw [hSub _ 700 (Or.inl (by decide))]; simp [Term.subst]]
      exact hZero
    · rw [show P.subst 700 (consT (.var 702) (.var 703)) = F (consT (.var 702) (.var 703)) by
            rw [hSub _ 700 (Or.inl (by decide))]; simp [Term.subst],
          show P.subst 700 (.var 703) = F (.var 703) by
            rw [hSub _ 700 (Or.inl (by decide))]; simp [Term.subst]]
      exact hCons
  have hInst := inst_closed_fn1 (Γ := Γ) (fun x => .imp (IsWord x) (F x))
    (fun x => allBoundIn_imp (isWord_boundIn x) (hB x))
    (fun x v hv s => by simp only [Form.subst, isWord_subst x v (hv.imp (by omega) id), hSub x v hv s])
    hxs hClosed
  exact impE hInst hW

/-- Word induction combinator (1 extra arg): proves `F xs a` for any `TermBelow 800 xs a` with `IsWord xs`. -/
theorem word_ind_fn1 {Γ : List Form} (F : Term → Term → Form)
    (hB : ∀ x a, AllBoundIn 800 906 (F x a))
    (hFV : ∀ x a z, z ∈ (F x a).freeVars → z ∈ x.vars ∨ z ∈ a.vars)
    (hSub : ∀ x a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x a).subst v s = F (x.subst v s) (a.subst v s))
    (hZero : Prov [] (F .zero (.var 710)))
    (hCons : Prov [.all 710 (F (.var 703) (.var 710)), IsWord (.var 703)]
                  (F (consT (.var 702) (.var 703)) (.var 710)))
    {xs a : Term} (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hW : Prov Γ (IsWord xs)) :
    Prov Γ (F xs a) := by
  let P := Form.all 710 (F (.var 700) (.var 710))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ z hz.1 with h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (F s (.var 710)) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) hZero
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : FreshInCtx 710 [.all 710 (F (.var 703) (.var 710)), IsWord (.var 703)] :=
        freshInCtx_cons (not_mem_freeVars_all_self 710 _)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      exact allI 710 hFr hCons
  have hClosed : Prov [] (.all 700 (.all 710 (.imp (IsWord (.var 700)) (F (.var 700) (.var 710))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI ?_))
    exact allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead)
  have hInst := inst_closed_fn2 (Γ := Γ) (fun x a => .imp (IsWord x) (F x a))
    (fun x a => allBoundIn_imp (isWord_boundIn x) (hB x a))
    (fun x a v hv s => by simp only [Form.subst, isWord_subst x v (hv.imp (by omega) id), hSub x a v hv s])
    hxs ha hClosed
  exact impE hInst hW

/-- Word induction combinator (2 extra args): proves `F xs a b` for any `TermBelow 800`. -/
theorem word_ind_fn2 {Γ : List Form} (F : Term → Term → Term → Form)
    (hB : ∀ x a b, AllBoundIn 800 906 (F x a b))
    (hFV : ∀ x a b z, z ∈ (F x a b).freeVars → z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ b.vars)
    (hSub : ∀ x a b v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x a b).subst v s = F (x.subst v s) (a.subst v s) (b.subst v s))
    (hZero : Prov [] (F .zero (.var 710) (.var 711)))
    (hCons : Prov [.all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
                  (F (consT (.var 702) (.var 703)) (.var 710) (.var 711)))
    {xs a b : Term} (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hW : Prov Γ (IsWord xs)) :
    Prov Γ (F xs a b) := by
  let P := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _)))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ _ z hz.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (F s (.var 710) (.var 711))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) hZero)
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) hCons)
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.imp (IsWord (.var 700)) (F (.var 700) (.var 710) (.var 711)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    exact allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead))
  have hInst := inst_closed_fn3 (Γ := Γ) (fun x a b => .imp (IsWord x) (F x a b))
    (fun x a b => allBoundIn_imp (isWord_boundIn x) (hB x a b))
    (fun x a b v hv s => by simp only [Form.subst, isWord_subst x v (hv.imp (by omega) id), hSub x a b v hv s])
    hxs ha hb hClosed
  exact impE hInst hW

/-- Word induction combinator (3 extra args): proves `F xs a b c` for any `TermBelow 800`. -/
theorem word_ind_fn3 {Γ : List Form} (F : Term → Term → Term → Term → Form)
    (hB : ∀ x a b c, AllBoundIn 800 906 (F x a b c))
    (hFV : ∀ x a b c z, z ∈ (F x a b c).freeVars → z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars)
    (hSub : ∀ x a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x a b c).subst v s = F (x.subst v s) (a.subst v s) (b.subst v s) (c.subst v s))
    (hZero : Prov [] (F .zero (.var 710) (.var 711) (.var 712)))
    (hCons : Prov [.all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)]
                  (F (consT (.var 702) (.var 703)) (.var 710) (.var 711) (.var 712)))
    {xs a b c : Term} (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hW : Prov Γ (IsWord xs)) :
    Prov Γ (F xs a b c) := by
  let P := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ _ _ z hz.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (F s (.var 710) (.var 711) (.var 712)))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) hZero))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) hCons))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.imp (IsWord (.var 700)) (F (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI ?_))))
    exact allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead)))
  have hInst := inst_closed_fn4 (Γ := Γ) (fun x a b c => .imp (IsWord x) (F x a b c))
    (fun x a b c => allBoundIn_imp (isWord_boundIn x) (hB x a b c))
    (fun x a b c v hv s => by simp only [Form.subst, isWord_subst x v (hv.imp (by omega) id), hSub x a b c v hv s])
    hxs ha hb hc hClosed
  exact impE hInst hW

/-- Word induction combinator (4 extra args): proves `F xs a b c d` for any `TermBelow 800`. -/
theorem word_ind_fn4 {Γ : List Form} (F : Term → Term → Term → Term → Term → Form)
    (hB : ∀ x a b c d, AllBoundIn 800 906 (F x a b c d))
    (hFV : ∀ x a b c d z, z ∈ (F x a b c d).freeVars → z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars)
    (hSub : ∀ x a b c d v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x a b c d).subst v s = F (x.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s))
    (hZero : Prov [] (F .zero (.var 710) (.var 711) (.var 712) (.var 713)))
    (hCons : Prov [.all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)]
                  (F (consT (.var 702) (.var 703)) (.var 710) (.var 711) (.var 712) (.var 713)))
    {xs a b c d : Term} (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hc : TermBelow 800 c) (hd : TermBelow 800 d) (hW : Prov Γ (IsWord xs)) :
    Prov Γ (F xs a b c d) := by
  let P := Form.all 710 (.all 711 (.all 712 (.all 713 (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _)))))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ _ _ _ z hz.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (.all 713 (F s (.var 710) (.var 711) (.var 712) (.var 713))))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      exact allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) hZero)))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ _ _ u hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) (allI 713 (hFr 713 (by omega)) hCons)))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.imp (IsWord (.var 700)) (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI ?_)))))
    exact allE_self 713 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead))))
  have hInst := inst_closed_fn5 (Γ := Γ) (fun x a b c d => .imp (IsWord x) (F x a b c d))
    (fun x a b c d => allBoundIn_imp (isWord_boundIn x) (hB x a b c d))
    (fun x a b c d v hv s => by simp only [Form.subst, isWord_subst x v (hv.imp (by omega) id), hSub x a b c d v hv s])
    hxs ha hb hc hd hClosed
  exact impE hInst hW

/-- Nat induction combinator (0 extra args): proves `F n` for any `TermBelow 800 n`. -/
theorem nat_ind_fn0 {Γ : List Form} (F : Term → Form)
    (hB : ∀ n, AllBoundIn 800 906 (F n))
    (hSub : ∀ n v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n).subst v s = F (n.subst v s))
    (hZero : Prov [] (F .zero))
    (hSucc : Prov [F (.var 700)] (F (.succ (.var 700))))
    {n : Term} (hn : TermBelow 800 n) : Prov Γ (F n) := by
  have hClosed : Prov [] (.all 700 (F (.var 700))) := by
    refine indOn 700 (F (.var 700)) (freshInCtx_nil _) ?_ ?_
    · rw [hSub _ 700 (Or.inl (by decide))]; simpa [Term.subst] using hZero
    · rw [hSub _ 700 (Or.inl (by decide))]; simpa [Term.subst] using hSucc
  exact inst_closed_fn1 F hB hSub hn hClosed

/-- Nat induction combinator (1 extra arg): proves `F n a` for any `TermBelow 800 n a`. -/
theorem nat_ind_fn1 {Γ : List Form} (F : Term → Term → Form)
    (hB : ∀ n a, AllBoundIn 800 906 (F n a))
    (hSub : ∀ n a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n a).subst v s = F (n.subst v s) (a.subst v s))
    (hZero : Prov [] (F .zero (.var 710)))
    (hSucc : Prov [.all 710 (F (.var 700) (.var 710))] (F (.succ (.var 700)) (.var 710)))
    {n a : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) : Prov Γ (F n a) := by
  let P := Form.all 710 (F (.var 700) (.var 710))
  have hPsub : ∀ s, P.subst 700 s = .all 710 (F s (.var 710)) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ 700 (Or.inl (by decide)), Term.subst]
  have hClosed : Prov [] (.all 700 (.all 710 (F (.var 700) (.var 710)))) := by
    refine indOn 700 P (freshInCtx_nil _) ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) hZero
    · rw [hPsub]
      exact allI 710 (freshInCtx_cons (not_mem_freeVars_all_self 710 _) (freshInCtx_nil _)) hSucc
  exact inst_closed_fn2 F hB hSub hn ha hClosed

/-- Nat induction combinator (2 extra args): proves `F n a b` for any `TermBelow 800`. -/
theorem nat_ind_fn2 {Γ : List Form} (F : Term → Term → Term → Form)
    (hB : ∀ n a b, AllBoundIn 800 906 (F n a b))
    (hFV : ∀ n a b z, z ∈ (F n a b).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars)
    (hSub : ∀ n a b v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s))
    (hZero : Prov [] (F .zero (.var 710) (.var 711)))
    (hSucc : Prov [.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))]
                  (F (.succ (.var 700)) (.var 710) (.var 711)))
    {n a b : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (F n a b) := by
  let P := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (F s (.var 710) (.var 711))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hFr : ∀ u, 710 ≤ u → FreshInCtx u [P] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
      rcases hFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711))))) := by
    refine indOn 700 P (freshInCtx_nil _) ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) hZero)
    · rw [hPsub]; exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) hSucc)
  exact inst_closed_fn3 F hB hSub hn ha hb hClosed

/-- Nat induction combinator (3 extra args): proves `F n a b c` for any `TermBelow 800`. -/
theorem nat_ind_fn3 {Γ : List Form} (F : Term → Term → Term → Term → Form)
    (hB : ∀ n a b c, AllBoundIn 800 906 (F n a b c))
    (hFV : ∀ n a b c z, z ∈ (F n a b c).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars)
    (hSub : ∀ n a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b c).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s))
    (hZero : Prov [] (F .zero (.var 710) (.var 711) (.var 712)))
    (hSucc : Prov [.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))]
                  (F (.succ (.var 700)) (.var 710) (.var 711) (.var 712)))
    {n a b c : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c) :
    Prov Γ (F n a b c) := by
  let P := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (F s (.var 710) (.var 711) (.var 712)))) := fun s => by
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hFr : ∀ u, 710 ≤ u → FreshInCtx u [P] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
      rcases hFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712)))))) := by
    refine indOn 700 P (freshInCtx_nil _) ?_ ?_
    · rw [hPsub]; exact allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) hZero))
    · rw [hPsub]; exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) hSucc))
  exact inst_closed_fn4 F hB hSub hn ha hb hc hClosed

/-- Instantiate a strong-IH `.bAll 709 (.var 700) (F (.var 709))` at any `TermBelow 800 k` with `k < .var 700`. -/
theorem inst_ball_fn0 {Γ : List Form} (F : Term → Form)
    (hB : ∀ n, AllBoundIn 800 906 (F n))
    (hSub : ∀ n v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s, (F n).subst v s = F (n.subst v s))
    {k : Term} (hk : TermBelow 800 k)
    (hIH : Prov Γ (.bAll 709 (.var 700) (F (.var 709))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k) := by
  have hE := bAllE 709 (.var 700) k (F (.var 709)) (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 906) (hB _) hk) hIH hlt
  rw [hSub _ 709 (Or.inl ⟨by decide, by decide⟩)] at hE
  simpa only [Term.subst, ↓reduceIte] using hE

/-- Instantiate a strong-IH `.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))` at any `TermBelow 800 k a`. -/
theorem inst_ball_fn1 {Γ : List Form} (F : Term → Term → Form)
    (hB : ∀ n a, AllBoundIn 800 906 (F n a))
    (hFV : ∀ n a z, z ∈ (F n a).freeVars → z ∈ n.vars ∨ z ∈ a.vars)
    (hSub : ∀ n a v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s, (F n a).subst v s = F (n.subst v s) (a.subst v s))
    {k a : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k a) := by
  let H := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | hf
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ u hf.1 with h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 910 (.var 700) (.all 911 (F (.var 910) (.var 911))))) := by
    refine impI (bAllI 910 (.var 700) (hFr 910 (by omega))
      (allI 911 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 911 (by omega))) ?_))
    have e1 := bAllE 709 (.var 700) (.var 910) _ (by simp [Term.vars])
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _)))
        (termOutside_var_ge (by omega)))
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, ↓reduceIte,
      hSub _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 800) 710 911 _ (hB _ _) (by omega) e1
    simpa only [hSub _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst, show (910 : Nat) ≠ 710 by decide, ↓reduceIte] using e2
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) hIH
  have i1 := bAllE 910 (.var 700) k (.all 911 (F (.var 910) (.var 911))) (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))) hk) hHigh hlt
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 906) 911 a _ (hB _ _) ha i1
  rw [hSub _ _ 911 (Or.inr (by decide))] at i2
  simpa only [Term.subst, ↓reduceIte, term_subst_of_not_free k 911 a (termBelow_not_mem hk (by omega))] using i2

/-- Instantiate a strong-IH `.bAll 709 (.var 700) (.all 710 (.all 711 (F ...)))` at any `TermBelow 800 k a b`. -/
theorem inst_ball_fn2 {Γ : List Form} (F : Term → Term → Term → Form)
    (hB : ∀ n a b, AllBoundIn 800 906 (F n a b))
    (hFV : ∀ n a b z, z ∈ (F n a b).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars)
    (hSub : ∀ n a b v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (F n a b).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s))
    {k a b : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k a b) := by
  let H := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | hf
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ _ u hf.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 910 (.var 700) (.all 911 (.all 912 (F (.var 910) (.var 911) (.var 912)))))) := by
    refine impI (bAllI 910 (.var 700) (hFr 910 (by omega))
      (allI 911 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 911 (by omega)))
        (allI 912 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 912 (by omega))) ?_)))
    have e1 := bAllE 709 (.var 700) (.var 910) _ (by simp [Term.vars])
      (safe_of_boundIn_outside (lo := 0) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))))
        (termOutside_var_ge (by omega)))
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide, ↓reduceIte,
      hSub _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) (by omega) e1
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
      hSub _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 800) 711 912 _ (hB _ _ _) (by omega) e2
    simpa only [hSub _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte] using e3
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) hIH
  have i1 := bAllE 910 (.var 700) k (.all 911 (.all 912 (F (.var 910) (.var 911) (.var 912)))) (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _)))) hk) hHigh hlt
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
    hSub _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _))) ha i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 911 a (termBelow_not_mem hk (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 906) 912 b _ (hB _ _ _) hb i2
  rw [hSub _ _ _ 912 (Or.inr (by decide))] at i3
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free k 912 b (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 912 b (termBelow_not_mem ha (by omega))] using i3

/-- Instantiate a strong-IH `.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F ...))))` at any `TermBelow 800`. -/
theorem inst_ball_fn3 {Γ : List Form} (F : Term → Term → Term → Term → Form)
    (hB : ∀ n a b c, AllBoundIn 800 906 (F n a b c))
    (hFV : ∀ n a b c z, z ∈ (F n a b c).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars)
    (hSub : ∀ n a b c v, ((709 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (F n a b c).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s))
    {k a b c : Term} (hk : TermBelow 800 k) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hIH : Prov Γ (.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))))
    (hlt : Prov Γ (.lt k (.var 700))) : Prov Γ (F k a b c) := by
  let H := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
  have hFr : ∀ u, 910 ≤ u → FreshInCtx u [H] := fun u hu =>
    freshInCtx_cons (by
      intro hm; simp only [H, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm.1 with hlt' | hf
      · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
      · rcases hFV _ _ _ _ u hf.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
  have hBounce : Prov [] (.imp H (.bAll 910 (.var 700) (.all 911 (.all 912 (.all 913 (F (.var 910) (.var 911) (.var 912) (.var 913))))))) := by
    refine impI (bAllI 910 (.var 700) (hFr 910 (by omega))
      (allI 911 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 911 (by omega)))
        (allI 912 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 912 (by omega)))
          (allI 913 (freshInCtx_cons (by simp [Form.freeVars, Term.vars]) (hFr 913 (by omega))) ?_))))
    have e1 := bAllE 709 (.var 700) (.var 910) _ (by simp [Term.vars])
      (safe_of_boundIn_outside (lo := 0) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))))
        (termOutside_var_ge (by omega)))
      (weakHead (assumeHead : Prov [H] H)) assumeHead
    simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide,
      show (712 : Nat) ≠ 709 by decide, ↓reduceIte, hSub _ _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
    have e2 := allE_ge906 (lo := 0) 710 911 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))) (by omega) e1
    simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
      show (910 : Nat) ≠ 710 by decide, ↓reduceIte, hSub _ _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e2
    have e3 := allE_ge906 (lo := 0) 711 912 _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))) (by omega) e2
    simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 711 by decide,
      show (911 : Nat) ≠ 711 by decide, ↓reduceIte, hSub _ _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e3
    have e4 := allE_ge906 (lo := 800) 712 913 _ (hB _ _ _ _) (by omega) e3
    simpa only [hSub _ _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst,
      show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte] using e4
  have hHigh := impE (ofDerives (Γ := Γ) hBounce) hIH
  have i1 := bAllE 910 (.var 700) k (.all 911 (.all 912 (.all 913 (F (.var 910) (.var 911) (.var 912) (.var 913)))))
    (by simp [Term.vars])
    (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))))) hk) hHigh hlt
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, ↓reduceIte, hSub _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 a _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))) ha i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
    hSub _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 911 a (termBelow_not_mem hk (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 b _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))) hb i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
    hSub _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free k 912 b (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 912 b (termBelow_not_mem ha (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 906) 913 c _ (hB _ _ _ _) hc i3
  rw [hSub _ _ _ _ 913 (Or.inr (by decide))] at i4
  simpa only [Term.subst, ↓reduceIte,
    term_subst_of_not_free k 913 c (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free a 913 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 913 c (termBelow_not_mem hb (by omega))] using i4

/-- Strong induction combinator (0 extra args): proves `F n` for any `TermBelow 800 n`. -/
theorem strong_ind_fn0 {Γ : List Form} (F : Term → Form)
    (hB : ∀ n, AllBoundIn 800 906 (F n))
    (hSub : ∀ n v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n).subst v s = F (n.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (F (.var 709))] (F (.var 700)))
    {n : Term} (hn : TermBelow 800 n) : Prov Γ (F n) := by
  have hClosed : Prov [] (.all 700 (F (.var 700))) := by
    refine strongIndOn 700 709 (F (.var 700)) (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 800) (hi := 906) (hB _) (termBelow_var (by omega))) ?_
    rw [hSub _ 700 (Or.inl (by decide))]
    simpa only [Term.subst, ↓reduceIte] using hStep
  exact inst_closed_fn1 F hB hSub hn hClosed

/-- Strong induction combinator (1 extra arg): proves `F n a` for any `TermBelow 800`. -/
theorem strong_ind_fn1 {Γ : List Form} (F : Term → Term → Form)
    (hB : ∀ n a, AllBoundIn 800 906 (F n a))
    (hFV : ∀ n a z, z ∈ (F n a).freeVars → z ∈ n.vars ∨ z ∈ a.vars)
    (hSub : ∀ n a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n a).subst v s = F (n.subst v s) (a.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))] (F (.var 700) (.var 710)))
    {n a : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) : Prov Γ (F n a) := by
  let P := Form.all 710 (F (.var 700) (.var 710))
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _)))
        (termBelow_var (by omega))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ 700 (Or.inl (by decide)), Term.subst]
    have hFr : FreshInCtx 710 [.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))] :=
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | hf
        · simp [Term.vars] at hlt'
        · rcases hFV _ _ 710 hf.1 with h | h <;> simp [Term.vars] at h <;> exact hf.2 trivial) (freshInCtx_nil _)
    exact allI 710 hFr hStep
  exact inst_closed_fn2 F hB hSub hn ha hClosed

/-- Strong induction combinator (2 extra args): proves `F n a b` for any `TermBelow 800`. -/
theorem strong_ind_fn2 {Γ : List Form} (F : Term → Term → Term → Form)
    (hB : ∀ n a b, AllBoundIn 800 906 (F n a b))
    (hFV : ∀ n a b z, z ∈ (F n a b).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars)
    (hSub : ∀ n a b v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))]
                  (F (.var 700) (.var 710) (.var 711)))
    {n a b : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) :
    Prov Γ (F n a b) := by
  let P := Form.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hB _ _ _))))
        (termBelow_var (by omega))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ 700 (Or.inl (by decide)), Term.subst]
    have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | hf
        · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
        · rcases hFV _ _ _ u hf.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) hStep)
  exact inst_closed_fn3 F hB hSub hn ha hb hClosed

/-- Strong induction combinator (3 extra args): proves `F n a b c` for any `TermBelow 800`. -/
theorem strong_ind_fn3 {Γ : List Form} (F : Term → Term → Term → Term → Form)
    (hB : ∀ n a b c, AllBoundIn 800 906 (F n a b c))
    (hFV : ∀ n a b c z, z ∈ (F n a b c).freeVars → z ∈ n.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars)
    (hSub : ∀ n a b c v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F n a b c).subst v s = F (n.subst v s) (a.subst v s) (b.subst v s) (c.subst v s))
    (hStep : Prov [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))]
                  (F (.var 700) (.var 710) (.var 711) (.var 712)))
    {n a b c : Term} (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c) :
    Prov Γ (F n a b c) := by
  let P := Form.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))))
        (termBelow_var (by omega))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
    have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt' | hf
        · simp [Term.vars] at hlt'; rcases hlt' with rfl | rfl <;> omega
        · rcases hFV _ _ _ _ u hf.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    exact allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) hStep))
  exact inst_closed_fn4 F hB hSub hn ha hb hc hClosed

/-! ## 2b. Reversal Laws (`RevAcc` & `Rev`) -/

theorem revAcc_isWord {Γ : List Form} {xs acc out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hWx : Prov Γ (IsWord xs)) (hWa : Prov Γ (IsWord acc)) (hR : Prov Γ (RevAcc xs acc out)) :
    Prov Γ (IsWord out) := by
  let F (x a o : Term) : Form := .imp (IsWord a) (.imp (RevAcc x a o) (IsWord o))
  have hB : ∀ x a o, AllBoundIn 800 906 (F x a o) := fun _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (revAcc_boundIn _ _ _) (isWord_boundIn _))
  have hFV : ∀ x a o z, z ∈ (F x a o).freeVars → z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ o.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · rcases revAcc_freeVars _ _ _ z h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr (isWord_freeVars _ z h3))
  have hSub : ∀ x a o v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x a o).subst v s = F (x.subst v s) (a.subst v s) (o.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, isWord_subst _ v (hv.imp (by omega) id), revAcc_subst _ _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn2 (Γ := Γ) F hB hFV hSub
    (impI (impI (isWord_congr (to900v 710) (to900v 711)
      (eqSymm (revAcc_elim_nil (tbv 710) (tbv 711) assumeHead)) (weakHead assumeHead))))
    (impI (impI (impE (impE
      (inst_all_fn2 (fun a o => F (.var 703) a o) (fun _ _ => hB _ _ _)
        (fun z hz => by rcases hFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by simp only [hSub _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (termBelow_consT (tbv 702) (tbv 710)) (tbv 711) (weakHead (weakHead assumeHead)))
      (isWord_cons (tbv 702) (tbv 710) (weakHead assumeHead)))
      (revAcc_elim_cons (tbv 702) (tbv 703) (tbv 710) (tbv 711) assumeHead))))
    hxs ha ho hWx
  exact impE (impE hAll hWa) hR

/-- `revAcc (xs ++ ys) acc = revAcc ys (revAcc xs acc)`. -/
theorem revAcc_app {Γ : List Form} {xs ys xy acc m out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hxy : TermBelow 800 xy)
    (ha : TermBelow 800 acc) (hm : TermBelow 800 m) (ho : TermBelow 800 out)
    (hWx : Prov Γ (IsWord xs))
    (hApp : Prov Γ (App xs ys xy))
    (h1 : Prov Γ (RevAcc xs acc m))
    (h2 : Prov Γ (RevAcc ys m out)) :
    Prov Γ (RevAcc xy acc out) := by
  let F (x y xy' a m' o : Term) : Form :=
    .imp (App x y xy') (.imp (RevAcc x a m') (.imp (RevAcc y m' o) (RevAcc xy' a o)))
  have hB : ∀ x y xy' a m' o, AllBoundIn 800 906 (F x y xy' a m' o) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (revAcc_boundIn _ _ _)
      (allBoundIn_imp (revAcc_boundIn _ _ _) (revAcc_boundIn _ _ _)))
  have hFV : ∀ x y xy' a m' o z, z ∈ (F x y xy' a m' o).freeVars →
      z ∈ x.vars ∨ z ∈ y.vars ∨ z ∈ xy'.vars ∨ z ∈ a.vars ∨ z ∈ m'.vars ∨ z ∈ o.vars := fun _ _ _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1' | h2' | h3' | h4'
    · rcases app_freeVars _ _ _ z h1' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases revAcc_freeVars _ _ _ z h2' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rcases revAcc_freeVars _ _ _ z h3' with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rcases revAcc_freeVars _ _ _ z h4' with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hSub : ∀ x y xy' a m' o v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x y xy' a m' o).subst v s = F (x.subst v s) (y.subst v s) (xy'.subst v s) (a.subst v s) (m'.subst v s) (o.subst v s) :=
    fun _ _ _ _ _ _ v hv _ => by
      simp only [F, Form.subst, app_subst _ _ _ v (hv.imp (by omega) id), revAcc_subst _ _ _ v (hv.imp (by omega) id)]
  -- Notice `ys`, `m`, `out` stay fixed at 600, 601, 602 during `word_ind` on `700`!
  let G (x xy' a : Term) : Form := F x (.var 600) xy' a (.var 601) (.var 602)
  let P : Form := .all 710 (.all 711 (G (.var 700) (.var 710) (.var 711)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, G, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ _ _ _ _ z hz.1.1 with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (G s (.var 710) (.var 711))) := fun s => by
    simp only [P, G, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst,
      show (600 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide, show (602 : Nat) ≠ 700 by decide]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_))))
      let Δb := [RevAcc (.var 600) (.var 601) (.var 602), RevAcc .zero (.var 711) (.var 601), App .zero (.var 600) (.var 710)]
      have hye : Prov Δb _ := app_elim_nil (tbv 600) (tbv 710) (weakHead (weakHead assumeHead))
      have hme : Prov Δb _ := revAcc_elim_nil (tbv 711) (tbv 601) (weakHead assumeHead)
      exact revAcc_congr (to900v 600) (to900v 601) (to900v 602) (to900v 710) (to900v 711) (to900v 602)
        (eqSymm hye) hme (eqRefl _) assumeHead
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (G (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [G, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ _ _ _ u hm.1.1 with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (impI (impI (impI ?_))))
      let Δ0 := [RevAcc (.var 600) (.var 601) (.var 602),
                 RevAcc (consT (.var 702) (.var 703)) (.var 711) (.var 601),
                 App (consT (.var 702) (.var 703)) (.var 600) (.var 710),
                 .all 710 (.all 711 (G (.var 703) (.var 710) (.var 711))),
                 IsWord (.var 703)]
      have hEx720 : Prov Δ0 _ := app_elim_cons 720 (by decide) (tbv 702) (tbv 703) (tbv 600) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead assumeHead))
      have hRec : Prov Δ0 _ := revAcc_elim_cons (tbv 702) (tbv 703) (tbv 711) (tbv 601) (weakHead assumeHead)
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (revAcc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (revAcc_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by
                intro hm; simp only [G, Form.freeVars, List.mem_filter] at hm
                rcases hFV _ _ _ _ _ _ 720 hm.1.1 with h | h | h | h | h | h <;> simp [Term.vars] at h)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
      refine exE 720 hFr720 (revAcc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hEx720 ?_
      let Δ1 := Form.and (.eq (.var 710) (consT (.var 702) (.var 720))) (App (.var 703) (.var 600) (.var 720)) :: Δ0
      have hEq : Prov Δ1 (.eq (.var 710) (consT (.var 702) (.var 720))) := andEL assumeHead
      have hAp : Prov Δ1 (App (.var 703) (.var 600) (.var 720)) := andER assumeHead
      have hIH : Prov Δ1 _ := inst_all_fn2 (fun xy' a => G (.var 703) xy' a)
        (fun _ _ => hB _ _ _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ _ _ z hz with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by
          simp only [G, hSub _ _ _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst,
            show (703 : Nat) ≠ v by omega, show (600 : Nat) ≠ v by omega,
            show (601 : Nat) ≠ v by omega, show (602 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (termBelow_consT (tbv 702) (tbv 711))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hR720 : Prov Δ1 _ := impE (impE (impE hIH hAp) (weakHead hRec)) (weakHead assumeHead)
      have hRcons : Prov Δ1 _ := revAcc_cons (tbv 702) (tbv 720) (tbv 711) (tbv 602) hR720
      exact revAcc_congr (to900 (termBelow_consT (tbv 702) (tbv 720))) (to900v 711) (to900v 602)
        (to900v 710) (to900v 711) (to900v 602) (eqSymm hEq) (eqRefl _) (eqRefl _) hRcons
  have hClosed : Prov [] (.all 700 (.all 600 (.all 710 (.all 711 (.all 601 (.all 602
      (.imp (IsWord (.var 700)) (F (.var 700) (.var 600) (.var 710) (.var 711) (.var 601) (.var 602))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 600 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _)
      (allI 711 (freshInCtx_nil _) (allI 601 (freshInCtx_nil _) (allI 602 (freshInCtx_nil _) (impI ?_))))))
    exact allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead))
  have hInst := inst_closed6 (Γ := Γ) 700 600 710 711 601 602
    (.imp (IsWord (.var 700)) (F (.var 700) (.var 600) (.var 710) (.var 711) (.var 601) (.var 602)))
    xs ys xy acc m out
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_imp (isWord_boundIn _) (hB _ _ _ _ _ _))
    hxs hys hxy ha hm ho hClosed
  have hS : ∀ x y xy' a m' o v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (Form.imp (IsWord x) (F x y xy' a m' o)).subst v s =
      .imp (IsWord (x.subst v s)) (F (x.subst v s) (y.subst v s) (xy'.subst v s) (a.subst v s) (m'.subst v s) (o.subst v s)) :=
    fun _ _ _ _ _ _ v hv _ => by simp only [Form.subst, isWord_subst _ v (hv.imp (by omega) id), hSub _ _ _ _ _ _ v hv]
  rw [hS _ _ _ _ _ _ 700 (Or.inl (by decide)), hS _ _ _ _ _ _ 600 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 710 (Or.inl (by decide)), hS _ _ _ _ _ _ 711 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 601 (Or.inl (by decide)), hS _ _ _ _ _ _ 602 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 910 (Or.inr (by decide)), hS _ _ _ _ _ _ 911 (Or.inr (by decide)),
      hS _ _ _ _ _ _ 912 (Or.inr (by decide)), hS _ _ _ _ _ _ 913 (Or.inr (by decide)),
      hS _ _ _ _ _ _ 914 (Or.inr (by decide)), hS _ _ _ _ _ _ 915 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (600 : Nat) ≠ 700 by decide, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide, show (602 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 600 by decide, show (711 : Nat) ≠ 600 by decide, show (601 : Nat) ≠ 600 by decide, show (602 : Nat) ≠ 600 by decide,
    show (711 : Nat) ≠ 710 by decide, show (601 : Nat) ≠ 710 by decide, show (602 : Nat) ≠ 710 by decide,
    show (601 : Nat) ≠ 711 by decide, show (602 : Nat) ≠ 711 by decide, show (602 : Nat) ≠ 601 by decide,
    show (910 : Nat) ≠ 600 by decide, show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 601 by decide, show (910 : Nat) ≠ 602 by decide,
    show (911 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 601 by decide, show (911 : Nat) ≠ 602 by decide,
    show (912 : Nat) ≠ 711 by decide, show (912 : Nat) ≠ 601 by decide, show (912 : Nat) ≠ 602 by decide,
    show (913 : Nat) ≠ 601 by decide, show (913 : Nat) ≠ 602 by decide, show (914 : Nat) ≠ 602 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 914 by decide,
    term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 912 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 913 acc (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 914 m (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 915 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 912 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 913 acc (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 914 m (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 915 out (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free xy 913 acc (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free xy 914 m (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free xy 915 out (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free acc 914 m (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free acc 915 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free m 915 out (termBelow_not_mem hm (by omega))] at hInst
  exact impE (impE (impE (impE hInst hWx) hApp) h1) h2

/-- Key characterization: `IsWord xs → RevAcc xs .zero r → App r acc out → RevAcc xs acc out`. -/
theorem revAcc_eq_app {Γ : List Form} {xs acc r out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hWx : Prov Γ (IsWord xs))
    (hR0 : Prov Γ (RevAcc xs .zero r))
    (hApp : Prov Γ (App r acc out)) :
    Prov Γ (RevAcc xs acc out) := by
  let F (x a r' o : Term) : Form := .imp (RevAcc x .zero r') (.imp (App r' a o) (RevAcc x a o))
  have hB : ∀ x a r' o, AllBoundIn 800 906 (F x a r' o) := fun _ _ _ _ =>
    allBoundIn_imp (revAcc_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (revAcc_boundIn _ _ _))
  have hFV : ∀ x a r' o z, z ∈ (F x a r' o).freeVars →
      z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ r'.vars ∨ z ∈ o.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases revAcc_freeVars _ _ _ z h1 with h | h | h
      · exact Or.inl h
      · simp [Term.vars] at h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases app_freeVars _ _ _ z h2 with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases revAcc_freeVars _ _ _ z h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hSub : ∀ x a r' o v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x a r' o).subst v s = F (x.subst v s) (a.subst v s) (r'.subst v s) (o.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, revAcc_subst _ _ _ v (hv.imp (by omega) id),
        app_subst _ _ _ v (hv.imp (by omega) id), Term.subst]
  have hAll := word_ind_fn3 (Γ := Γ) F hB hFV hSub
    (impI (impI (by
      let Δb := [App (.var 711) (.var 710) (.var 712), RevAcc .zero .zero (.var 711)]
      have hr0 : Prov Δb _ := revAcc_elim_nil tb0 (tbv 711) (weakHead assumeHead)
      have hap0 : Prov Δb _ := app_congr (to900v 711) (to900v 710) (to900v 712) (to900 tb0) (to900v 710) (to900v 712)
        hr0 (eqRefl _) (eqRefl _) assumeHead
      have heo : Prov Δb _ := app_elim_nil (tbv 710) (tbv 712) hap0
      exact revAcc_congr (to900 tb0) (to900v 710) (to900v 710) (to900 tb0) (to900v 710) (to900v 712)
        (eqRefl _) (eqRefl _) (eqSymm heo) (revAcc_nil (tbv 710)))))
    (impI (impI (by
      let Δ0 := [App (.var 711) (.var 710) (.var 712),
                 RevAcc (consT (.var 702) (.var 703)) .zero (.var 711),
                 .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))),
                 IsWord (.var 703)]
      have hRec0 : Prov Δ0 _ := revAcc_elim_cons (tbv 702) (tbv 703) tb0 (tbv 711) (weakHead assumeHead)
      have hExR0 : Prov Δ0 _ := revAcc_total 720 (by decide) (tbv 703) tb0 (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead (weakHead assumeHead)))
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (revAcc_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (by
              intro hm; simp only [Form.freeVars, List.mem_filter] at hm
              rcases hFV _ _ _ _ 720 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
      refine exE 720 hFr720 (revAcc_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars])) hExR0 ?_
      let Δ1 := RevAcc (.var 703) .zero (.var 720) :: Δ0
      have hWr0 : Prov Δ1 _ := revAcc_isWord (tbv 703) tb0 (tbv 720)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) isWord_nil assumeHead
      have hExR1 : Prov Δ1 _ := app_total 721 (by decide) (tbv 720) (termBelow_consT (tbv 702) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr0
      have hFr721 : FreshInCtx 721 Δ1 :=
        freshInCtx_cons (revAcc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (revAcc_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by
                intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                rcases hFV _ _ _ _ 721 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
      refine exE 721 hFr721 (revAcc_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars])) hExR1 ?_
      let Δ2 := App (.var 720) (consT (.var 702) .zero) (.var 721) :: Δ1
      have hIH1 : Prov Δ2 _ := inst_all_fn3 (fun a r' o => F (.var 703) a r' o)
        (fun _ _ _ => hB _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by simp only [hSub _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (termBelow_consT (tbv 702) tb0) (tbv 720) (tbv 721)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hRr1 : Prov Δ2 _ := impE (impE hIH1 (weakHead assumeHead)) assumeHead
      have hEqR : Prov Δ2 (.eq (.var 721) (.var 711)) :=
        revAcc_unique (tbv 703) (termBelow_consT (tbv 702) tb0) (tbv 721) (tbv 711)
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hRr1 (weakHead (weakHead hRec0))
      have hApR' : Prov Δ2 (App (.var 720) (consT (.var 702) .zero) (.var 711)) :=
        app_congr (to900v 720) (to900 (termBelow_consT (tbv 702) tb0)) (to900v 721)
          (to900v 720) (to900 (termBelow_consT (tbv 702) tb0)) (to900v 711)
          (eqRefl _) (eqRefl _) hEqR assumeHead
      have hApMid : Prov Δ2 (App (consT (.var 702) .zero) (.var 710) (consT (.var 702) (.var 710))) :=
        app_cons (tbv 702) tb0 (tbv 710) (tbv 710) (app_nil (tbv 710))
      have hApFull : Prov Δ2 (App (.var 720) (consT (.var 702) (.var 710)) (.var 712)) :=
        app_assoc_800 (tbv 720) (termBelow_consT (tbv 702) tb0) (tbv 710) (tbv 711)
          (termBelow_consT (tbv 702) (tbv 710)) (tbv 712) hApR' (weakHead (weakHead assumeHead)) hApMid
      have hIH2 : Prov Δ2 _ := inst_all_fn3 (fun a r' o => F (.var 703) a r' o)
        (fun _ _ _ => hB _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by simp only [hSub _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (termBelow_consT (tbv 702) (tbv 710)) (tbv 720) (tbv 712)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
      exact revAcc_cons (tbv 702) (tbv 703) (tbv 710) (tbv 712) (impE (impE hIH2 (weakHead assumeHead)) hApFull))))
    hxs ha hr ho hWx
  exact impE (impE hAll hR0) hApp

theorem rev_boundIn (xs out : Term) : AllBoundIn 800 906 (Rev xs out) := revAcc_boundIn xs .zero out

theorem rev_freeVars (xs out : Term) : ∀ z, z ∈ (Rev xs out).freeVars → z ∈ xs.vars ∨ z ∈ out.vars := fun z hz => by
  rcases revAcc_freeVars xs .zero out z hz with h | h | h
  · exact Or.inl h
  · simp [Term.vars] at h
  · exact Or.inr h

theorem rev_not_free {xs out : Term} {v : Nat} (h1 : v ∉ xs.vars) (h2 : v ∉ out.vars) :
    v ∉ (Rev xs out).freeVars := revAcc_not_free h1 (by simp [Term.vars]) h2

theorem rev_subst (xs out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (Rev xs out).subst x s = Rev (xs.subst x s) (out.subst x s) := by
  simpa [Term.subst] using revAcc_subst xs .zero out x hx s

theorem rev_congr {Γ : List Form} {x1 o1 x2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Rev x1 o1)) : Prov Γ (Rev x2 o2) :=
  revAcc_congr hx1 (to900 tb0) ho1 hx2 (to900 tb0) ho2 ex (eqRefl _) eo h

theorem rev_nil {Γ : List Form} : Prov Γ (Rev .zero .zero) := revAcc_nil tb0

theorem rev_total {Γ : List Form} (outVar : Nat) {xs : Term}
    (ho : outVar < 800) (hxs : TermBelow 800 xs) (ho_xs : outVar ∉ xs.vars)
    (hW : Prov Γ (IsWord xs)) : Prov Γ (.ex outVar (Rev xs (.var outVar))) :=
  revAcc_total outVar ho hxs tb0 ho_xs (by simp [Term.vars]) hW

theorem rev_unique {Γ : List Form} {xs o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hW : Prov Γ (IsWord xs)) (h1 : Prov Γ (Rev xs o1)) (h2 : Prov Γ (Rev xs o2)) :
    Prov Γ (.eq o1 o2) :=
  revAcc_unique hxs tb0 ho1 ho2 hW h1 h2

theorem rev_isWord {Γ : List Form} {xs out : Term}
    (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord xs)) (hR : Prov Γ (Rev xs out)) : Prov Γ (IsWord out) :=
  revAcc_isWord hxs tb0 ho hW isWord_nil hR

theorem rev_cons {Γ : List Form} {a xs r out : Term}
    (ha : TermBelow 800 a) (hxs : TermBelow 800 xs) (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hW : Prov Γ (IsWord xs)) (hR : Prov Γ (Rev xs r)) (hA : Prov Γ (App r (consT a .zero) out)) :
    Prov Γ (Rev (consT a xs) out) :=
  revAcc_cons ha hxs tb0 ho (revAcc_eq_app hxs (termBelow_consT ha tb0) hr ho hW hR hA)

theorem rev_singleton {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (Rev (consT a .zero) (consT a .zero)) :=
  rev_cons ha tb0 tb0 (termBelow_consT ha tb0) isWord_nil rev_nil (app_nil (termBelow_consT ha tb0))

theorem rev_app {Γ : List Form} {xs ys xy rx ry out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hxy : TermBelow 800 xy)
    (hrx : TermBelow 800 rx) (hry : TermBelow 800 ry) (ho : TermBelow 800 out)
    (hWx : Prov Γ (IsWord xs)) (hWy : Prov Γ (IsWord ys))
    (hApp : Prov Γ (App xs ys xy)) (hRx : Prov Γ (Rev xs rx)) (hRy : Prov Γ (Rev ys ry))
    (hOut : Prov Γ (App ry rx out)) : Prov Γ (Rev xy out) :=
  revAcc_app hxs hys hxy tb0 hrx ho hWx hApp hRx (revAcc_eq_app hys hrx hry ho hWy hRy hOut)

theorem rev_snoc {Γ : List Form} {xs a xa r : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hxa : TermBelow 800 xa) (hr : TermBelow 800 r)
    (hWx : Prov Γ (IsWord xs)) (hApp : Prov Γ (App xs (consT a .zero) xa)) (hR : Prov Γ (Rev xs r)) :
    Prov Γ (Rev xa (consT a r)) :=
  rev_app hxs (termBelow_consT ha tb0) hxa hr (termBelow_consT ha tb0)
    (termBelow_consT ha hr) hWx (isWord_cons ha tb0 isWord_nil)
    hApp hR (rev_singleton ha) (app_cons ha tb0 hr hr (app_nil hr))

theorem rev_rev {Γ : List Form} {xs r : Term}
    (hxs : TermBelow 800 xs) (hr : TermBelow 800 r)
    (hWx : Prov Γ (IsWord xs)) (hR : Prov Γ (Rev xs r)) : Prov Γ (Rev r xs) := by
  let F (x r' : Term) : Form := .imp (Rev x r') (Rev r' x)
  have hB : ∀ x r', AllBoundIn 800 906 (F x r') := fun _ _ => allBoundIn_imp (rev_boundIn _ _) (rev_boundIn _ _)
  have hFV : ∀ x r' z, z ∈ (F x r').freeVars → z ∈ x.vars ∨ z ∈ r'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h | h
    · exact rev_freeVars _ _ z h
    · exact (rev_freeVars _ _ z h).symm
  have hSub : ∀ x r' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x r').subst v s = F (x.subst v s) (r'.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, rev_subst _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn1 (Γ := Γ) F hB hFV hSub
    (impI (rev_congr (to900 tb0) (to900 tb0) (to900v 710) (to900 tb0)
      (eqSymm (revAcc_elim_nil tb0 (tbv 710) assumeHead)) (eqRefl _) rev_nil))
    (impI (by
      let Δ0 := [Rev (consT (.var 702) (.var 703)) (.var 710),
                 .all 710 (F (.var 703) (.var 710)),
                 IsWord (.var 703)]
      have hExR : Prov Δ0 _ := rev_total 720 (by decide) (tbv 703) (by simp [Term.vars])
        (weakHead (weakHead assumeHead))
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (rev_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                               rcases hFV _ _ 720 hm.1 with h | h <;> simp [Term.vars] at h)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      refine exE 720 hFr720 (rev_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) hExR ?_
      let Δ1 := Rev (.var 703) (.var 720) :: Δ0
      have hWr0 : Prov Δ1 _ := rev_isWord (tbv 703) (tbv 720)
        (weakHead (weakHead (weakHead assumeHead))) assumeHead
      have hExA : Prov Δ1 _ := app_total 721 (by decide) (tbv 720) (termBelow_consT (tbv 702) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr0
      have hFr721 : FreshInCtx 721 Δ1 :=
        freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (rev_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                 rcases hFV _ _ 721 hm.1 with h | h <;> simp [Term.vars] at h)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))
      refine exE 721 hFr721 (rev_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) hExA ?_
      let Δ2 := App (.var 720) (consT (.var 702) .zero) (.var 721) :: Δ1
      have hR1 : Prov Δ2 _ := rev_cons (tbv 702) (tbv 703) (tbv 720) (tbv 721)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead) assumeHead
      have hEq : Prov Δ2 _ := rev_unique (termBelow_consT (tbv 702) (tbv 703)) (tbv 721) (tbv 710)
        (isWord_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        hR1 (weakHead (weakHead assumeHead))
      have hIH : Prov Δ2 _ := inst_all_fn1 (fun r' => F (.var 703) r') (fun _ => hB _ _)
        (fun _ v hv s => by simp only [hSub _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (weakHead (weakHead (weakHead assumeHead)))
      have hRR : Prov Δ2 _ := impE hIH (weakHead assumeHead)
      have hSnoc : Prov Δ2 _ := rev_snoc (tbv 720) (tbv 702) (tbv 721) (tbv 703) (weakHead hWr0) assumeHead hRR
      exact rev_congr (to900v 721) (to900 (termBelow_consT (tbv 702) (tbv 703)))
        (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 703))) hEq (eqRefl _) hSnoc))
    hxs hr hWx
  exact impE hAll hR

/-! ## 3. Zero-Runs (`RepZero`), `AllZero`, `splitLeadingZeros`, and `splitTrailingZeros` -/

/-- Instantiate a closed `∀ x1, ∃ y, body` (`AllBoundIn 800 906 body`) at any `TermBelow 800 t1`
    with existential renamed to any `outVar < 800` fresh in `t1`. -/
theorem inst_closed_ex1 {Γ : List Form} (x1 y outVar : Nat) (body : Form) (t1 : Term)
    (hxy : x1 ≠ y) (hy : y < 800) (ho : outVar < 800)
    (hB : AllBoundIn 800 906 body)
    (h911 : 911 ∉ body.freeVars)
    (ht1 : TermBelow 800 t1)
    (hoNF : outVar ∉ ((((body.subst x1 (.var 910)).subst y (.var 911)).subst 910 t1).freeVars))
    (h : Prov [] (.all x1 (.ex y body))) :
    Prov Γ (.ex outVar ((((body.subst x1 (.var 910)).subst y (.var 911)).subst 910 t1).subst 911 (.var outVar))) := by
  have e1 := allE_ge906 (lo := 0) x1 910 (.ex y body)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)) (by omega) h
  rw [show (Form.ex y body).subst x1 (.var 910) = .ex y (body.subst x1 (.var 910)) by
    simp [Form.ex, Form.subst, Ne.symm hxy]] at e1
  have e2 := ex_rename_to (lo := 800) (hi := 906) y 911 (boundIn_subst hB)
    (Or.inl hy) (by omega)
    (not_mem_freeVars_subst (Or.inl h911) (by simp [Term.vars]))
    (Or.inr (by omega)) e1
  have hHigh : Prov [] (.all 910 (.ex 911 ((body.subst x1 (.var 910)).subst y (.var 911)))) :=
    allI 910 (freshInCtx_nil _) e2
  have i1 := allE_below (lo := 800) (hi := 920) 910 t1 _
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (boundIn_subst (boundIn_subst hB))))
    ht1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte] at i1
  exact ex_rename_to (lo := 800) (hi := 906) 911 outVar
    (boundIn_subst (boundIn_subst (boundIn_subst hB)))
    (Or.inr (by omega)) (by omega) hoNF (Or.inl ho) i1

def repZeroBody : HornBody :=
  .or
    (.pure (.eq (.var hornV) (pairT .zero .zero)))
    (.ex hv0 (.ex hv1
      (.and (.pure (.eq (.var hornV) (pairT (.succ (.var hv0)) (consT .zero (.var hv1)))))
            (.req (pairT (.var hv0) (.var hv1))))))

theorem repZeroBody_valid : repZeroBody.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def RepZero (n w : Term) : Form := hornDerivable repZeroBody (pairT n w)

theorem repZero_boundIn (n w : Term) : AllBoundIn 800 906 (RepZero n w) :=
  hornDerivable_boundIn repZeroBody_valid (pairT n w)

theorem repZero_freeVars (n w : Term) :
    ∀ z ∈ (RepZero n w).freeVars, z ∈ n.vars ∨ z ∈ w.vars := fun z hz =>
  (pairT_vars n w z).mp (hornDerivable_freeVars repZeroBody_valid (pairT n w) z hz)

theorem repZero_not_free {n w : Term} {z : Nat} (h1 : z ∉ n.vars) (h2 : z ∉ w.vars) :
    z ∉ (RepZero n w).freeVars := fun hm =>
  (repZero_freeVars n w z hm).elim h1 h2

theorem repZero_subst (n w : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (RepZero n w).subst x s = RepZero (n.subst x s) (w.subst x s) := by
  simpa only [RepZero, pairT_subst] using hornDerivable_subst repZeroBody_valid (pairT n w) hx s

theorem repZero_eval_subst (t : Term) :
    (repZeroBody.eval (hornDerivable repZeroBody)).subst hornV t =
    .or (.eq t (pairT .zero .zero))
        (.ex hv0 (.ex hv1
          (.and (.eq t (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
                (RepZero (.var hv0) (.var hv1))))) := by
  change (Form.or (.eq (.var hornV) (pairT .zero .zero))
    (.ex hv0 (.ex hv1
      (.and (.eq (.var hornV) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
            (RepZero (.var hv0) (.var hv1)))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, ↓reduceIte,
    pairT_subst, consT_subst, repZero_subst _ _ hornV (Or.inl (by decide)), Term.subst]

theorem repZero_congr {Γ : List Form} {n1 w1 n2 w2 : Term}
    (hn1 : TermOutside 900 906 n1) (hw1 : TermOutside 900 906 w1)
    (hn2 : TermOutside 900 906 n2) (hw2 : TermOutside 900 906 w2)
    (en : Prov Γ (.eq n1 n2)) (ew : Prov Γ (.eq w1 w2))
    (h : Prov Γ (RepZero n1 w1)) : Prov Γ (RepZero n2 w2) :=
  hornDerivable_congr_any repZeroBody_valid (termOutside_pairT hn1 hw1) (termOutside_pairT hn2 hw2)
    (pair_congr en ew) h

theorem repZero_zero {Γ : List Form} : Prov Γ (RepZero .zero .zero) := by
  refine horn_intro repZeroBody_valid (termBelow_pairT tb0 tb0) ?_
  rw [repZero_eval_subst]; exact orIL (eqRefl _)

theorem repZero_succ {Γ : List Form} {n w : Term}
    (hn : TermBelow 800 n) (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero n w)) : Prov Γ (RepZero (.succ n) (consT .zero w)) := by
  refine horn_intro repZeroBody_valid (termBelow_pairT (termBelow_succ hn) (termBelow_consT tb0 hw)) ?_
  rw [repZero_eval_subst]
  refine orIR (exI_below hv0 n _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (repZero_boundIn _ _))) hn ?_)
  rw [show (Form.ex hv1 (.and (.eq (pairT (.succ n) (consT .zero w)) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
        (RepZero (.var hv0) (.var hv1)))).subst hv0 n =
      .ex hv1 (.and (.eq (pairT (.succ n) (consT .zero w)) (pairT (.succ n) (consT .zero (.var hv1))))
        (RepZero n (.var hv1))) by
    simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte,
      pairT_subst, consT_subst, repZero_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free n hv0 n (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free w hv0 n (termBelow_not_mem hw (by omega))]]
  refine exI_below hv1 w _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (repZero_boundIn _ _)) hw ?_
  rw [show (Form.and (.eq (pairT (.succ n) (consT .zero w)) (pairT (.succ n) (consT .zero (.var hv1))))
        (RepZero n (.var hv1))).subst hv1 w =
      .and (.eq (pairT (.succ n) (consT .zero w)) (pairT (.succ n) (consT .zero w))) (RepZero n w) by
    simp only [Form.and, Form.subst, pairT_subst, consT_subst, repZero_subst _ _ hv1 (Or.inl (by decide)),
      Term.subst, ↓reduceIte,
      term_subst_of_not_free n hv1 w (termBelow_not_mem hn (by omega)),
      term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega))]]
  exact andI (eqRefl _) h

theorem repZero_elim_zero {Γ : List Form} {w : Term} (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero .zero w)) : Prov Γ (.eq w .zero) := by
  have hClosed : Prov [] (.imp (RepZero .zero w) (.eq w .zero)) := by
    refine impI ?_
    have he := horn_elim repZeroBody_valid (termBelow_pairT tb0 hw)
      (assumeHead (Γ := []) (p := RepZero .zero w))
    rw [repZero_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (RepZero .zero w).freeVars ∧ z ∉ (Form.eq w .zero).freeVars := fun z hz =>
      ⟨repZero_not_free (by simp [Term.vars]) (termBelow_not_mem hw hz),
       not_mem_freeVars_eq_pair (termBelow_not_mem hw hz) (by simp [Term.vars])⟩
    refine orE he ?_ ?_
    · exact andER (pair_inj (assumeHead : Prov [_, _] _))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      refine exE hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
            (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv1 (by omega)).2 assumeHead ?_
      exact negE (succNeZero (.var hv0)) (eqSymm (andEL (pair_inj (andEL (assumeHead : Prov [_, _, _, _] _)))))
  exact impE (ofDerives hClosed) h

theorem repZero_elim_succ {Γ : List Form} (rVar : Nat) {n w : Term}
    (hr : rVar < 800) (hn : TermBelow 800 n) (hw : TermBelow 800 w)
    (hr_n : rVar ∉ n.vars) (hr_w : rVar ∉ w.vars)
    (h : Prov Γ (RepZero (.succ n) w)) :
    Prov Γ (.ex rVar (.and (.eq w (consT .zero (.var rVar))) (RepZero n (.var rVar)))) := by
  let Q := Form.ex rVar (.and (.eq w (consT .zero (.var rVar))) (RepZero n (.var rVar)))
  have hClosed : Prov [] (.imp (RepZero (.succ n) w) Q) := by
    refine impI ?_
    have he := horn_elim repZeroBody_valid (termBelow_pairT (termBelow_succ hn) hw)
      (assumeHead (Γ := []) (p := RepZero (.succ n) w))
    rw [repZero_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (RepZero (.succ n) w).freeVars ∧ z ∉ Q.freeVars := fun z hz =>
      ⟨repZero_not_free (by simpa [Term.vars] using termBelow_not_mem hn hz) (termBelow_not_mem hw hz),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
         (not_mem_freeVars_eq_pair (termBelow_not_mem hw hz) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega)))
         (repZero_not_free (termBelow_not_mem hn hz) (by simp [Term.vars]; omega))))⟩
    refine orE he ?_ ?_
    · exact negE (succNeZero n) (andEL (pair_inj (assumeHead : Prov [_, _] _)))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      refine exE hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))
            (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv1 (by omega)).2 assumeHead ?_
      let Δ := [Form.and (.eq (pairT (.succ n) w) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
                  (RepZero (.var hv0) (.var hv1)),
                Form.ex hv1 (.and (.eq (pairT (.succ n) w) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
                  (RepZero (.var hv0) (.var hv1))),
                Form.ex hv0 (.ex hv1 (.and (.eq (pairT (.succ n) w) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
                  (RepZero (.var hv0) (.var hv1)))),
                RepZero (.succ n) w]
      have hBodyNF : rVar ∉ (Form.and (.eq (pairT (.succ n) w) (pairT (.succ (.var hv0)) (consT .zero (.var hv1))))
          (RepZero (.var hv0) (.var hv1))).freeVars :=
        not_mem_freeVars_and
          (not_mem_freeVars_eq_pair
            (not_mem_pairT_vars (by simpa [Term.vars] using hr_n) hr_w)
            (not_mem_pairT_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]; omega))))
          (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hFrR : FreshInCtx rVar Δ :=
        freshInCtx_cons hBodyNF
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hBodyNF))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hBodyNF))))
              (freshInCtx_cons (repZero_not_free (by simpa [Term.vars] using hr_n) hr_w) (freshInCtx_nil _))))
      refine exE rVar hFrR (not_mem_freeVars_ex_self rVar _)
        (ex_eq_var rVar (.var hv1) (by simp [Term.vars]; omega)) ?_
      let Δc := Form.eq (.var rVar) (.var hv1) :: Δ
      have heqR : Prov Δc (.eq (.var rVar) (.var hv1)) := assumeHead
      have hB : Prov Δc _ := weakHead (assumeHead : Prov Δ _)
      have hEqP : Prov Δc _ := pair_inj (andEL hB)
      have hnEq : Prov Δc (.eq (.var hv0) n) := eqSymm (succInj (andEL hEqP))
      have hwEq : Prov Δc (.eq w (consT .zero (.var rVar))) :=
        eqTrans (andER hEqP) (cons_congr (eqRefl .zero) (eqSymm heqR))
      have hRz : Prov Δc (RepZero n (.var rVar)) :=
        repZero_congr (to900v hv0) (to900v hv1) (to900 hn) (to900v rVar (by omega))
          hnEq (eqSymm heqR) (andER hB)
      exact exI_self rVar _ (andI hwEq hRz)
  exact impE (ofDerives hClosed) h

theorem repZero_elim_succ_cons {Γ : List Form} {n a w : Term}
    (hn : TermBelow 800 n) (ha : TermBelow 800 a) (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero (.succ n) (consT a w))) :
    Prov Γ (.and (.eq a .zero) (RepZero n w)) := by
  let F (n' a' w' : Term) : Form := .imp (RepZero (.succ n') (consT a' w')) (.and (.eq a' .zero) (RepZero n' w'))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI ?_)))
    let Δ0 := [RepZero (.succ (.var 700)) (consT (.var 710) (.var 711))]
    have hEx : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (termBelow_consT (tbv 710) (tbv 711))
      (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) assumeHead
    have hFr720 : FreshInCtx 720 Δ0 :=
      freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
        (freshInCtx_nil _)
    have hNF720 : 720 ∉ (Form.and (.eq (.var 710) .zero) (RepZero (.var 700) (.var 711))).freeVars :=
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
    refine exE 720 hFr720 hNF720 hEx ?_
    let Δ1 := Form.and (.eq (consT (.var 710) (.var 711)) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
    have hci : Prov Δ1 _ := cons_inj (andEL assumeHead)
    exact andI (andEL hci) (repZero_congr (to900v 700) (to900v 720) (to900v 700) (to900v 711)
      (eqRefl _) (eqSymm (andER hci)) (andER assumeHead))
  have hInst := inst_closed_fn3 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (repZero_boundIn _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (repZero_boundIn _ _)))
    (fun _ _ _ v hv _ => by simp only [F, Form.subst, Form.and, Term.subst, consT_subst, repZero_subst _ _ v (hv.imp (by omega) id)])
    hn ha hw hClosed
  exact impE hInst h

theorem repZero_total {Γ : List Form} (outVar : Nat) {n : Term}
    (ho : outVar < 800) (hn : TermBelow 800 n) (ho_n : outVar ∉ n.vars) :
    Prov Γ (.ex outVar (RepZero n (.var outVar))) := by
  have hClosed : Prov [] (.all 700 (.ex 710 (RepZero (.var 700) (.var 710)))) := by
    refine indOn 700 (.ex 710 (RepZero (.var 700) (.var 710))) (freshInCtx_nil _) ?_ ?_
    · rw [show (Form.ex 710 (RepZero (.var 700) (.var 710))).subst 700 .zero = .ex 710 (RepZero .zero (.var 710)) by
        simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
          repZero_subst _ _ 700 (Or.inl (by decide)), Term.subst]]
      refine exI_below 710 .zero _ (repZero_boundIn _ _) tb0 ?_
      rw [repZero_subst _ _ 710 (Or.inl (by decide))]
      simpa only [Term.subst, ↓reduceIte] using (repZero_zero (Γ := []))
    · rw [show (Form.ex 710 (RepZero (.var 700) (.var 710))).subst 700 (.succ (.var 700)) =
          .ex 710 (RepZero (.succ (.var 700)) (.var 710)) by
        simp only [Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
          repZero_subst _ _ 700 (Or.inl (by decide)), Term.subst]]
      refine exE 710 (freshInCtx_cons (not_mem_freeVars_ex_self 710 _) (freshInCtx_nil _))
        (not_mem_freeVars_ex_self 710 _) assumeHead ?_
      refine exI_below 710 (consT .zero (.var 710)) _ (repZero_boundIn _ _) (termBelow_consT tb0 (tbv 710)) ?_
      rw [repZero_subst _ _ 710 (Or.inl (by decide))]
      simp only [Term.subst, show (700 : Nat) ≠ 710 by decide, ↓reduceIte]
      exact repZero_succ (tbv 700) (tbv 710) assumeHead
  have hInst := inst_closed_ex1 (Γ := Γ) 700 710 outVar (RepZero (.var 700) (.var 710)) n
    (by decide) (by decide) ho (repZero_boundIn _ _)
    (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) hn ?_ hClosed
  · simp only [repZero_subst _ _ 700 (Or.inl (by decide)), repZero_subst _ _ 710 (Or.inl (by decide)),
      repZero_subst _ _ 910 (Or.inr (by decide)), repZero_subst _ _ 911 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 700 by decide, show (910 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
      term_subst_of_not_free n 911 (.var outVar) (termBelow_not_mem hn (by omega))] at hInst
    exact hInst
  · simp only [repZero_subst _ _ 700 (Or.inl (by decide)), repZero_subst _ _ 710 (Or.inl (by decide)),
      repZero_subst _ _ 910 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 700 by decide, show (910 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 910 by decide, ↓reduceIte]
    exact repZero_not_free ho_n (by simp [Term.vars]; omega)

theorem repZero_unique {Γ : List Form} {n w1 w2 : Term}
    (hn : TermBelow 800 n) (hw1 : TermBelow 800 w1) (hw2 : TermBelow 800 w2)
    (h1 : Prov Γ (RepZero n w1)) (h2 : Prov Γ (RepZero n w2)) : Prov Γ (.eq w1 w2) := by
  let F (n' a b : Term) : Form := .imp (RepZero n' a) (.imp (RepZero n' b) (.eq a b))
  have hB : ∀ n' a b, AllBoundIn 800 906 (F n' a b) := fun _ _ _ =>
    allBoundIn_imp (repZero_boundIn _ _) (allBoundIn_imp (repZero_boundIn _ _) (allBoundIn_eq _ _ _ _))
  have hFV : ∀ n' a b z, z ∈ (F n' a b).freeVars → z ∈ n'.vars ∨ z ∈ a.vars ∨ z ∈ b.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1' | h2' | h3'
    · exact (repZero_freeVars _ _ z h1').imp id Or.inl
    · exact (repZero_freeVars _ _ z h2').imp id Or.inr
    · exact Or.inr h3'
  have hSub : ∀ n' a b v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' a b).subst v s = F (n'.subst v s) (a.subst v s) (b.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.subst, repZero_subst _ _ v (hv.imp (by omega) id)]
  have hAll := nat_ind_fn2 (Γ := Γ) F hB hFV hSub
    (impI (impI (eqTrans (repZero_elim_zero (tbv 710) (weakHead assumeHead))
      (eqSymm (repZero_elim_zero (tbv 711) assumeHead)))))
    (impI (impI (by
      let Δ0 := [RepZero (.succ (.var 700)) (.var 711), RepZero (.succ (.var 700)) (.var 710),
                 .all 710 (.all 711 (F (.var 700) (.var 710) (.var 711)))]
      have hEx1 : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                 rcases hFV _ _ _ 720 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
      refine exE 720 hFr720 (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hEx1 ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hEx2 : Prov Δ1 _ := repZero_elim_succ 721 (by decide) (tbv 700) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (weakHead assumeHead)
      have hFr721 : FreshInCtx 721 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                   rcases hFV _ _ _ 721 hm.1.1 with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))))
      refine exE 721 hFr721 (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) hEx2 ?_
      let Δ2 := Form.and (.eq (.var 711) (consT .zero (.var 721))) (RepZero (.var 700) (.var 721)) :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn2 (fun a b => F (.var 700) a b) (fun _ _ => hB _ _ _)
        (fun z hz => by rcases hFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by simp only [hSub _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (tbv 721) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hEq : Prov Δ2 (.eq (.var 720) (.var 721)) :=
        impE (impE hIH (andER (weakHead assumeHead))) (andER assumeHead)
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (cons_congr (eqRefl .zero) hEq) (eqSymm (andEL assumeHead))))))
    hn hw1 hw2
  exact impE (impE hAll h1) h2

theorem repZero_isWord {Γ : List Form} {n w : Term}
    (hn : TermBelow 800 n) (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero n w)) : Prov Γ (IsWord w) := by
  let F (n' w' : Term) : Form := .imp (RepZero n' w') (IsWord w')
  have hB : ∀ n' w', AllBoundIn 800 906 (F n' w') := fun _ _ => allBoundIn_imp (repZero_boundIn _ _) (isWord_boundIn _)
  have hSub : ∀ n' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' w').subst v s = F (n'.subst v s) (w'.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, repZero_subst _ _ v (hv.imp (by omega) id), isWord_subst _ v (hv.imp (by omega) id)]
  have hAll := nat_ind_fn1 (Γ := Γ) F hB hSub
    (impI (isWord_congr (to900 tb0) (to900v 710) (eqSymm (repZero_elim_zero (tbv 710) assumeHead)) isWord_nil))
    (impI (by
      let Δ0 := [RepZero (.succ (.var 700)) (.var 710), .all 710 (F (.var 700) (.var 710))]
      have hEx : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by
            intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append] at hm
            rcases hm.1 with h | h
            · rcases repZero_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
            · have := isWord_freeVars _ 720 h; simp [Term.vars] at this) (freshInCtx_nil _))
      refine exE 720 hFr720 (isWord_not_free (by simp [Term.vars])) hEx ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hIH : Prov Δ1 _ := inst_all_fn1 (fun w' => F (.var 700) w') (fun _ => hB _ _)
        (fun _ v hv s => by simp only [hSub _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (weakHead (weakHead assumeHead))
      have hW720 : Prov Δ1 (IsWord (.var 720)) := impE hIH (andER assumeHead)
      exact isWord_congr (to900 (termBelow_consT tb0 (tbv 720))) (to900v 710) (eqSymm (andEL assumeHead))
        (isWord_cons tb0 (tbv 720) hW720)))
    hn hw
  exact impE hAll h

theorem repZero_add {Γ : List Form} {m n wm wn w : Term}
    (hm : TermBelow 800 m) (hn : TermBelow 800 n) (hwm : TermBelow 800 wm) (hwn : TermBelow 800 wn) (hw : TermBelow 800 w)
    (h1 : Prov Γ (RepZero m wm)) (h2 : Prov Γ (RepZero n wn)) (hA : Prov Γ (App wm wn w)) :
    Prov Γ (RepZero (.add m n) w) := by
  let F (m' n' wm' wn' w' : Term) : Form :=
    .imp (RepZero m' wm') (.imp (RepZero n' wn') (.imp (App wm' wn' w') (RepZero (.add m' n') w')))
  have hB : ∀ m' n' wm' wn' w', AllBoundIn 800 906 (F m' n' wm' wn' w') := fun _ _ _ _ _ =>
    allBoundIn_imp (repZero_boundIn _ _) (allBoundIn_imp (repZero_boundIn _ _)
      (allBoundIn_imp (app_boundIn _ _ _) (repZero_boundIn _ _)))
  have hFV : ∀ m' n' wm' wn' w' z, z ∈ (F m' n' wm' wn' w').freeVars →
      z ∈ m'.vars ∨ z ∈ n'.vars ∨ z ∈ wm'.vars ∨ z ∈ wn'.vars ∨ z ∈ w'.vars := fun _ _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1' | h2' | h3' | h4'
    · rcases repZero_freeVars _ _ z h1' with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))
    · rcases repZero_freeVars _ _ z h2' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases app_freeVars _ _ _ z h3' with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases repZero_freeVars _ _ z h4' with h | h
      · rcases List.mem_append.mp h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hSub : ∀ m' n' wm' wn' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F m' n' wm' wn' w').subst v s = F (m'.subst v s) (n'.subst v s) (wm'.subst v s) (wn'.subst v s) (w'.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      simp only [F, Form.subst, Term.subst, repZero_subst _ _ v (hv.imp (by omega) id), app_subst _ _ _ v (hv.imp (by omega) id)]
  let G (m' wm' w' : Term) : Form := F m' (.var 600) wm' (.var 601) w'
  let P : Form := .all 710 (.all 711 (G (.var 700) (.var 710) (.var 711)))
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (G s (.var 710) (.var 711))) := fun s => by
    simp only [P, G, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hSub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst, show (600 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide]
  have hInd : Prov [] (.all 700 P) := by
    refine indOn 700 P (freshInCtx_nil _) ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_))))
      let Δb := [App (.var 710) (.var 601) (.var 711), RepZero (.var 600) (.var 601), RepZero .zero (.var 710)]
      have hwm0 : Prov Δb (.eq (.var 710) .zero) := repZero_elim_zero (tbv 710) (weakHead (weakHead assumeHead))
      have hAp0 : Prov Δb (App .zero (.var 601) (.var 711)) :=
        app_congr (to900v 710) (to900v 601) (to900v 711) (to900 tb0) (to900v 601) (to900v 711)
          hwm0 (eqRefl _) (eqRefl _) assumeHead
      have hwEq : Prov Δb (.eq (.var 711) (.var 601)) := app_elim_nil (tbv 601) (tbv 711) hAp0
      exact repZero_congr (to900v 600) (to900v 601) (to900 (termBelow_add tb0 (tbv 600))) (to900v 711)
        (eqSymm (zeroAdd (.var 600))) (eqSymm hwEq) (weakHead assumeHead)
    · rw [hPsub]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [P] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [P, G, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ _ _ u hm.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
      refine allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (impI (impI (impI ?_))))
      let Δ0 := [App (.var 710) (.var 601) (.var 711), RepZero (.var 600) (.var 601),
                 RepZero (.succ (.var 700)) (.var 710), P]
      have hEx1 : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr 720 (by omega))))
      refine exE 720 hFr720 (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) hEx1 ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hApC : Prov Δ1 (App (consT .zero (.var 720)) (.var 601) (.var 711)) :=
        app_congr (to900v 710) (to900v 601) (to900v 711)
          (to900 (termBelow_consT tb0 (tbv 720))) (to900v 601) (to900v 711)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hEx2 : Prov Δ1 _ := app_elim_cons 721 (by decide) tb0 (tbv 720) (tbv 601) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) hApC
      have hFr721 : FreshInCtx 721 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr 721 (by omega)))))
      refine exE 721 hFr721 (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])) hEx2 ?_
      let Δ2 := Form.and (.eq (.var 711) (consT .zero (.var 721))) (App (.var 720) (.var 601) (.var 721)) :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn2 (fun wm' w' => G (.var 700) wm' w') (fun _ _ => hB _ _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by
          simp only [G, hSub _ _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst,
            show (700 : Nat) ≠ v by omega, show (600 : Nat) ≠ v by omega, show (601 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (tbv 721) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hRec : Prov Δ2 (RepZero (.add (.var 700) (.var 600)) (.var 721)) :=
        impE (impE (impE hIH (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)
      have hSuc : Prov Δ2 (RepZero (.succ (.add (.var 700) (.var 600))) (consT .zero (.var 721))) :=
        repZero_succ (termBelow_add (tbv 700) (tbv 600)) (tbv 721) hRec
      exact repZero_congr (to900 (termBelow_succ (termBelow_add (tbv 700) (tbv 600))))
        (to900 (termBelow_consT tb0 (tbv 721)))
        (to900 (termBelow_add (termBelow_succ (tbv 700)) (tbv 600))) (to900v 711)
        (eqSymm (succAdd (.var 700) (.var 600))) (eqSymm (andEL assumeHead)) hSuc
  have hClosed : Prov [] (.all 700 (.all 600 (.all 710 (.all 601 (.all 711 (F (.var 700) (.var 600) (.var 710) (.var 601) (.var 711))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 600 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _)
      (allI 601 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) ?_))))
    exact allE_self 711 _ (allE_self 710 _ (allE_self 700 _ hInd))
  have hInst := inst_closed5 (Γ := Γ) 700 600 710 601 711 (F (.var 700) (.var 600) (.var 710) (.var 601) (.var 711))
    m n wm wn w (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (hB _ _ _ _ _) hm hn hwm hwn hw hClosed
  rw [hSub _ _ _ _ _ 700 (Or.inl (by decide)), hSub _ _ _ _ _ 600 (Or.inl (by decide)),
      hSub _ _ _ _ _ 710 (Or.inl (by decide)), hSub _ _ _ _ _ 601 (Or.inl (by decide)),
      hSub _ _ _ _ _ 711 (Or.inl (by decide)),
      hSub _ _ _ _ _ 910 (Or.inr (by decide)), hSub _ _ _ _ _ 911 (Or.inr (by decide)),
      hSub _ _ _ _ _ 912 (Or.inr (by decide)), hSub _ _ _ _ _ 913 (Or.inr (by decide)),
      hSub _ _ _ _ _ 914 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (600 : Nat) ≠ 700 by decide, show (710 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 600 by decide, show (601 : Nat) ≠ 600 by decide, show (711 : Nat) ≠ 600 by decide,
    show (601 : Nat) ≠ 710 by decide, show (711 : Nat) ≠ 710 by decide, show (711 : Nat) ≠ 601 by decide,
    show (910 : Nat) ≠ 600 by decide, show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 601 by decide, show (910 : Nat) ≠ 711 by decide,
    show (911 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 601 by decide, show (911 : Nat) ≠ 711 by decide,
    show (912 : Nat) ≠ 601 by decide, show (912 : Nat) ≠ 711 by decide, show (913 : Nat) ≠ 711 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 913 by decide,
    term_subst_of_not_free m 911 n (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 912 wm (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 913 wn (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free m 914 w (termBelow_not_mem hm (by omega)),
    term_subst_of_not_free n 912 wm (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 913 wn (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free n 914 w (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free wm 913 wn (termBelow_not_mem hwm (by omega)),
    term_subst_of_not_free wm 914 w (termBelow_not_mem hwm (by omega)),
    term_subst_of_not_free wn 914 w (termBelow_not_mem hwn (by omega))] at hInst
  exact impE (impE (impE hInst h1) h2) hA

theorem repZero_rev {Γ : List Form} {n w : Term}
    (hn : TermBelow 800 n) (hw : TermBelow 800 w)
    (h : Prov Γ (RepZero n w)) : Prov Γ (Rev w w) := by
  let F (n' w' : Term) : Form := .imp (RepZero n' w') (Rev w' w')
  have hB : ∀ n' w', AllBoundIn 800 906 (F n' w') := fun _ _ => allBoundIn_imp (repZero_boundIn _ _) (rev_boundIn _ _)
  have hSub : ∀ n' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' w').subst v s = F (n'.subst v s) (w'.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, repZero_subst _ _ v (hv.imp (by omega) id), rev_subst _ _ v (hv.imp (by omega) id)]
  have hAll := nat_ind_fn1 (Γ := Γ) F hB hSub
    (impI (rev_congr (to900 tb0) (to900 tb0) (to900v 710) (to900v 710)
      (eqSymm (repZero_elim_zero (tbv 710) assumeHead)) (eqSymm (repZero_elim_zero (tbv 710) assumeHead)) rev_nil))
    (impI (by
      let Δ0 := [RepZero (.succ (.var 700)) (.var 710), .all 710 (F (.var 700) (.var 710))]
      have hEx : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by
            intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append] at hm
            rcases hm.1 with h | h
            · rcases repZero_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
            · rcases rev_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))
      refine exE 720 hFr720 (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hW720 : Prov Δ1 (IsWord (.var 720)) := repZero_isWord (tbv 700) (tbv 720) (andER assumeHead)
      have hExA : Prov Δ1 _ := app_total 721 (by decide) (tbv 720) (termBelow_consT tb0 tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hW720
      have hFr721 : FreshInCtx 721 Δ1 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (by
              intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append] at hm
              rcases hm.1 with h | h
              · rcases repZero_freeVars _ _ 721 h with h | h <;> simp [Term.vars] at h
              · rcases rev_freeVars _ _ 721 h with h | h <;> simp [Term.vars] at h) (freshInCtx_nil _)))
      refine exE 721 hFr721 (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) hExA ?_
      let Δ2 := App (.var 720) (consT .zero .zero) (.var 721) :: Δ1
      have hRz1 : Prov Δ2 (RepZero (.succ .zero) (consT .zero .zero)) := repZero_succ tb0 tb0 repZero_zero
      have hRzAdd : Prov Δ2 (RepZero (.add (.var 700) (.succ .zero)) (.var 721)) :=
        repZero_add (tbv 700) (termBelow_succ tb0) (tbv 720) (termBelow_consT tb0 tb0) (tbv 721)
          (andER (weakHead assumeHead)) hRz1 assumeHead
      have hAddEq : Prov Δ2 (.eq (.add (.var 700) (.succ .zero)) (.succ (.var 700))) :=
        eqTrans (addSucc (.var 700) .zero) (congrSucc (addZero (.var 700)))
      have hRzSuc : Prov Δ2 (RepZero (.succ (.var 700)) (.var 721)) :=
        repZero_congr (to900 (termBelow_add (tbv 700) (termBelow_succ tb0))) (to900v 721)
          (to900 (termBelow_succ (tbv 700))) (to900v 721) hAddEq (eqRefl _) hRzAdd
      have hEqW : Prov Δ2 (.eq (.var 721) (.var 710)) :=
        repZero_unique (termBelow_succ (tbv 700)) (tbv 721) (tbv 710) hRzSuc (weakHead (weakHead assumeHead))
      have hApW : Prov Δ2 (App (.var 720) (consT .zero .zero) (.var 710)) :=
        app_congr (to900v 720) (to900 (termBelow_consT tb0 tb0)) (to900v 721)
          (to900v 720) (to900 (termBelow_consT tb0 tb0)) (to900v 710) (eqRefl _) (eqRefl _) hEqW assumeHead
      have hIH : Prov Δ2 _ := inst_all_fn1 (fun w' => F (.var 700) w') (fun _ => hB _ _)
        (fun _ v hv s => by simp only [hSub _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (weakHead (weakHead (weakHead assumeHead)))
      have hRev720 : Prov Δ2 (Rev (.var 720) (.var 720)) := impE hIH (andER (weakHead assumeHead))
      have hRevC : Prov Δ2 (Rev (consT .zero (.var 720)) (.var 710)) :=
        rev_cons tb0 (tbv 720) (tbv 720) (tbv 710) (weakHead hW720) hRev720 hApW
      exact rev_congr (to900 (termBelow_consT tb0 (tbv 720))) (to900v 710) (to900v 710) (to900v 710)
        (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) hRevC))
    hn hw
  exact impE hAll h

/-! ### 3.2 `AllZero(w)` Horn predicate and `splitLeadingZeros` / `splitTrailingZeros` -/

def allZeroBody : HornBody :=
  .or
    (.pure (.eq (.var hornV) .zero))
    (.ex hv0 (.and (.pure (.eq (.var hornV) (consT .zero (.var hv0)))) (.req (.var hv0))))

theorem allZeroBody_valid : allZeroBody.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   by decide, by decide, by decide, valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def AllZero (w : Term) : Form := hornDerivable allZeroBody w

theorem allZero_boundIn (w : Term) : AllBoundIn 800 906 (AllZero w) :=
  hornDerivable_boundIn allZeroBody_valid w

theorem allZero_freeVars (w : Term) : ∀ z ∈ (AllZero w).freeVars, z ∈ w.vars :=
  hornDerivable_freeVars allZeroBody_valid w

theorem allZero_not_free {w : Term} {z : Nat} (h : z ∉ w.vars) : z ∉ (AllZero w).freeVars :=
  fun hm => h (allZero_freeVars w z hm)

theorem allZero_subst (w : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (AllZero w).subst x s = AllZero (w.subst x s) :=
  hornDerivable_subst allZeroBody_valid w hx s

theorem allZero_eval_subst (t : Term) :
    (allZeroBody.eval (hornDerivable allZeroBody)).subst hornV t =
    .or (.eq t .zero) (.ex hv0 (.and (.eq t (consT .zero (.var hv0))) (AllZero (.var hv0)))) := by
  change (Form.or (.eq (.var hornV) .zero)
    (.ex hv0 (.and (.eq (.var hornV) (consT .zero (.var hv0))) (AllZero (.var hv0))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, ↓reduceIte, consT_subst,
    allZero_subst _ hornV (Or.inl (by decide)), Term.subst]

theorem allZero_congr {Γ : List Form} {w1 w2 : Term}
    (h1 : TermOutside 900 906 w1) (h2 : TermOutside 900 906 w2)
    (heq : Prov Γ (.eq w1 w2)) (hw : Prov Γ (AllZero w1)) : Prov Γ (AllZero w2) :=
  hornDerivable_congr_any allZeroBody_valid h1 h2 heq hw

theorem allZero_nil {Γ : List Form} : Prov Γ (AllZero .zero) := by
  refine horn_intro allZeroBody_valid tb0 ?_
  rw [allZero_eval_subst]; exact orIL (eqRefl _)

theorem allZero_cons {Γ : List Form} {w : Term} (hw : TermBelow 800 w) (h : Prov Γ (AllZero w)) :
    Prov Γ (AllZero (consT .zero w)) := by
  refine horn_intro allZeroBody_valid (termBelow_consT tb0 hw) ?_
  rw [allZero_eval_subst]
  refine orIR (exI_below hv0 w _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allZero_boundIn _)) hw ?_)
  rw [show (Form.and (.eq (consT .zero w) (consT .zero (.var hv0))) (AllZero (.var hv0))).subst hv0 w =
      .and (.eq (consT .zero w) (consT .zero w)) (AllZero w) by
    simp only [Form.and, Form.subst, consT_subst, allZero_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free w hv0 w (termBelow_not_mem hw (by omega))]]
  exact andI (eqRefl _) h

theorem allZero_elim_cons {Γ : List Form} {a w : Term}
    (ha : TermBelow 800 a) (hw : TermBelow 800 w) (h : Prov Γ (AllZero (consT a w))) :
    Prov Γ (.and (.eq a .zero) (AllZero w)) := by
  have hClosed : Prov [] (.imp (AllZero (consT a w)) (.and (.eq a .zero) (AllZero w))) := by
    refine impI ?_
    have he := horn_elim allZeroBody_valid (termBelow_consT ha hw)
      (assumeHead (Γ := []) (p := AllZero (consT a w)))
    rw [allZero_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (AllZero (consT a w)).freeVars ∧
        z ∉ (Form.and (.eq a .zero) (AllZero w)).freeVars := fun z hz =>
      ⟨allZero_not_free (not_mem_consT (termBelow_not_mem ha hz) (termBelow_not_mem hw hz)),
       not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem ha hz) (by simp [Term.vars]))
         (allZero_not_free (termBelow_not_mem hw hz))⟩
    refine orE he ?_ ?_
    · exact negE (cons_ne_zero a w) (assumeHead : Prov [_, _] _)
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      let Δ := [Form.and (.eq (consT a w) (consT .zero (.var hv0))) (AllZero (.var hv0)),
                Form.ex hv0 (.and (.eq (consT a w) (consT .zero (.var hv0))) (AllZero (.var hv0))),
                AllZero (consT a w)]
      have hci : Prov Δ _ := cons_inj (andEL assumeHead)
      exact andI (andEL hci) (allZero_congr (to900v hv0) (to900 hw) (eqSymm (andER hci)) (andER assumeHead))
  exact impE (ofDerives hClosed) h

theorem allZero_not_succ {Γ : List Form} {c w : Term}
    (hc : TermBelow 800 c) (hw : TermBelow 800 w) :
    Prov Γ (.neg (AllZero (consT (.succ c) w))) :=
  negI (negE (succNeZero c) (andEL (allZero_elim_cons (termBelow_succ hc) hw assumeHead)))

theorem allZero_of_repZero {Γ : List Form} {n w : Term}
    (hn : TermBelow 800 n) (hw : TermBelow 800 w) (h : Prov Γ (RepZero n w)) : Prov Γ (AllZero w) := by
  let F (n' w' : Term) : Form := .imp (RepZero n' w') (AllZero w')
  have hB : ∀ n' w', AllBoundIn 800 906 (F n' w') := fun _ _ => allBoundIn_imp (repZero_boundIn _ _) (allZero_boundIn _)
  have hSub : ∀ n' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' w').subst v s = F (n'.subst v s) (w'.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, repZero_subst _ _ v (hv.imp (by omega) id), allZero_subst _ v (hv.imp (by omega) id)]
  have hAll := nat_ind_fn1 (Γ := Γ) F hB hSub
    (impI (allZero_congr (to900 tb0) (to900v 710) (eqSymm (repZero_elim_zero (tbv 710) assumeHead)) allZero_nil))
    (impI (by
      let Δ0 := [RepZero (.succ (.var 700)) (.var 710), .all 710 (F (.var 700) (.var 710))]
      have hEx : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by
            intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append] at hm
            rcases hm.1 with h | h
            · rcases repZero_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
            · have := allZero_freeVars _ 720 h; simp [Term.vars] at this) (freshInCtx_nil _))
      refine exE 720 hFr720 (allZero_not_free (by simp [Term.vars])) hEx ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hIH : Prov Δ1 _ := inst_all_fn1 (fun w' => F (.var 700) w') (fun _ => hB _ _)
        (fun _ v hv s => by simp only [hSub _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (weakHead (weakHead assumeHead))
      exact allZero_congr (to900 (termBelow_consT tb0 (tbv 720))) (to900v 710) (eqSymm (andEL assumeHead))
        (allZero_cons (tbv 720) (impE hIH (andER assumeHead)))))
    hn hw
  exact impE hAll h

theorem allZero_to_repZero {Γ : List Form} (nVar : Nat) {w : Term}
    (hn : nVar < 800) (hw : TermBelow 800 w) (hn_w : nVar ∉ w.vars)
    (hW : Prov Γ (IsWord w)) (hZ : Prov Γ (AllZero w)) :
    Prov Γ (.ex nVar (RepZero (.var nVar) w)) := by
  let P : Form := .imp (AllZero (.var 700)) (.ex 710 (RepZero (.var 710) (.var 700)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (repZero_boundIn _ _)))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | ⟨h2, hne⟩
    · have := allZero_freeVars _ z h1; simp [Term.vars] at this; omega
    · rcases repZero_freeVars _ _ z h2 with h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .imp (AllZero s) (.ex 710 (RepZero (.var 710) s)) := fun s => by
    simp only [P, Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, ↓reduceIte,
      allZero_subst _ 700 (Or.inl (by decide)), repZero_subst _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine impI (exI_below 710 .zero _ (repZero_boundIn _ _) tb0 ?_)
      rw [repZero_subst _ _ 710 (Or.inl (by decide))]
      simpa only [Term.subst, ↓reduceIte] using (repZero_zero (Γ := [AllZero .zero]))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      refine impI ?_
      let Δ0 := [AllZero (consT (.var 702) (.var 703)),
                 .imp (AllZero (.var 703)) (.ex 710 (RepZero (.var 710) (.var 703))),
                 IsWord (.var 703)]
      have hEc : Prov Δ0 _ := allZero_elim_cons (tbv 702) (tbv 703) assumeHead
      have hEx : Prov Δ0 _ := impE (weakHead assumeHead) (andER hEc)
      have hFr710 : FreshInCtx 710 Δ0 :=
        freshInCtx_cons (allZero_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_imp (allZero_not_free (by simp [Term.vars])) (not_mem_freeVars_ex_self 710 _))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      refine exE 710 hFr710 (not_mem_freeVars_ex_self 710 _) hEx ?_
      let Δ1 := RepZero (.var 710) (.var 703) :: Δ0
      refine exI_below 710 (.succ (.var 710)) _ (repZero_boundIn _ _) (termBelow_succ (tbv 710)) ?_
      rw [repZero_subst _ _ 710 (Or.inl (by decide))]
      simp only [consT_subst, Term.subst, show (702 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte]
      exact repZero_congr (to900 (termBelow_succ (tbv 710))) (to900 (termBelow_consT tb0 (tbv 703)))
        (to900 (termBelow_succ (tbv 710))) (to900 (termBelow_consT (tbv 702) (tbv 703)))
        (eqRefl _) (cons_congr (eqSymm (andEL (weakHead hEc))) (eqRefl _))
        (repZero_succ (tbv 710) (tbv 703) assumeHead)
  -- Bounce 700 → 910, 710 → 911, instantiate at w, rename 911 → nVar
  have hE1 := allE_ge906 (lo := 0) 700 910 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_mono (by omega) (by omega) hPbound)) (by omega) hW'
  rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) =
      .imp (IsWord (.var 910)) (.imp (AllZero (.var 910)) (.ex 710 (RepZero (.var 710) (.var 910)))) by
    simp only [Form.subst, isWord_subst _ 700 (Or.inl (by decide)), hPsub, Term.subst, ↓reduceIte]] at hE1
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.imp (AllZero (.var 910)) (.ex 911 (RepZero (.var 911) (.var 910)))))) := by
    refine allI 910 (freshInCtx_nil _) (impI (impI ?_))
    have h710 := impE (impE (weakHead (weakHead hE1)) (weakHead assumeHead)) assumeHead
    have hRen := ex_rename_to (lo := 800) (hi := 906) 710 911 (repZero_boundIn _ _)
      (Or.inl (by decide)) (by decide) (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (Or.inr (by decide)) h710
    simpa only [repZero_subst _ _ 710 (Or.inl (by decide)), Term.subst, show (910 : Nat) ≠ 710 by decide, ↓reduceIte] using hRen
  have hI1 := allE_below (lo := 800) (hi := 920) 910 w _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (repZero_boundIn _ _)))))
    hw (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), allZero_subst _ 910 (Or.inr (by decide)),
    repZero_subst _ _ 910 (Or.inr (by decide)), Term.subst] at hI1
  have hEx911 := impE (impE hI1 hW) hZ
  have hFin := ex_rename_to (lo := 800) (hi := 906) 911 nVar (repZero_boundIn _ _)
    (Or.inr (by decide)) (by omega) (repZero_not_free (by simp [Term.vars]; omega) hn_w) (Or.inl hn) hEx911
  simpa only [repZero_subst _ _ 911 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free w 911 (.var nVar) (termBelow_not_mem hw (by omega))] using hFin

theorem allZero_app {Γ : List Form} {u v w : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hWv : Prov Γ (IsWord v))
    (hZu : Prov Γ (AllZero u)) (hZv : Prov Γ (AllZero v)) (hA : Prov Γ (App u v w)) :
    Prov Γ (AllZero w) := by
  let F (u' v' w' : Term) : Form :=
    .imp (IsWord u') (.imp (IsWord v') (.imp (AllZero u') (.imp (AllZero v') (.imp (App u' v' w') (AllZero w')))))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_)))))))
    let Δ0 := [App (.var 700) (.var 710) (.var 711), AllZero (.var 710), AllZero (.var 700), IsWord (.var 710), IsWord (.var 700)]
    have hEx1 : Prov Δ0 _ := allZero_to_repZero 720 (by decide) (tbv 700) (by simp [Term.vars])
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))
    have hFr720 : FreshInCtx 720 Δ0 :=
      freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
          (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
    refine exE 720 hFr720 (allZero_not_free (by simp [Term.vars])) hEx1 ?_
    let Δ1 := RepZero (.var 720) (.var 700) :: Δ0
    have hEx2 : Prov Δ1 _ := allZero_to_repZero 721 (by decide) (tbv 710) (by simp [Term.vars])
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead))
    have hFr721 : FreshInCtx 721 Δ1 :=
      freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
            (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))))))
    refine exE 721 hFr721 (allZero_not_free (by simp [Term.vars])) hEx2 ?_
    let Δ2 := RepZero (.var 721) (.var 710) :: Δ1
    have hAdd : Prov Δ2 _ := repZero_add (tbv 720) (tbv 721) (tbv 700) (tbv 710) (tbv 711)
      (weakHead assumeHead) assumeHead (weakHead (weakHead assumeHead))
    exact allZero_of_repZero (termBelow_add (tbv 720) (tbv 721)) (tbv 711) hAdd
  have hInst := inst_closed_fn3 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (allZero_boundIn _)
        (allBoundIn_imp (app_boundIn _ _ _) (allZero_boundIn _))))))
    (fun _ _ _ v hv _ => by
      simp only [F, Form.subst, isWord_subst _ v (hv.imp (by omega) id),
        allZero_subst _ v (hv.imp (by omega) id), app_subst _ _ _ v (hv.imp (by omega) id)])
    hu hv hw hClosed
  exact impE (impE (impE (impE (impE hInst hWu) hWv) hZu) hZv) hA

theorem allZero_rev {Γ : List Form} {u v : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (hWu : Prov Γ (IsWord u)) (hZu : Prov Γ (AllZero u)) (hR : Prov Γ (Rev u v)) :
    Prov Γ (AllZero v) := by
  let F (u' v' : Term) : Form := .imp (IsWord u') (.imp (AllZero u') (.imp (Rev u' v') (AllZero v')))
  have hClosed : Prov [] (.all 700 (.all 710 (F (.var 700) (.var 710)))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (impI (impI (impI ?_))))
    let Δ0 := [Rev (.var 700) (.var 710), AllZero (.var 700), IsWord (.var 700)]
    have hEx : Prov Δ0 _ := allZero_to_repZero 720 (by decide) (tbv 700) (by simp [Term.vars])
      (weakHead (weakHead assumeHead)) (weakHead assumeHead)
    have hFr720 : FreshInCtx 720 Δ0 :=
      freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (allZero_not_free (by simp [Term.vars]))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
    refine exE 720 hFr720 (allZero_not_free (by simp [Term.vars])) hEx ?_
    let Δ1 := RepZero (.var 720) (.var 700) :: Δ0
    have hRself : Prov Δ1 (Rev (.var 700) (.var 700)) := repZero_rev (tbv 720) (tbv 700) assumeHead
    have hEq : Prov Δ1 (.eq (.var 700) (.var 710)) :=
      rev_unique (tbv 700) (tbv 700) (tbv 710) (weakHead (weakHead (weakHead assumeHead))) hRself (weakHead assumeHead)
    exact allZero_congr (to900v 700) (to900v 710) hEq (weakHead (weakHead assumeHead))
  have hInst := inst_closed_fn2 (Γ := Γ) F
    (fun _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allZero_boundIn _) (allBoundIn_imp (rev_boundIn _ _) (allZero_boundIn _))))
    (fun _ _ v' hv' _ => by
      simp only [F, Form.subst, isWord_subst _ v' (hv'.imp (by omega) id),
        allZero_subst _ v' (hv'.imp (by omega) id), rev_subst _ _ v' (hv'.imp (by omega) id)])
    hu hv hClosed
  exact impE (impE (impE hInst hWu) hZu) hR

/-- Split leading zeros from any word `w`:
    either `AllZero w`, or `∃ z c ds rz, IsWord ds ∧ RepZero z rz ∧ App rz (consT (succ c) ds) w`. -/
theorem splitLeadingZeros {Γ : List Form} (zV cV dsV rzV : Nat) {w : Term}
    (hz : zV < 800) (hc : cV < 800) (hds : dsV < 800) (hrz : rzV < 800)
    (h12 : zV ≠ cV) (h13 : zV ≠ dsV) (h14 : zV ≠ rzV) (h23 : cV ≠ dsV) (h24 : cV ≠ rzV) (h34 : dsV ≠ rzV)
    (hw : TermBelow 800 w)
    (hz_w : zV ∉ w.vars) (hc_w : cV ∉ w.vars) (hds_w : dsV ∉ w.vars) (hrz_w : rzV ∉ w.vars)
    (hW : Prov Γ (IsWord w)) :
    Prov Γ (.or (AllZero w)
      (.ex zV (.ex cV (.ex dsV (.ex rzV
        (.and (IsWord (.var dsV))
          (.and (RepZero (.var zV) (.var rzV))
                (App (.var rzV) (consT (.succ (.var cV)) (.var dsV)) w)))))))) := by
  let splitBody (z c ds rz w' : Term) : Form :=
    .and (IsWord ds) (.and (RepZero z rz) (App rz (consT (.succ c) ds) w'))
  let splitEx (z c ds rz : Nat) (w' : Term) : Form :=
    .ex z (.ex c (.ex ds (.ex rz (splitBody (.var z) (.var c) (.var ds) (.var rz) w'))))
  let P : Form := .or (AllZero (.var 700)) (splitEx 710 711 712 713 (.var 700))
  have hBodyB : ∀ z c ds rz w', AllBoundIn 800 906 (splitBody z c ds rz w') := fun _ _ _ _ _ =>
    allBoundIn_and (isWord_boundIn _) (allBoundIn_and (repZero_boundIn _ _) (app_boundIn _ _ _))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_or (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))))
  have hPfree : FormBelow 701 P := fun v hv => by
    simp only [P, splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter,
      List.mem_append, bne_iff_ne, ne_eq] at hv
    rcases hv with h1 | ⟨⟨⟨⟨h2 | h3 | h4, h13⟩, h12⟩, h11⟩, h10⟩
    · have := allZero_freeVars _ v h1; simp [Term.vars] at this; omega
    · have := isWord_freeVars _ v h2; simp [Term.vars] at this; omega
    · rcases repZero_freeVars _ _ v h3 with h | h <;> simp [Term.vars] at h <;> omega
    · rcases app_freeVars _ _ _ v h4 with h | h | h
      · simp [Term.vars] at h; omega
      · exact absurd (by simpa [Term.vars] using h) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      · simp [Term.vars] at h; omega
  have hPsub : ∀ s, P.subst 700 s = .or (AllZero s) (splitEx 710 711 712 713 s) := fun s => by
    simp only [P, splitEx, splitBody, Form.or, Form.ex, Form.and, Form.subst,
      show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
      allZero_subst _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)),
      repZero_subst _ _ 700 (Or.inl (by decide)), app_subst _ _ _ 700 (Or.inl (by decide)),
      consT_subst, Term.subst]
  have hInd : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]; exact orIL allZero_nil
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      let Δ0 := [Form.or (AllZero (.var 703)) (splitEx 710 711 712 713 (.var 703)), IsWord (.var 703)]
      have hFr709 : FreshInCtx 709 Δ0 :=
        freshInCtx_cons (by
          intro hm; simp only [splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append] at hm
          rcases hm with h1 | ⟨⟨⟨⟨h2 | h3 | h4, _⟩, _⟩, _⟩, _⟩
          · have := allZero_freeVars _ 709 h1; simp [Term.vars] at this
          · have := isWord_freeVars _ 709 h2; simp [Term.vars] at this
          · rcases repZero_freeVars _ _ 709 h3 with h | h <;> simp [Term.vars] at h
          · rcases app_freeVars _ _ _ 709 h4 with h | h | h
            · simp [Term.vars] at h
            · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
            · simp [Term.vars] at h)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      have hGoalNF709 : 709 ∉ (Form.or (AllZero (consT (.var 702) (.var 703))) (splitEx 710 711 712 713 (consT (.var 702) (.var 703)))).freeVars := by
        intro hm; simp only [splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append] at hm
        rcases hm with h1 | ⟨⟨⟨⟨h2 | h3 | h4, _⟩, _⟩, _⟩, _⟩
        · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) (allZero_freeVars _ 709 h1)
        · have := isWord_freeVars _ 709 h2; simp [Term.vars] at this
        · rcases repZero_freeVars _ _ 709 h3 with h | h <;> simp [Term.vars] at h
        · rcases app_freeVars _ _ _ 709 h4 with h | h | h
          · simp [Term.vars] at h
          · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
          · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
      refine casesNat 709 (.var 702) (by simp [Term.vars]) hFr709 hGoalNF709 ?_ ?_
      · -- Case `702 = 0`: split IH on `703`
        let Δz := Form.eq (.var 702) .zero :: Δ0
        refine orE (weakHead (assumeHead : Prov Δ0 _)) ?_ ?_
        · -- `AllZero 703` → `AllZero (consT 702 703)`
          refine orIL (allZero_congr (to900 (termBelow_consT tb0 (tbv 703)))
            (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (cons_congr (eqSymm (weakHead assumeHead)) (eqRefl _)) (allZero_cons (tbv 703) assumeHead))
        · -- `splitEx 710 711 712 713 703` → witness `(succ 710, 711, 712, consT 0 713)`
          let Δs := splitEx 710 711 712 713 (.var 703) :: Δz
          have hFrS : ∀ u, 710 ≤ u → u ≤ 713 → FreshInCtx u Δz := fun u hlo hhi =>
            freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
              (freshInCtx_cons (by
                intro hm; simp only [splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
                rcases hm with h1 | ⟨⟨⟨⟨h2 | h3 | h4, h13⟩, h12⟩, h11⟩, h10⟩
                · have := allZero_freeVars _ u h1; simp [Term.vars] at this; omega
                · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
                · rcases repZero_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h <;> omega
                · rcases app_freeVars _ _ _ u h4 with h | h | h
                  · simp [Term.vars] at h; omega
                  · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
                  · simp [Term.vars] at h; omega)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
          have hGNF : ∀ u, 710 ≤ u → u ≤ 713 → u ∉ (Form.or (AllZero (consT (.var 702) (.var 703))) (splitEx 710 711 712 713 (consT (.var 702) (.var 703)))).freeVars := fun u hlo hhi hm => by
            simp only [splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
            rcases hm with h1 | ⟨⟨⟨⟨h2 | h3 | h4, h13⟩, h12⟩, h11⟩, h10⟩
            · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (allZero_freeVars _ u h1)
            · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
            · rcases repZero_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h <;> omega
            · rcases app_freeVars _ _ _ u h4 with h | h | h
              · simp [Term.vars] at h; omega
              · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
              · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          refine exE4 710 711 712 713
            (freshInCtx_cons (not_mem_freeVars_ex_self 710 _) (hFrS 710 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 711 _))) (hFrS 711 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 712 _))))) (hFrS 712 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 713 _))))))) (hFrS 713 (by omega) (by omega)))
            (hGNF 710 (by omega) (by omega)) (hGNF 711 (by omega) (by omega))
            (hGNF 712 (by omega) (by omega)) (hGNF 713 (by omega) (by omega)) assumeHead ?_
          let Δb := splitBody (.var 710) (.var 711) (.var 712) (.var 713) (.var 703) :: Δs
          refine orIR ?_
          refine exI 710 (.succ (.var 710)) _
            (safe_of_boundIn_below (lo := 711) (hi := 906)
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
              (termBelow_succ (termBelow_var (by omega)))) ?_
          simp only [splitBody, Form.ex, Form.and, Form.subst,
            show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
            show (702 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte,
            isWord_subst _ 710 (Or.inl (by decide)), repZero_subst _ _ 710 (Or.inl (by decide)),
            app_subst _ _ _ 710 (Or.inl (by decide)), consT_subst, Term.subst]
          refine exI_self 711 _ (exI_self 712 _ (exI_below 713 (consT .zero (.var 713)) _ (hBodyB _ _ _ _ _)
            (termBelow_consT tb0 (tbv 713)) ?_))
          simp only [Form.subst, isWord_subst _ 713 (Or.inl (by decide)),
            repZero_subst _ _ 713 (Or.inl (by decide)), app_subst _ _ _ 713 (Or.inl (by decide)),
            consT_subst, Term.subst,
            show (710 : Nat) ≠ 713 by decide, show (711 : Nat) ≠ 713 by decide, show (712 : Nat) ≠ 713 by decide,
            show (702 : Nat) ≠ 713 by decide, show (703 : Nat) ≠ 713 by decide, ↓reduceIte]
          have hWds : Prov Δb (IsWord (.var 712)) := andEL assumeHead
          have hRz : Prov Δb (RepZero (.succ (.var 710)) (consT .zero (.var 713))) :=
            repZero_succ (tbv 710) (tbv 713) (andEL (andER assumeHead))
          have hAp0 : Prov Δb (App (consT .zero (.var 713)) (consT (.succ (.var 711)) (.var 712)) (consT .zero (.var 703))) :=
            app_cons tb0 (tbv 713) (termBelow_consT (termBelow_succ (tbv 711)) (tbv 712)) (tbv 703) (andER (andER assumeHead))
          have hAp : Prov Δb (App (consT .zero (.var 713)) (consT (.succ (.var 711)) (.var 712)) (consT (.var 702) (.var 703))) :=
            app_congr (to900 (termBelow_consT tb0 (tbv 713))) (to900 (termBelow_consT (termBelow_succ (tbv 711)) (tbv 712)))
              (to900 (termBelow_consT tb0 (tbv 703)))
              (to900 (termBelow_consT tb0 (tbv 713))) (to900 (termBelow_consT (termBelow_succ (tbv 711)) (tbv 712)))
              (to900 (termBelow_consT (tbv 702) (tbv 703)))
              (eqRefl _) (eqRefl _) (cons_congr (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _)) hAp0
          exact andI hWds (andI hRz hAp)
      · -- Case `702 = succ 709`: witness `(0, 709, 703, 0)`
        let Δp := Form.eq (.var 702) (.succ (.var 709)) :: Δ0
        refine orIR ?_
        refine exI 710 .zero _
          (safe_of_boundIn_below (lo := 711) (hi := 906)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
            (termBelow_zero 711)) ?_
        simp only [splitBody, Form.ex, Form.and, Form.subst,
          show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide,
          show (702 : Nat) ≠ 710 by decide, show (703 : Nat) ≠ 710 by decide, ↓reduceIte,
          isWord_subst _ 710 (Or.inl (by decide)), repZero_subst _ _ 710 (Or.inl (by decide)),
          app_subst _ _ _ 710 (Or.inl (by decide)), consT_subst, Term.subst]
        refine exI 711 (.var 709) _
          (safe_of_boundIn_below (lo := 712) (hi := 906)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
            (termBelow_var (by decide))) ?_
        simp only [Form.subst,
          show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide,
          show (702 : Nat) ≠ 711 by decide, show (703 : Nat) ≠ 711 by decide, ↓reduceIte,
          isWord_subst _ 711 (Or.inl (by decide)), repZero_subst _ _ 711 (Or.inl (by decide)),
          app_subst _ _ _ 711 (Or.inl (by decide)), consT_subst, Term.subst]
        refine exI 712 (.var 703) _
          (safe_of_boundIn_below (lo := 713) (hi := 906)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
            (termBelow_var (by decide))) ?_
        simp only [Form.subst,
          show (713 : Nat) ≠ 712 by decide, show (709 : Nat) ≠ 712 by decide,
          show (702 : Nat) ≠ 712 by decide, show (703 : Nat) ≠ 712 by decide, ↓reduceIte,
          isWord_subst _ 712 (Or.inl (by decide)), repZero_subst _ _ 712 (Or.inl (by decide)),
          app_subst _ _ _ 712 (Or.inl (by decide)), consT_subst, Term.subst]
        refine exI_below 713 .zero _ (hBodyB _ _ _ _ _) tb0 ?_
        simp only [Form.subst,
          show (709 : Nat) ≠ 713 by decide, show (702 : Nat) ≠ 713 by decide, show (703 : Nat) ≠ 713 by decide, ↓reduceIte,
          isWord_subst _ 713 (Or.inl (by decide)), repZero_subst _ _ 713 (Or.inl (by decide)),
          app_subst _ _ _ 713 (Or.inl (by decide)), consT_subst, Term.subst]
        have hAp0 : Prov Δp (App .zero (consT (.succ (.var 709)) (.var 703)) (consT (.succ (.var 709)) (.var 703))) :=
          app_nil (termBelow_consT (termBelow_succ (tbv 709)) (tbv 703))
        have hAp : Prov Δp (App .zero (consT (.succ (.var 709)) (.var 703)) (consT (.var 702) (.var 703))) :=
          app_congr (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 709)) (tbv 703)))
            (to900 (termBelow_consT (termBelow_succ (tbv 709)) (tbv 703)))
            (to900 tb0) (to900 (termBelow_consT (termBelow_succ (tbv 709)) (tbv 703)))
            (to900 (termBelow_consT (tbv 702) (tbv 703)))
            (eqRefl _) (eqRefl _) (cons_congr (eqSymm assumeHead) (eqRefl _)) hAp0
        exact andI (weakHead (weakHead assumeHead)) (andI repZero_zero hAp)
  -- Bounce 700 → 910 and 710..713 → 911..914
  have hE1 := allE_ge906 (lo := 0) 700 910 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_mono (by omega) (by omega) hPbound)) (by omega) hInd
  rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) =
      .imp (IsWord (.var 910)) (.or (AllZero (.var 910)) (splitEx 710 711 712 713 (.var 910))) by
    simp only [Form.subst, isWord_subst _ 700 (Or.inl (by decide)), hPsub, Term.subst, ↓reduceIte]] at hE1
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.or (AllZero (.var 910)) (splitEx 911 912 913 914 (.var 910))))) := by
    refine allI 910 (freshInCtx_nil _) (impI ?_)
    have hD := impE (weakHead hE1) (assumeHead : Prov [IsWord (.var 910)] _)
    refine orE hD (orIL assumeHead) ?_
    have hFr : ∀ u, 710 ≤ u → u ≤ 713 → FreshInCtx u [IsWord (.var 910)] := fun u hlo hhi =>
      freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)
    have hNF : ∀ u, 710 ≤ u → u ≤ 713 → u ∉ (Form.or (AllZero (.var 910)) (splitEx 911 912 913 914 (.var 910))).freeVars := fun u hlo hhi hm => by
      simp only [splitEx, splitBody, Form.or, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with h1 | ⟨⟨⟨⟨h2 | h3 | h4, _⟩, _⟩, _⟩, _⟩
      · have := allZero_freeVars _ u h1; simp [Term.vars] at this; omega
      · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
      · rcases repZero_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h <;> omega
      · rcases app_freeVars _ _ _ u h4 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · simp [Term.vars] at h; omega
    refine exE4 710 711 712 713
      (freshInCtx_cons (not_mem_freeVars_ex_self 710 _) (hFr 710 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 711 _))) (hFr 711 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 712 _))))) (hFr 712 (by omega) (by omega)))
      (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 713 _))))))) (hFr 713 (by omega) (by omega)))
      (hNF 710 (by omega) (by omega)) (hNF 711 (by omega) (by omega))
      (hNF 712 (by omega) (by omega)) (hNF 713 (by omega) (by omega)) assumeHead ?_
    refine orIR ?_
    refine exI 911 (.var 710) _
      (safe_of_boundIn_below (lo := 800) (hi := 920)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
        (tbv 710)) ?_
    simp only [splitBody, Form.ex, Form.and, Form.subst,
      show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
      show (910 : Nat) ≠ 911 by decide, ↓reduceIte,
      isWord_subst _ 911 (Or.inr (by decide)), repZero_subst _ _ 911 (Or.inr (by decide)),
      app_subst _ _ _ 911 (Or.inr (by decide)), consT_subst, Term.subst]
    refine exI 912 (.var 711) _
      (safe_of_boundIn_below (lo := 800) (hi := 920)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
        (tbv 711)) ?_
    simp only [Form.subst,
      show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide,
      show (910 : Nat) ≠ 912 by decide, show (710 : Nat) ≠ 912 by decide, ↓reduceIte,
      isWord_subst _ 912 (Or.inr (by decide)), repZero_subst _ _ 912 (Or.inr (by decide)),
      app_subst _ _ _ 912 (Or.inr (by decide)), consT_subst, Term.subst]
    refine exI 913 (.var 712) _
      (safe_of_boundIn_below (lo := 800) (hi := 920)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
        (tbv 712)) ?_
    simp only [Form.subst,
      show (914 : Nat) ≠ 913 by decide, show (910 : Nat) ≠ 913 by decide,
      show (710 : Nat) ≠ 913 by decide, show (711 : Nat) ≠ 913 by decide, ↓reduceIte,
      isWord_subst _ 913 (Or.inr (by decide)), repZero_subst _ _ 913 (Or.inr (by decide)),
      app_subst _ _ _ 913 (Or.inr (by decide)), consT_subst, Term.subst]
    refine exI_below 914 (.var 713) _ (hBodyB _ _ _ _ _) (tbv 713) ?_
    simp only [Form.subst,
      show (910 : Nat) ≠ 914 by decide, show (710 : Nat) ≠ 914 by decide,
      show (711 : Nat) ≠ 914 by decide, show (712 : Nat) ≠ 914 by decide, ↓reduceIte,
      isWord_subst _ 914 (Or.inr (by decide)), repZero_subst _ _ 914 (Or.inr (by decide)),
      app_subst _ _ _ 914 (Or.inr (by decide)), consT_subst, Term.subst]
    exact assumeHead
  -- Instantiate 910 at `w`, then rename 911..914 → zV, cV, dsV, rzV via closed implication
  have hI1 := allE_below (lo := 800) (hi := 920) 910 w _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_or (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))))))
    hw (ofDerives (Γ := Γ) hHigh)
  simp only [splitBody, Form.or, Form.ex, Form.and, Form.subst,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), allZero_subst _ 910 (Or.inr (by decide)),
    repZero_subst _ _ 910 (Or.inr (by decide)), app_subst _ _ _ 910 (Or.inr (by decide)),
    consT_subst, Term.subst] at hI1
  have hRenClosed : Prov [] (.imp (splitEx 911 912 913 914 w) (splitEx zV cV dsV rzV w)) := by
    refine impI ?_
    have hFr : ∀ u, 911 ≤ u → u ≤ 914 → FreshInCtx u [splitEx 911 912 913 914 w] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [splitEx, splitBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨⟨h2 | h3 | h4, h14⟩, h13⟩, h12⟩, h11⟩
        · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
        · rcases repZero_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h4 with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · exact termBelow_not_mem hw (by omega) h) (freshInCtx_nil _)
    have hNF : ∀ u, 911 ≤ u → u ≤ 914 → u ∉ (splitEx zV cV dsV rzV w).freeVars := fun u hlo hhi hm => by
      simp only [splitEx, splitBody, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨⟨h2 | h3 | h4, _⟩, _⟩, _⟩, _⟩
      · have := isWord_freeVars _ u h2; simp [Term.vars] at this; omega
      · rcases repZero_freeVars _ _ u h3 with h | h <;> simp [Term.vars] at h <;> omega
      · rcases app_freeVars _ _ _ u h4 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · exact termBelow_not_mem hw (by omega) h
    refine exE4 911 912 913 914
      (hFr 911 (by omega) (by omega))
      (hFr 912 (by omega) (by omega))
      (hFr 913 (by omega) (by omega))
      (hFr 914 (by omega) (by omega))
      (hNF 911 (by omega) (by omega)) (hNF 912 (by omega) (by omega))
      (hNF 913 (by omega) (by omega)) (hNF 914 (by omega) (by omega)) assumeHead ?_
    refine exI zV (.var 911) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
        (termOutside_var_ge (by omega))) ?_
    simp only [splitBody, Form.ex, Form.and, Form.subst,
      Ne.symm h12, Ne.symm h13, Ne.symm h14, ↓reduceIte,
      isWord_subst _ zV (Or.inl (by omega)), repZero_subst _ _ zV (Or.inl (by omega)),
      app_subst _ _ _ zV (Or.inl (by omega)), consT_subst, Term.subst,
      term_subst_of_not_free w zV (.var 911) hz_w]
    refine exI cV (.var 912) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
        (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst,
      Ne.symm h23, Ne.symm h24, show (911 : Nat) ≠ cV by omega, ↓reduceIte,
      isWord_subst _ cV (Or.inl (by omega)), repZero_subst _ _ cV (Or.inl (by omega)),
      app_subst _ _ _ cV (Or.inl (by omega)), consT_subst, Term.subst,
      term_subst_of_not_free w cV (.var 912) hc_w]
    refine exI dsV (.var 913) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
        (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst,
      Ne.symm h34, show (911 : Nat) ≠ dsV by omega, show (912 : Nat) ≠ dsV by omega, ↓reduceIte,
      isWord_subst _ dsV (Or.inl (by omega)), repZero_subst _ _ dsV (Or.inl (by omega)),
      app_subst _ _ _ dsV (Or.inl (by omega)), consT_subst, Term.subst,
      term_subst_of_not_free w dsV (.var 913) hds_w]
    refine exI rzV (.var 914) _
      (safe_of_boundIn_outside (lo := 800) (hi := 906) (hBodyB _ _ _ _ _) (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst,
      show (911 : Nat) ≠ rzV by omega, show (912 : Nat) ≠ rzV by omega, show (913 : Nat) ≠ rzV by omega, ↓reduceIte,
      isWord_subst _ rzV (Or.inl (by omega)), repZero_subst _ _ rzV (Or.inl (by omega)),
      app_subst _ _ _ rzV (Or.inl (by omega)), consT_subst, Term.subst,
      term_subst_of_not_free w rzV (.var 914) hrz_w]
    exact assumeHead
  exact orE (impE hI1 hW) (orIL assumeHead) (orIR (impE (ofDerives hRenClosed) assumeHead))

end Stair28ToHardy.BattleOpsPA

import PAKit.Peel

/-!
# `AppendO`/`HardyStepO` Bridge and the 3-Level `ω³`-Peeling Tower (`peel_omega3`)

Completes the Hardy peeling layer inside `BeeperPA.Spec.PA` on top of `PAKit.Peel`:
1. `AppendO` algebra (`appendO_zero_right`, `appendO_isRawE0`, `appendO_assoc`,
   `repeatOmegaO_succ_right`, `appendO_ne_zero_right`, `appendO_isSuccO_iff`, `appendO_fundO`).
2. The 3-level peeling tower:
   - `peel_one` (`η + 1`: `x ↦ x + 1`, `T' < T`)
   - `peel_nat` (`η + k`: `x ↦ x + k`, `T' ≤ T`)
   - `peel_omega` (`η + ω`: `x ↦ 2x + 1`, `T' < T`)
   - `peel_omega_rep` (`η + ω·k`: `x ↦ ≥ 2^k · x`, `T' ≤ T`)
   - `peel_omega2` (`η + ω²`: `x ≥ 1 ↦ ≥ 2^(x+1)`, `T' < T`)
   - `peel_omega2_rep` (`η + ω²·k`: `x ≥ 1 ↦ ≥ IterPow2O k x`, `T' ≤ T`)
   - `peel_omega3` (`η + ω³`: `x ≥ 1 ↦ ≥ IterPow2O (x+1) x`, `T' < T`).
-/
namespace PAKit.Peel

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel

set_option autoImplicit false

private theorem allBoundIn_iff {lo hi : Nat} {a b : Form} (ha : AllBoundIn lo hi a) (hb : AllBoundIn lo hi b) :
    AllBoundIn lo hi (.iff a b) :=
  allBoundIn_and (allBoundIn_imp ha hb) (allBoundIn_imp hb ha)

private theorem allFreeBelow_iff {N : Nat} {a b : Form} (ha : AllFreeBelow N a) (hb : AllFreeBelow N b) :
    AllFreeBelow N (.iff a b) :=
  allFreeBelow_and (allFreeBelow_imp ha hb) (allFreeBelow_imp hb ha)

theorem inst01234 {Γ : List Form} {F : Form}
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

theorem inst012345 {Γ : List Form} {F : Form}
    (h : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 F)))))))
    (hB : AllBoundIn 800 906 F) {t0 t1 t2 t3 t4 t5 : Term}
    (ht0 : TermBelow 800 t0) (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) :
    Prov Γ ((((((((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 906 t0).subst 907 t1).subst 908 t2).subst 909 t3).subst 910 t4).subst 911 t5) := by
  have h0 := allE (Γ := []) 0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) hB)))))) (fun z hz => by simp [Term.vars] at hz; omega)) h
  simp only [Form.subst, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, ↓reduceIte] at h0
  have h1 := allE (Γ := []) 1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz))))) (fun z hz => by simp [Term.vars] at hz; omega)) h0
  simp only [Form.subst, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, ↓reduceIte] at h1
  have h2 := allE (Γ := []) 2 (.var 908) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)))) (fun z hz => by simp [Term.vars] at hz; omega)) h1
  simp only [Form.subst, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, ↓reduceIte] at h2
  have h3 := allE (Γ := []) 3 (.var 909) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz))) (fun z hz => by simp [Term.vars] at hz; omega)) h2
  simp only [Form.subst, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, ↓reduceIte] at h3
  have h4 := allE (Γ := []) 4 (.var 910) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)) (fun z hz => by simp [Term.vars] at hz; omega)) h3
  simp only [Form.subst, show (5 : Nat) ≠ 4 by omega, ↓reduceIte] at h4
  have h5 := allE (Γ := []) 5 (.var 911) _ (safe_of_boundIn_outside
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz)
    (fun z hz => by simp [Term.vars] at hz; omega)) h4
  have hB' : AllBoundIn 800 906 ((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz
  have g0 := allE 906 t0 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) hB')))))) ht0)
    (ofDerives (Γ := Γ) (Derives.gen 906 (Derives.gen 907 (Derives.gen 908 (Derives.gen 909 (Derives.gen 910 (Derives.gen 911 h5)))))))
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, ↓reduceIte] at g0
  have g1 := allE 907 t1 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy))))) ht1) g0
  simp only [Form.subst, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, ↓reduceIte] at g1
  have g2 := allE 908 t2 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy)))) ht2) g1
  simp only [Form.subst, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, ↓reduceIte] at g2
  have g3 := allE 909 t3 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy))) ht3) g2
  simp only [Form.subst, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, ↓reduceIte] at g3
  have g4 := allE 910 t4 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 912) (by omega) (by omega)
    (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy)) ht4) g3
  simp only [Form.subst, show (911 : Nat) ≠ 910 by omega, ↓reduceIte] at g4
  exact allE 911 t5 _ (safe_of_boundIn_below
    (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB' y hy) ht5) g4

theorem inst0123456 {Γ : List Form} {F : Form}
    (h : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 F))))))))
    (hB : AllBoundIn 800 906 F) {t0 t1 t2 t3 t4 t5 t6 : Term}
    (ht0 : TermBelow 800 t0) (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (ht3 : TermBelow 800 t3) (ht4 : TermBelow 800 t4) (ht5 : TermBelow 800 t5) (ht6 : TermBelow 800 t6) :
    Prov Γ ((((((((((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912)).subst 906 t0).subst 907 t1).subst 908 t2).subst 909 t3).subst 910 t4).subst 911 t5).subst 912 t6) := by
  have h0 := allE (Γ := []) 0 (.var 906) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))))))) (fun z hz => by simp [Term.vars] at hz; omega)) h
  simp only [Form.subst, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega, ↓reduceIte] at h0
  have h1 := allE (Γ := []) 1 (.var 907) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)))))) (fun z hz => by simp [Term.vars] at hz; omega)) h0
  simp only [Form.subst, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega, ↓reduceIte] at h1
  have h2 := allE (Γ := []) 2 (.var 908) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz))))) (fun z hz => by simp [Term.vars] at hz; omega)) h1
  simp only [Form.subst, show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega, ↓reduceIte] at h2
  have h3 := allE (Γ := []) 3 (.var 909) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)))) (fun z hz => by simp [Term.vars] at hz; omega)) h2
  simp only [Form.subst, show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, ↓reduceIte] at h3
  have h4 := allE (Γ := []) 4 (.var 910) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
      (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz))) (fun z hz => by simp [Term.vars] at hz; omega)) h3
  simp only [Form.subst, show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, ↓reduceIte] at h4
  have h5 := allE (Γ := []) 5 (.var 911) _ (safe_of_boundIn_outside (allBoundIn_all (lo := 0) (hi := 906) (by omega) (by omega)
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact allBoundIn_mono (by omega) (by omega) hB z hz)) (fun z hz => by simp [Term.vars] at hz; omega)) h4
  simp only [Form.subst, show (6 : Nat) ≠ 5 by omega, ↓reduceIte] at h5
  have h6 := allE (Γ := []) 6 (.var 912) _ (safe_of_boundIn_outside
    (fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz)
    (fun z hz => by simp [Term.vars] at hz; omega)) h5
  have hB' : AllBoundIn 800 906 (((((((F.subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912)) :=
    fun z hz => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hz; exact hB z hz
  have g0 := allE 906 t0 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB'))))))) ht0)
    (ofDerives (Γ := Γ) (Derives.gen 906 (Derives.gen 907 (Derives.gen 908 (Derives.gen 909 (Derives.gen 910 (Derives.gen 911 (Derives.gen 912 h6))))))))
  simp only [Form.subst, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega, ↓reduceIte] at g0
  have g1 := allE 907 t1 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy)))))) ht1) g0
  simp only [Form.subst, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega, ↓reduceIte] at g1
  have g2 := allE 908 t2 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy))))) ht2) g1
  simp only [Form.subst, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega, ↓reduceIte] at g2
  have g3 := allE 909 t3 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega) (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy)))) ht3) g2
  simp only [Form.subst, show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega, ↓reduceIte] at g3
  have g4 := allE 910 t4 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
      (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy))) ht4) g3
  simp only [Form.subst, show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, ↓reduceIte] at g4
  have g5 := allE 911 t5 _ (safe_of_boundIn_below (allBoundIn_all (lo := 800) (hi := 913) (by omega) (by omega)
    (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact allBoundIn_mono (by omega) (by omega) hB' y hy)) ht5) g4
  simp only [Form.subst, show (912 : Nat) ≠ 911 by omega, ↓reduceIte] at g5
  exact allE 912 t6 _ (safe_of_boundIn_below
    (fun y hy => by rw [boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst, boundVars_subst] at hy; exact hB' y hy) ht6) g5

/-! ## 1. `AppendO` Algebra & `HardyStepO` Bridge -/

theorem appendO_zero_right_closed : Derives (.all 0 (.imp (IsRawE0 (.var 0)) (AppendO (.var 0) zeroO (.var 0)))) := by
  let F := Form.imp (IsRawE0 (.var 0)) (AppendO (.var 0) zeroO (.var 0))
  have hBF : ValidIndBound F := validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (appendO_boundIn _ _ _))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_imp (allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega)))
    (allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_zeroO 1) (termBelow_var (by omega))))
  refine strongInd1 hBF (impI ?_)
  have hIHLow := allFreeBelow_IH1 hF1
  have hCtx : ∀ f ∈ [IsRawE0 (.var 0), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))], AllFreeBelow 1 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
    · have he := List.mem_singleton.mp h1; subst he; exact hIHLow
  have hQ1 : AllFreeBelow 1 (AppendO (.var 0) zeroO (.var 0)) :=
    allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_zeroO 1) (termBelow_var (by omega)))
  refine isRawE0_cases 10 11 (termBelow_var (x := 0) (by omega)) (by omega) (by omega) (by omega)
    (fun y hy => freshInCtx_of_below (N := 1) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ1)
    (freshInCtx_of_below (N := 1) hCtx (by omega)) (freshInCtx_of_below (N := 1) hCtx (by omega))
    (allFreeBelow_not_mem (N := 1) hQ1 (by omega)) (allFreeBelow_not_mem (N := 1) hQ1 (by omega))
    (by simp [Term.vars]) (by simp [Term.vars]) assumeHead ?_ ?_
  · exact appendO_congr (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800)
      (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 0) (by omega))
      (eqSymm assumeHead) (eqRefl _) (eqSymm assumeHead) (appendO_zero (termBelow_zeroO 800))
  · haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
    haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead)) (termBelow_var (x := 11) (by omega)) hLt
    simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hIH
    exact appendO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_zeroO 800)
      (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
      (termBelow_var (x := 0) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 0) (by omega))
      (eqSymm (andEL assumeHead)) (eqRefl _) (eqSymm (andEL assumeHead))
      (appendO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 11) (by omega))
        (impE hIH (andER (andER assumeHead))))

theorem appendO_zero_right {Γ : List Form} {a : Term} (ha : TermBelow 800 a) (hra : Prov Γ (IsRawE0 a)) :
    Prov Γ (AppendO a zeroO a) := by
  have hi := inst0 (Γ := Γ) appendO_zero_right_closed (allBoundIn_imp (isRawE0_boundIn _) (appendO_boundIn _ _ _)) ha
  simp only [Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte] at hi
  exact impE hi hra

theorem appendO_isRawE0_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 1)) (.imp (AppendO (.var 0) (.var 1) (.var 2)) (IsRawE0 (.var 2)))))))) := by
  let F := Form.all 700 (.all 701 (.imp (IsRawE0 (.var 0)) (.imp (IsRawE0 (.var 700)) (.imp (AppendO (.var 0) (.var 700) (.var 701)) (IsRawE0 (.var 701))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ z h2; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := hornDerivable_freeVars rawE0Body_valid _ z h4; simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_))))
    have hCtx : ∀ f ∈ [AppendO (.var 0) (.var 700) (.var 701), IsRawE0 (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (IsRawE0 (.var 701)) := allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsRawE0 (.var 701)).freeVars := fun v hv =>
      hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
    · exact isRawE0_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) (eqSymm (andER assumeHead)) (weakHead (weakHead assumeHead))
    · haveP hInv := isRawE0_cons_inv (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
        (isRawE0_congr (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
          (andEL assumeHead) (weakHead (weakHead (weakHead assumeHead))))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _))))
        (termBelow_var (x := 12) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hRaw12 := impE (impE (impE hI1 (andER hInv)) (weakHead (weakHead assumeHead))) (andER (andER assumeHead))
      exact isRawE0_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 701) (by omega))
        (eqSymm (andEL (andER assumeHead))) (isRawE0_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)) (andEL hInv) hRaw12)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _)))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, isRawE0_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem appendO_isRawE0 {Γ : List Form} {a b c : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hc : TermBelow 800 c)
    (hra : Prov Γ (IsRawE0 a)) (hrb : Prov Γ (IsRawE0 b)) (happ : Prov Γ (AppendO a b c)) :
    Prov Γ (IsRawE0 c) := by
  have hi := inst012 (Γ := Γ) appendO_isRawE0_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (isRawE0_boundIn _))))
    ha hb hc
  simp only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE hi hra) hrb) happ

theorem appendO_assoc_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (AppendO (.var 0) (.var 1) (.var 2)) (.imp (AppendO (.var 2) (.var 3) (.var 4))
      (.imp (AppendO (.var 1) (.var 3) (.var 5)) (AppendO (.var 0) (.var 5) (.var 4))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704
    (.imp (AppendO (.var 0) (.var 700) (.var 701)) (.imp (AppendO (.var 701) (.var 702) (.var 703))
    (.imp (AppendO (.var 700) (.var 702) (.var 704)) (AppendO (.var 0) (.var 704) (.var 703)))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨⟨h1 | (h2 | (h3 | h4)), hne4⟩, hne3⟩, hne2⟩, hne1⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h1); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI ?_)))))))
    have hCtx : ∀ f ∈ [AppendO (.var 700) (.var 702) (.var 704), AppendO (.var 701) (.var 702) (.var 703),
        AppendO (.var 0) (.var 700) (.var 701), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (AppendO (.var 0) (.var 704) (.var 703)) :=
      allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (AppendO (.var 0) (.var 704) (.var 703)).freeVars := fun v hv =>
      hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead)) ?_ ?_
    · haveP hEq := appendO_unique (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega))
        (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 703) (by omega))
        (weakHead assumeHead)
        (appendO_congr (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega))
          (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)))
      exact appendO_congr (termBelow_zeroO 800) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 704) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 703) (by omega))
        (eqSymm (andEL assumeHead)) (eqRefl _) hEq (appendO_zero (termBelow_var (x := 704) (by omega)))
    · haveP hApp1 := appendO_congr (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega))
        (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega))) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega))
        (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
      have hCtx13 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11))) (.and (.eq (.var 701) (consO (.var 10) (.var 12))) (AppendO (.var 11) (.var 700) (.var 12))),
          AppendO (.var 700) (.var 702) (.var 704), AppendO (.var 701) (.var 702) (.var 703),
          AppendO (.var 0) (.var 700) (.var 701), .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine appendO_cases 13 14 15 (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 12) (by omega)))
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) ⟨by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx13 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx13 f hf 13 (Or.inl (by omega)), fun f hf => hCtx13 f hf 14 (Or.inl (by omega)), fun f hf => hCtx13 f hf 15 (Or.inl (by omega))⟩
        ⟨hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega))⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        hApp1 (botE (negE (consO_ne_zero (.var 10) (.var 12)) (andEL assumeHead))) ?_
      haveP hc := consO_inj (andEL assumeHead)
      haveP hApp12 := appendO_congr (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 15) (by omega))
        (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 15) (by omega))
        (eqSymm (andER hc)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega] at hIH
      haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
            (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))))))) (termBelow_var (x := 12) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega,
        show (11 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hI1
      haveP hI3 := allE 703 (.var 15) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))))) (termBelow_var (x := 15) (by omega))) (allE_self 702 _ hI1)
      simp only [Form.subst, appendO_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (704 : Nat) ≠ 703 by omega, show (11 : Nat) ≠ 703 by omega, show (700 : Nat) ≠ 703 by omega,
        show (12 : Nat) ≠ 703 by omega, show (702 : Nat) ≠ 703 by omega] at hI3
      haveP hApp11 := impE (impE (impE (allE_self 704 _ hI3) (andER (andER (weakHead assumeHead)))) hApp12) (weakHead (weakHead assumeHead))
      exact appendO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 704) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 15) (by omega)))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 703) (by omega))
        (eqSymm (andEL (weakHead assumeHead))) (eqRefl _)
        (eqTrans (consO_congr (andEL hc) (eqRefl _)) (eqSymm (andEL (andER assumeHead))))
        (appendO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 15) (by omega)) hApp11)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (allI 5 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
  haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _))))))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives hMain))
  simp only [Form.subst, appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    show (704 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _))))))) (termBelow_var (by omega))) h2
  simp only [Form.subst, appendO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))))) (termBelow_var (by omega))) h3
  simp only [Form.subst, appendO_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (704 : Nat) ≠ 703 by omega, show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega,
    show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  have h5 := allE 704 (.var 5) _ (safe_of_boundIn_below
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _)))) (termBelow_var (by omega))) h4
  simp only [Form.subst, appendO_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega, show (2 : Nat) ≠ 704 by omega,
    show (3 : Nat) ≠ 704 by omega, show (4 : Nat) ≠ 704 by omega] at h5
  exact impE (impE (impE h5 (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead

theorem appendO_assoc {Γ : List Form} {a b ab c abc bc : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hab : TermBelow 800 ab)
    (hc : TermBelow 800 c) (habc : TermBelow 800 abc) (hbc : TermBelow 800 bc)
    (h1 : Prov Γ (AppendO a b ab)) (h2 : Prov Γ (AppendO ab c abc)) (h3 : Prov Γ (AppendO b c bc)) :
    Prov Γ (AppendO a bc abc) := by
  have hi := inst012345 (Γ := Γ) appendO_assoc_closed
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (appendO_boundIn _ _ _))))
    ha hb hab hc habc hbc
  simp only [Form.subst,
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 4) (Or.inl (by omega)), appendO_subst (x := 5) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    appendO_subst (x := 910) (Or.inr (by omega)), appendO_subst (x := 911) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b 908 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 909 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 910 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free b 911 _ (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free ab 909 _ (termBelow_not_mem hab (by omega)),
    term_subst_of_not_free ab 910 _ (termBelow_not_mem hab (by omega)),
    term_subst_of_not_free ab 911 _ (termBelow_not_mem hab (by omega)),
    term_subst_of_not_free c 910 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free c 911 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free abc 911 _ (termBelow_not_mem habc (by omega))] at hi
  exact impE (impE (impE hi h1) h2) h3

/-- `RepeatOmegaO e k r → AppendO r (omegaPowO e) (consO e r)`. -/
theorem repeatOmegaO_succ_right_closed :
    Derives (.all 0 (.all 1 (.all 2 (.imp (RepeatOmegaO (.var 1) (.var 0) (.var 2))
      (AppendO (.var 2) (omegaPowO (.var 1)) (consO (.var 1) (.var 2))))))) := by
  let P := Form.all 700 (.all 701 (.imp (RepeatOmegaO (.var 700) (.var 0) (.var 701))
    (AppendO (.var 701) (omegaPowO (.var 700)) (consO (.var 700) (.var 701)))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, consO_subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI ?_))
      haveP hEq := repeatOmegaO_unique (termBelow_var (x := 700) (by omega)) (termBelow_zero 800)
        (termBelow_zeroO 800) (termBelow_var (x := 701) (by omega)) (repeatOmegaO_zero (termBelow_var (x := 700) (by omega))) assumeHead
      exact appendO_congr (termBelow_zeroO 800) (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
        (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
        (termBelow_var (x := 701) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
        (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)))
        hEq (eqRefl _) (consO_congr (eqRefl _) hEq) (appendO_zero (termBelow_omegaPowO (termBelow_var (x := 700) (by omega))))
    · simp only [P, Form.subst, consO_subst, repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))) (freshInCtx_nil _)) (impI ?_))
      have hCtx : ∀ f ∈ [RepeatOmegaO (.var 700) (.succ (.var 0)) (.var 701), P], ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
            (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))))
      have hQlow : AllFreeBelow 800 (AppendO (.var 701) (omegaPowO (.var 700)) (consO (.var 700) (.var 701))) :=
        allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega))
          (termBelow_omegaPowO (termBelow_var (by omega))) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (AppendO (.var 701) (omegaPowO (.var 700)) (consO (.var 700) (.var 701))).freeVars :=
        fun v hv => hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
      refine repeatOmegaO_cases 10 11 12 (termBelow_var (x := 700) (by omega)) (termBelow_succ (termBelow_var (x := 0) (by omega)))
        (termBelow_var (x := 701) (by omega)) ⟨by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
        ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        assumeHead (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hR12 := repeatOmegaO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega))
        (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 12) (by omega))
        (eqRefl _) (eqSymm (succInj (andEL assumeHead))) (eqRefl _) (andER (andER assumeHead))
      haveP hIH := allE 701 (.var 12) _ (safe_of_boundIn_below
        (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (appendO_boundIn _ _ _)) (termBelow_var (x := 12) (by omega)))
        (allE_self 700 _ (weakHead (weakHead assumeHead)))
      simp only [Form.subst, consO_subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)),
        appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega] at hIH
      haveP hApp12 := impE hIH hR12
      exact appendO_congr (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega)))
        (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
        (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega))))
        (termBelow_var (x := 701) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
        (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)))
        (eqSymm (andEL (andER assumeHead))) (eqRefl _) (consO_congr (eqRefl _) (eqSymm (andEL (andER assumeHead))))
        (appendO_cons (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega))
          (termBelow_omegaPowO (termBelow_var (x := 700) (by omega)))
          (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 12) (by omega))) hApp12)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) ?_))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (appendO_boundIn _ _ _))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, consO_subst, repeatOmegaO_subst (x := 700) (Or.inl (by omega)),
    appendO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (appendO_boundIn _ _ _)) (termBelow_var (by omega))) h1
  simp only [Form.subst, consO_subst, repeatOmegaO_subst (x := 701) (Or.inl (by omega)),
    appendO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  exact h2

theorem repeatOmegaO_succ_right {Γ : List Form} {e k r : Term}
    (he : TermBelow 800 e) (hk : TermBelow 800 k) (hr : TermBelow 800 r)
    (h : Prov Γ (RepeatOmegaO e k r)) : Prov Γ (AppendO r (omegaPowO e) (consO e r)) := by
  have hi := inst012 (Γ := Γ) repeatOmegaO_succ_right_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (appendO_boundIn _ _ _)) hk he hr
  simp only [Form.subst, consO_subst,
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega))] at hi
  exact impE hi h

theorem appendO_ne_zero_cons_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (AppendO (.var 0) (consO (.var 1) (.var 2)) (.var 3))
      (.neg (.eq (.var 3) zeroO))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  have hCtx : ∀ f ∈ [AppendO (.var 0) (consO (.var 1) (.var 2)) (.var 3)], AllFreeBelow 4 f := by
    intro f hf; have he := List.mem_singleton.mp hf; subst he
    exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega))
      (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)))
  have hQ : AllFreeBelow 4 (.neg (.eq (.var 3) zeroO)) := allFreeBelow_neg (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_zeroO 4))
  refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega))
    (termBelow_consO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 3) (by omega))
    ⟨by omega, by omega, by omega⟩ (fun y hy => freshInCtx_of_below (N := 4) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    ⟨freshInCtx_of_below (N := 4) hCtx (by omega), freshInCtx_of_below (N := 4) hCtx (by omega), freshInCtx_of_below (N := 4) hCtx (by omega)⟩
    ⟨allFreeBelow_not_mem (N := 4) hQ (by omega), allFreeBelow_not_mem (N := 4) hQ (by omega), allFreeBelow_not_mem (N := 4) hQ (by omega)⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
    ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead
    (negI (negE (consO_ne_zero (.var 1) (.var 2)) (eqTrans (eqSymm (andER (weakHead assumeHead))) assumeHead)))
    (negI (negE (consO_ne_zero (.var 10) (.var 12)) (eqTrans (eqSymm (andEL (andER (weakHead assumeHead)))) assumeHead)))

theorem appendO_ne_zero_cons {Γ : List Form} {a e r c : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hr : TermBelow 800 r) (hc : TermBelow 800 c)
    (happ : Prov Γ (AppendO a (consO e r) c)) : Prov Γ (.neg (.eq c zeroO)) := by
  have hi := inst0123 (Γ := Γ) appendO_ne_zero_cons_closed
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_neg (allBoundIn_eq _ _ _ _))) ha he hr hc
  simp only [Form.subst, consO_subst,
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
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi happ

theorem isSuccO_cons_cons_iff_closed :
    Derives (.all 0 (.all 1 (.all 2 (.iff (IsSuccO (consO (.var 0) (consO (.var 1) (.var 2)))) (IsSuccO (consO (.var 1) (.var 2))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (iffI ?_
    (isSuccO_cons (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) assumeHead))))
  have hCtx : ∀ f ∈ [IsSuccO (consO (.var 0) (consO (.var 1) (.var 2)))], AllFreeBelow 3 f := by
    intro f hf; have he := List.mem_singleton.mp hf; subst he
    exact allFreeBelow_horn isSuccBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
  have hQ : AllFreeBelow 3 (IsSuccO (consO (.var 1) (.var 2))) :=
    allFreeBelow_horn isSuccBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega)))
  refine isSuccO_cases 10 11 12 (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_consO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))))
    ⟨by omega, by omega, by omega⟩ (fun y hy => freshInCtx_of_below (N := 3) hCtx (by omega)) (allFreeBelow_mono (by omega) hQ)
    ⟨freshInCtx_of_below (N := 3) hCtx (by omega), freshInCtx_of_below (N := 3) hCtx (by omega), freshInCtx_of_below (N := 3) hCtx (by omega)⟩
    ⟨allFreeBelow_not_mem (N := 3) hQ (by omega), allFreeBelow_not_mem (N := 3) hQ (by omega), allFreeBelow_not_mem (N := 3) hQ (by omega)⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩ assumeHead
    (botE (negE (consO_ne_zero (.var 1) (.var 2)) (andER (consO_inj assumeHead)))) ?_
  exact isSuccO_congr (termBelow_consO (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)))
    (termBelow_consO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
    (eqSymm (andER (consO_inj (andEL assumeHead)))) (andER assumeHead)

theorem isSuccO_cons_cons_elim {Γ : List Form} {e1 e2 r : Term}
    (he1 : TermBelow 800 e1) (he2 : TermBelow 800 e2) (hr : TermBelow 800 r)
    (h : Prov Γ (IsSuccO (consO e1 (consO e2 r)))) : Prov Γ (IsSuccO (consO e2 r)) := by
  have hi := inst012 (Γ := Γ) isSuccO_cons_cons_iff_closed
    (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _)) he1 he2 hr
  simp only [form_subst_iff, consO_subst,
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)), isSuccO_subst (x := 2) (Or.inl (by omega)),
    isSuccO_subst (x := 906) (Or.inr (by omega)), isSuccO_subst (x := 907) (Or.inr (by omega)), isSuccO_subst (x := 908) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 2 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free e1 907 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e1 908 _ (termBelow_not_mem he1 (by omega)),
    term_subst_of_not_free e2 908 _ (termBelow_not_mem he2 (by omega))] at hi
  exact iffEL hi h

theorem appendO_isSuccO_iff_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (AppendO (.var 0) (consO (.var 1) (.var 2)) (.var 3))
      (.iff (IsSuccO (.var 3)) (IsSuccO (consO (.var 1) (.var 2))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.imp (AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702))
    (.iff (IsSuccO (.var 702)) (IsSuccO (consO (.var 700) (.var 701)))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_of_boundIn
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨h1 | h2, hne2⟩, hne1⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h1)
      simp [consO_vars, Term.vars] at this; omega
    · by_cases hlt : z = 700 ∨ z = 701 ∨ z = 702 ∨ z < 1; · omega
      exact absurd h2 (not_mem_freeVars_iff
        (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega)))
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI ?_)))
    have hCtx : ∀ f ∈ [AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
      · have he := List.mem_singleton.mp h1; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (.iff (IsSuccO (.var 702)) (IsSuccO (consO (.var 700) (.var 701)))) :=
      allFreeBelow_iff (allFreeBelow_horn isSuccBody_valid (termBelow_var (by omega)))
        (allFreeBelow_horn isSuccBody_valid (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.iff (IsSuccO (.var 702)) (IsSuccO (consO (.var 700) (.var 701)))).freeVars :=
      fun v hv => not_mem_freeVars_iff
        (hornDerivable_not_free isSuccBody_valid (by simp [Term.vars]; omega))
        (hornDerivable_not_free isSuccBody_valid (by simp [consO_vars, Term.vars]; omega))
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega))
      (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 702) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ assumeHead ?_ ?_
    · exact iffI
        (isSuccO_congr (termBelow_var (x := 702) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)))
          (andER (weakHead assumeHead)) assumeHead)
        (isSuccO_congr (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 702) (by omega))
          (eqSymm (andER (weakHead assumeHead))) assumeHead)
    · haveP hLt := ltRwR (.var 11) (eqSymm (andEL assumeHead)) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead assumeHead)) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, form_subst_iff, consO_subst, appendO_subst (x := 0) (Or.inl (by omega)),
        isSuccO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega] at hIH
      haveP hI2 := allE 702 (.var 12) _ (safe_of_boundIn_below
        (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _)))
        (termBelow_var (x := 12) (by omega))) (allE_self 701 _ (allE_self 700 _ hIH))
      simp only [Form.subst, form_subst_iff, consO_subst, appendO_subst (x := 702) (Or.inl (by omega)),
        isSuccO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hI2
      haveP hSub := impE hI2 (andER (andER assumeHead))
      -- Unpack AppendO 11 (consO 700 701) 12 to show 12 = consO u v!
      have hCtx13 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 702) (consO (.var 10) (.var 12))) (AppendO (.var 11) (consO (.var 700) (.var 701)) (.var 12))),
          AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine appendO_cases 13 14 15 (termBelow_var (x := 11) (by omega))
        (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 12) (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx13 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx13 f hf 13 (Or.inl (by omega)), fun f hf => hCtx13 f hf 14 (Or.inl (by omega)), fun f hf => hCtx13 f hf 15 (Or.inl (by omega))⟩
        ⟨hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (andER (andER assumeHead)) ?_ ?_
      · refine iffI ?_ ?_
        · exact isSuccO_cons_cons_elim (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
            (isSuccO_congr (termBelow_var (x := 702) (by omega))
              (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))))
              (eqTrans (andEL (andER (weakHead (weakHead assumeHead)))) (consO_congr (eqRefl _) (andER (weakHead assumeHead)))) assumeHead)
        · exact isSuccO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))))
            (termBelow_var (x := 702) (by omega))
            (eqSymm (eqTrans (andEL (andER (weakHead (weakHead assumeHead)))) (consO_congr (eqRefl _) (andER (weakHead assumeHead)))))
            (isSuccO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) assumeHead)
      · refine iffI ?_ ?_
        · haveP hS12 := isSuccO_congr (termBelow_consO (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega)))
            (termBelow_var (x := 12) (by omega)) (eqSymm (andEL (andER (weakHead assumeHead))))
            (isSuccO_cons_cons_elim (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega))
              (isSuccO_congr (termBelow_var (x := 702) (by omega))
                (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega))))
                (eqTrans (andEL (andER (weakHead (weakHead assumeHead)))) (consO_congr (eqRefl _) (andEL (andER (weakHead assumeHead))))) assumeHead))
          exact iffEL (weakHead (weakHead hSub)) hS12
        · haveP hS12 := iffER (weakHead (weakHead hSub)) assumeHead
          exact isSuccO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega))))
            (termBelow_var (x := 702) (by omega))
            (eqSymm (eqTrans (andEL (andER (weakHead (weakHead assumeHead)))) (consO_congr (eqRefl _) (andEL (andER (weakHead assumeHead))))))
            (isSuccO_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega))
              (isSuccO_congr (termBelow_var (x := 12) (by omega)) (termBelow_consO (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 15) (by omega)))
                (andEL (andER (weakHead assumeHead))) hS12))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp only [Form.subst, form_subst_iff, consO_subst, appendO_subst (x := 700) (Or.inl (by omega)),
    isSuccO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _)))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_iff, consO_subst, appendO_subst (x := 701) (Or.inl (by omega)),
    isSuccO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (702 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _)))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, form_subst_iff, consO_subst, appendO_subst (x := 702) (Or.inl (by omega)),
    isSuccO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  exact h3

theorem appendO_isSuccO_iff {Γ : List Form} {a e r c : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hr : TermBelow 800 r) (hc : TermBelow 800 c)
    (happ : Prov Γ (AppendO a (consO e r) c)) : Prov Γ (.iff (IsSuccO c) (IsSuccO (consO e r))) := by
  have hi := inst0123 (Γ := Γ) appendO_isSuccO_iff_closed
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_iff (isSuccO_boundIn _) (isSuccO_boundIn _))) ha he hr hc
  simp only [Form.subst, form_subst_iff, consO_subst,
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)),
    isSuccO_subst (x := 2) (Or.inl (by omega)), isSuccO_subst (x := 3) (Or.inl (by omega)),
    isSuccO_subst (x := 906) (Or.inr (by omega)), isSuccO_subst (x := 907) (Or.inr (by omega)),
    isSuccO_subst (x := 908) (Or.inr (by omega)), isSuccO_subst (x := 909) (Or.inr (by omega)),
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
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE hi happ

theorem appendO_fundO_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.all 5 (.all 6 (.imp (AppendO (.var 0) (consO (.var 1) (.var 2)) (.var 3))
      (.imp (FundO (consO (.var 1) (.var 2)) (.var 4) (.var 5))
      (.imp (AppendO (.var 0) (.var 5) (.var 6)) (FundO (.var 3) (.var 4) (.var 6)))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
    (.imp (AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702))
    (.imp (FundO (consO (.var 700) (.var 701)) (.var 703) (.var 704))
    (.imp (AppendO (.var 0) (.var 704) (.var 705)) (FundO (.var 702) (.var 703) (.var 705))))))))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _))))))))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨⟨⟨h1 | (h2 | (h3 | h4)), hne5⟩, hne4⟩, hne3⟩, hne2⟩, hne1⟩
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h1); simp [consO_vars, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h2); simp [consO_vars, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars fundBody_valid _ z h4); simp [Term.vars] at this; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 704 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
      (allI 705 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _))
        (impI (impI (impI ?_))))))))
    have hCtx : ∀ f ∈ [AppendO (.var 0) (.var 704) (.var 705), FundO (consO (.var 700) (.var 701)) (.var 703) (.var 704),
        AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (FundO (.var 702) (.var 703) (.var 705)) :=
      allFreeBelow_horn fundBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (FundO (.var 702) (.var 703) (.var 705)).freeVars :=
      fun v hv => hornDerivable_not_free fundBody_valid (by simp [pair3T_vars, Term.vars]; omega)
    refine appendO_cases 10 11 12 (termBelow_var (x := 0) (by omega))
      (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 702) (by omega))
      ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)), fun f hf => hCtx f hf 12 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (weakHead (weakHead assumeHead)) ?_ ?_
    · haveP hEq705 := appendO_unique (termBelow_zeroO 800) (termBelow_var (x := 704) (by omega))
        (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega))
        (appendO_zero (termBelow_var (x := 704) (by omega)))
        (appendO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega))
          (termBelow_zeroO 800) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega))
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead))
      exact fundO_congr (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)))
        (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 704) (by omega))
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
        (eqSymm (andER assumeHead)) (eqRefl _) hEq705 (weakHead (weakHead assumeHead))
    · haveP hApp1 := appendO_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega))
        (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega))
        (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
      have hCtx13 : ∀ f ∈ [Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 702) (consO (.var 10) (.var 12))) (AppendO (.var 11) (consO (.var 700) (.var 701)) (.var 12))),
          AppendO (.var 0) (.var 704) (.var 705), FundO (consO (.var 700) (.var 701)) (.var 703) (.var 704),
          AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine appendO_cases 13 14 15 (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)))
        (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 705) (by omega)) ⟨by omega, by omega, by omega⟩
        (fun y hy f hf => hCtx13 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx13 f hf 13 (Or.inl (by omega)), fun f hf => hCtx13 f hf 14 (Or.inl (by omega)), fun f hf => hCtx13 f hf 15 (Or.inl (by omega))⟩
        ⟨hQnf 13 (Or.inl (by omega)), hQnf 14 (Or.inl (by omega)), hQnf 15 (Or.inl (by omega))⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        hApp1 (botE (negE (consO_ne_zero (.var 10) (.var 11)) (andEL assumeHead))) ?_
      haveP hc := consO_inj (andEL assumeHead)
      haveP hApp15 := appendO_congr (termBelow_var (x := 14) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 15) (by omega))
        (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 15) (by omega))
        (eqSymm (andER hc)) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hEq705 : .eq (.var 705) (consO (.var 10) (.var 15)) :=
        eqTrans (andEL (andER assumeHead)) (consO_congr (eqSymm (andEL hc)) (eqRefl _))
      haveP hLt := ltRwR (.var 11) (eqSymm (andEL (weakHead assumeHead))) (consO_tail_lt (.var 10) (.var 11))
      haveP hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (termBelow_var (x := 11) (by omega)) hLt
      simp only [F, Form.subst, consO_subst, appendO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega] at hIH
      haveP hI2 := allE 702 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
            (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))))))) (termBelow_var (x := 12) (by omega)))
        (allE_self 701 _ (allE_self 700 _ hIH))
      simp only [Form.subst, consO_subst, appendO_subst (x := 702) (Or.inl (by omega)), fundO_subst (x := 702) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega,
        show (11 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (701 : Nat) ≠ 702 by omega] at hI2
      haveP hI5 := allE 705 (.var 15) _ (safe_of_boundIn_below
        (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))) (termBelow_var (x := 15) (by omega)))
        (allE_self 704 _ (allE_self 703 _ hI2))
      simp only [Form.subst, consO_subst, appendO_subst (x := 705) (Or.inl (by omega)), fundO_subst (x := 705) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (11 : Nat) ≠ 705 by omega, show (700 : Nat) ≠ 705 by omega, show (701 : Nat) ≠ 705 by omega,
        show (12 : Nat) ≠ 705 by omega, show (703 : Nat) ≠ 705 by omega, show (704 : Nat) ≠ 705 by omega] at hI5
      haveP hF12 := impE (impE (impE hI5 (andER (andER (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))) hApp15
      -- Unpack AppendO 11 (consO 700 701) 12 to expose 12 = consO u v so fundO_cons_cons applies!
      have hCtx16 : ∀ f ∈ [Form.and (.eq (consO (.var 10) (.var 11)) (consO (.var 13) (.var 14)))
            (.and (.eq (.var 705) (consO (.var 13) (.var 15))) (AppendO (.var 14) (.var 704) (.var 15))),
          Form.and (.eq (.var 0) (consO (.var 10) (.var 11)))
            (.and (.eq (.var 702) (consO (.var 10) (.var 12))) (AppendO (.var 11) (consO (.var 700) (.var 701)) (.var 12))),
          AppendO (.var 0) (.var 704) (.var 705), FundO (consO (.var 700) (.var 701)) (.var 703) (.var 704),
          AppendO (.var 0) (consO (.var 700) (.var 701)) (.var 702),
          .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
          ∀ v, (16 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, consO_vars, Term.vars]; omega)
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)))
        · exact hCtx13 f h1 v (by omega)
      refine appendO_cases 16 17 18 (termBelow_var (x := 11) (by omega))
        (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 12) (by omega))
        ⟨by omega, by omega, by omega⟩ (fun y hy f hf => hCtx16 f hf y (Or.inr hy)) hQlow
        ⟨fun f hf => hCtx16 f hf 16 (Or.inl (by omega)), fun f hf => hCtx16 f hf 17 (Or.inl (by omega)), fun f hf => hCtx16 f hf 18 (Or.inl (by omega))⟩
        ⟨hQnf 16 (Or.inl (by omega)), hQnf 17 (Or.inl (by omega)), hQnf 18 (Or.inl (by omega))⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (andER (andER (weakHead assumeHead))) ?_ ?_
      · exact fundO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))))
          (termBelow_var (x := 703) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 15) (by omega)))
          (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          (eqTrans (consO_congr (eqRefl _) (eqSymm (andER assumeHead))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
          (eqRefl _) (eqSymm (weakHead hEq705))
          (fundO_cons_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))
            (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
            (fundO_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
              (termBelow_consO (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega))) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
              (andER assumeHead) (eqRefl _) (eqRefl _) (weakHead hF12)))
      · exact fundO_congr (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_consO (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 18) (by omega))))
          (termBelow_var (x := 703) (by omega)) (termBelow_consO (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 15) (by omega)))
          (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          (eqTrans (consO_congr (eqRefl _) (eqSymm (andEL (andER assumeHead)))) (eqSymm (andEL (andER (weakHead (weakHead assumeHead))))))
          (eqRefl _) (eqSymm (weakHead hEq705))
          (fundO_cons_cons (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 18) (by omega))
            (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
            (fundO_congr (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
              (termBelow_consO (termBelow_var (x := 16) (by omega)) (termBelow_var (x := 18) (by omega))) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 15) (by omega))
              (andEL (andER assumeHead)) (eqRefl _) (eqRefl _) (weakHead hF12)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (impI (impI (impI ?_)))))))))
  haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))))))))) (termBelow_var (by omega))) (allE_self 0 _ (ofDerives hMain))
  simp only [Form.subst, consO_subst, appendO_subst (x := 700) (Or.inl (by omega)), fundO_subst (x := 700) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    show (704 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 700 by omega, show (0 : Nat) ≠ 700 by omega] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _))))))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, consO_subst, appendO_subst (x := 701) (Or.inl (by omega)), fundO_subst (x := 701) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega,
    show (705 : Nat) ≠ 701 by omega, show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))))))) (termBelow_var (by omega))) h2
  simp only [Form.subst, consO_subst, appendO_subst (x := 702) (Or.inl (by omega)), fundO_subst (x := 702) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega] at h3
  have h4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
        (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _))))))) (termBelow_var (by omega))) h3
  simp only [Form.subst, consO_subst, appendO_subst (x := 703) (Or.inl (by omega)), fundO_subst (x := 703) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega,
    show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega] at h4
  have h5 := allE 704 (.var 5) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))))) (termBelow_var (by omega))) h4
  simp only [Form.subst, consO_subst, appendO_subst (x := 704) (Or.inl (by omega)), fundO_subst (x := 704) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (705 : Nat) ≠ 704 by omega, show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega,
    show (2 : Nat) ≠ 704 by omega, show (3 : Nat) ≠ 704 by omega, show (4 : Nat) ≠ 704 by omega] at h5
  have h6 := allE 705 (.var 6) _ (safe_of_boundIn_below
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _)))) (termBelow_var (by omega))) h5
  simp only [Form.subst, consO_subst, appendO_subst (x := 705) (Or.inl (by omega)), fundO_subst (x := 705) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega,
    show (3 : Nat) ≠ 705 by omega, show (4 : Nat) ≠ 705 by omega, show (5 : Nat) ≠ 705 by omega] at h6
  exact impE (impE (impE h6 (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead

theorem appendO_fundO {Γ : List Form} {a e r c x d out : Term}
    (ha : TermBelow 800 a) (he : TermBelow 800 e) (hr : TermBelow 800 r) (hc : TermBelow 800 c)
    (hx : TermBelow 800 x) (hd : TermBelow 800 d) (hout : TermBelow 800 out)
    (h1 : Prov Γ (AppendO a (consO e r) c)) (h2 : Prov Γ (FundO (consO e r) x d)) (h3 : Prov Γ (AppendO a d out)) :
    Prov Γ (FundO c x out) := by
  have hi := inst0123456 (Γ := Γ) appendO_fundO_closed
    (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (fundO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (fundO_boundIn _ _ _))))
    ha he hr hc hx hd hout
  simp only [Form.subst, consO_subst,
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)),
    appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 4) (Or.inl (by omega)), appendO_subst (x := 5) (Or.inl (by omega)), appendO_subst (x := 6) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)),
    appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    appendO_subst (x := 910) (Or.inr (by omega)), appendO_subst (x := 911) (Or.inr (by omega)), appendO_subst (x := 912) (Or.inr (by omega)),
    fundO_subst (x := 0) (Or.inl (by omega)), fundO_subst (x := 1) (Or.inl (by omega)),
    fundO_subst (x := 2) (Or.inl (by omega)), fundO_subst (x := 3) (Or.inl (by omega)),
    fundO_subst (x := 4) (Or.inl (by omega)), fundO_subst (x := 5) (Or.inl (by omega)), fundO_subst (x := 6) (Or.inl (by omega)),
    fundO_subst (x := 906) (Or.inr (by omega)), fundO_subst (x := 907) (Or.inr (by omega)),
    fundO_subst (x := 908) (Or.inr (by omega)), fundO_subst (x := 909) (Or.inr (by omega)),
    fundO_subst (x := 910) (Or.inr (by omega)), fundO_subst (x := 911) (Or.inr (by omega)), fundO_subst (x := 912) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 912 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 910 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 911 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 912 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 911 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 912 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free c 910 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free c 911 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free c 912 _ (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free x 911 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 912 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free d 912 _ (termBelow_not_mem hd (by omega))] at hi
  exact impE (impE (impE hi h1) h2) h3

/-! ## 2. The 3-Level `ω³`-Peeling Tower (`peel_omega3`) -/

private theorem not_mem_freeVars_ex_if {z x : Nat} {A : Form}
    (h : z ≠ x → z ∉ A.freeVars) : z ∉ (Form.ex x A).freeVars :=
  if hx : z = x then not_mem_freeVars_ex (Or.inl hx) else not_mem_freeVars_ex (Or.inr (h hx))

theorem haltsIn_step_elim_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (HaltsIn (.var 0) (.var 1) (.var 4))
      (.imp (.neg (.eq (.var 0) zeroO))
      (.imp (HardyStepO (.var 0) (.var 1) (.var 2) (.var 3))
        (.ex hv0 (.and (.lt (.var hv0) (.var 4)) (HaltsIn (.var 2) (.var 3) (.var hv0)))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI ?_)))))))
  have hCtx5 : ∀ f ∈ [HardyStepO (.var 0) (.var 1) (.var 2) (.var 3), Form.neg (.eq (.var 0) zeroO),
      HaltsIn (.var 0) (.var 1) (.var 4)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge =>
        hardyStepO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
          (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_neg (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_zeroO 5))
      · have he := List.mem_singleton.mp h2; subst he
        exact fun z hz => Nat.lt_of_not_ge fun hge =>
          haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz
  have hQ5 : AllFreeBelow 5 (.ex hv0 (.and (.lt (.var hv0) (.var 4)) (HaltsIn (.var 2) (.var 3) (.var hv0)))) := by
    intro z hz
    refine Nat.lt_of_not_ge fun hge =>
      not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) hz
  refine casesNat 10 (.var 4) (by simp [Term.vars]) (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) ?_ ?_
  · haveP hH0 := haltsIn_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega))
      (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_zero 800)
      (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))
    exact botE (negE (weakHead (weakHead assumeHead)) (haltsIn_zero_val (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) hH0))
  · haveP hHS := haltsIn_congr (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 4) (by omega))
      (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_succ (termBelow_var (x := 10) (by omega)))
      (eqRefl _) (eqRefl _) assumeHead (weakHead (weakHead (weakHead assumeHead)))
    haveP hUn := haltsIn_unstep (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 10) (by omega)) hHS
    have hCtx11 : ∀ f ∈ [Form.eq (.var 4) (.succ (.var 10)), HardyStepO (.var 0) (.var 1) (.var 2) (.var 3),
        Form.neg (.eq (.var 0) zeroO), HaltsIn (.var 0) (.var 1) (.var 4)], AllFreeBelow 11 f := by
      intro f hf; rcases List.mem_cons.mp hf with rfl | h1
      · exact allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))
      · exact allFreeBelow_mono (by omega) (hCtx5 f h1)
    refine exE2_as hv0 hv1 11 12 hUn ⟨by omega, by omega⟩ (by omega)
      (allBoundIn_and (hardyStepO_boundIn _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega) (by omega) (by omega)
      (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (freshInCtx_of_below (N := 11) hCtx11 (by omega))
      (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
      (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (freshInCtx_of_below (N := 11) hCtx11 (by omega))
      (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
      (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
      (not_mem_freeVars_and (hardyStepO_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
    simp only [form_subst_and, hardyStepO_subst (x := hv0) (Or.inl (by omega)), hardyStepO_subst (x := hv1) (Or.inl (by omega)),
      haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega,
      show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega,
      show (11 : Nat) ≠ hv1 by omega]
    haveP hEq := hardyStepO_unique (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))
      (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega))
      (andEL assumeHead) (weakHead (weakHead assumeHead))
    haveP hH10 := haltsIn_congr (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 10) (by omega))
      (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 10) (by omega))
      (andEL hEq) (andER hEq) (eqRefl _) (andER assumeHead)
    refine exI hv0 (.var 10) _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (termBelow_var (by omega))) ?_
    simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega]
    exact andI (ltRwR (.var 10) (eqSymm (weakHead assumeHead)) (ltSuccSelf (.var 10))) hH10

theorem haltsIn_step_elim {Γ : List Form} {a x a' x' T : Term}
    (ha : TermBelow 800 a) (hx : TermBelow 800 x) (ha' : TermBelow 800 a') (hx' : TermBelow 800 x') (hT : TermBelow 800 T)
    (hh : Prov Γ (HaltsIn a x T)) (hne : Prov Γ (.neg (.eq a zeroO))) (hs : Prov Γ (HardyStepO a x a' x')) :
    Prov Γ (.ex hv0 (.and (.lt (.var hv0) T) (HaltsIn a' x' (.var hv0)))) := by
  have hi := inst01234 (Γ := Γ) haltsIn_step_elim_closed
    (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (hardyStepO_boundIn _ _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))
    ha hx ha' hx' hT
  simp only [Form.subst, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)),
    haltsIn_subst (x := 2) (Or.inl (by omega)), haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)),
    haltsIn_subst (x := 908) (Or.inr (by omega)), haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)),
    hardyStepO_subst (x := 0) (Or.inl (by omega)), hardyStepO_subst (x := 1) (Or.inl (by omega)),
    hardyStepO_subst (x := 2) (Or.inl (by omega)), hardyStepO_subst (x := 3) (Or.inl (by omega)), hardyStepO_subst (x := 4) (Or.inl (by omega)),
    hardyStepO_subst (x := 906) (Or.inr (by omega)), hardyStepO_subst (x := 907) (Or.inr (by omega)),
    hardyStepO_subst (x := 908) (Or.inr (by omega)), hardyStepO_subst (x := 909) (Or.inr (by omega)), hardyStepO_subst (x := 910) (Or.inr (by omega)),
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
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega,
    term_subst_of_not_free a 907 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 908 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free a' 909 _ (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free a' 910 _ (termBelow_not_mem ha' (by omega)),
    term_subst_of_not_free x' 910 _ (termBelow_not_mem hx' (by omega))] at hi
  exact impE (impE (impE hi hh) hne) hs

theorem not_isSuccO_omegaPow_cons_closed :
    Derives (.all 0 (.all 1 (.neg (IsSuccO (omegaPowO (consO (.var 0) (.var 1))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (negI ?_))
  have hCtx : ∀ f ∈ [IsSuccO (omegaPowO (consO (.var 0) (.var 1)))], AllFreeBelow 2 f := by
    intro f hf; have he := List.mem_singleton.mp hf; subst he
    exact allFreeBelow_horn isSuccBody_valid (termBelow_omegaPowO (termBelow_consO (termBelow_var (by omega)) (termBelow_var (by omega))))
  refine isSuccO_cases 10 11 12 (termBelow_omegaPowO (termBelow_consO (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))
    ⟨by omega, by omega, by omega⟩ (fun y hy => freshInCtx_of_below (N := 2) hCtx (by omega)) (by simp [AllFreeBelow, Form.bot, Form.freeVars, Term.vars])
    ⟨freshInCtx_of_below (N := 2) hCtx (by omega), freshInCtx_of_below (N := 2) hCtx (by omega), freshInCtx_of_below (N := 2) hCtx (by omega)⟩
    ⟨by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars], by simp [Form.bot, Form.freeVars, Term.vars]⟩
    ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩ assumeHead
    (negE (consO_ne_zero (.var 0) (.var 1)) (andEL (consO_inj assumeHead)))
    (negE (consO_ne_zero (.var 11) (.var 12)) (eqSymm (andER (consO_inj (andEL assumeHead)))))

theorem not_isSuccO_omegaPow_cons {Γ : List Form} {e r : Term} (he : TermBelow 800 e) (hr : TermBelow 800 r) :
    Prov Γ (.neg (IsSuccO (omegaPowO (consO e r)))) := by
  have hi := inst01 (Γ := Γ) not_isSuccO_omegaPow_cons_closed (allBoundIn_neg (isSuccO_boundIn _)) he hr
  simp only [Form.subst, consO_subst,
    isSuccO_subst (x := 0) (Or.inl (by omega)), isSuccO_subst (x := 1) (Or.inl (by omega)),
    isSuccO_subst (x := 906) (Or.inr (by omega)), isSuccO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (906 : Nat) ≠ 1 by omega, show (907 : Nat) ≠ 906 by omega,
    term_subst_of_not_free e 907 _ (termBelow_not_mem he (by omega))] at hi
  exact hi

/-- Split helper for peeling `RepeatOmegaO e (S k) r` from the right inside `AppendO η r a`. -/
theorem appendO_repeatOmega_succ_split_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (IsCNF (.var 1))
      (.imp (RepeatOmegaO (.var 1) (.succ (.var 2)) (.var 3))
      (.imp (AppendO (.var 0) (.var 3) (.var 4))
        (.ex hv0 (.ex hv1 (.and (RepeatOmegaO (.var 1) (.var 2) (.var hv0))
          (.and (AppendO (.var 0) (.var hv0) (.var hv1))
          (.and (IsRawE0 (.var hv1)) (AppendO (.var hv1) (omegaPowO (.var 1)) (.var 4)))))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI (impI ?_))))))))
  have hCtx5 : ∀ f ∈ [AppendO (.var 0) (.var 3) (.var 4), RepeatOmegaO (.var 1) (.succ (.var 2)) (.var 3),
      IsCNF (.var 1), IsRawE0 (.var 0)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))
        · have he := List.mem_singleton.mp h3; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ5 : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.and (RepeatOmegaO (.var 1) (.var 2) (.var hv0))
      (.and (AppendO (.var 0) (.var hv0) (.var hv1)) (.and (IsRawE0 (.var hv1)) (AppendO (.var hv1) (omegaPowO (.var 1)) (.var 4))))))) := by
    intro z hz; refine Nat.lt_of_not_ge fun hge =>
      not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and
        (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
        (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
            (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)))))) hz
  refine exE_as hv0 10 (repeatOmegaO_total (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)))
    (repeatOmegaO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega]
  haveP hEqR := repeatOmegaO_unique (termBelow_var (x := 1) (by omega)) (termBelow_succ (termBelow_var (x := 2) (by omega)))
    (termBelow_consO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 10) (by omega))) (termBelow_var (x := 3) (by omega))
    (repeatOmegaO_succ (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega)) assumeHead)
    (weakHead (weakHead assumeHead))
  haveP hAppR := appendO_congr (termBelow_var (x := 10) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega)))
    (termBelow_consO (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 10) (by omega)))
    (termBelow_var (x := 10) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 3) (by omega))
    (eqRefl _) (eqRefl _) hEqR
    (repeatOmegaO_succ_right (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega)) assumeHead)
  haveP hRawR0 := isCNF_to_raw (termBelow_var (x := 10) (by omega))
    (repeatOmegaO_isCNF (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega))
      (weakHead (weakHead (weakHead assumeHead))) assumeHead)
  have hCtx11 : ∀ f ∈ [RepeatOmegaO (.var 1) (.var 2) (.var 10), AppendO (.var 0) (.var 3) (.var 4),
      RepeatOmegaO (.var 1) (.succ (.var 2)) (.var 3), IsCNF (.var 1), IsRawE0 (.var 0)], AllFreeBelow 11 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx5 f h1)
  refine exE_as hv0 11 (appendO_total (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    (appendO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega]
  haveP hRawA0 := appendO_isRawE0 (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead hRawR0) assumeHead
  have hCtx12 : ∀ f ∈ [AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO (.var 1) (.var 2) (.var 10),
      AppendO (.var 0) (.var 3) (.var 4), RepeatOmegaO (.var 1) (.succ (.var 2)) (.var 3), IsCNF (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx11 f h1)
  refine exE_as hv0 12 (appendO_total (termBelow_var (x := 11) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) hRawA0)
    (appendO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) ?_
  simp only [appendO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte,
    show (11 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega]
  haveP hApp12 := appendO_assoc (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 3) (by omega))
    (weakHead assumeHead) assumeHead (weakHead (weakHead hAppR))
  haveP hEqA := appendO_unique (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 3) (by omega))
    (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 4) (by omega))
    hApp12 (weakHead (weakHead (weakHead assumeHead)))
  haveP hAppA := appendO_congr (termBelow_var (x := 11) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 12) (by omega))
    (termBelow_var (x := 11) (by omega)) (termBelow_omegaPowO (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 4) (by omega))
    (eqRefl _) (eqRefl _) hEqA assumeHead
  refine exI hv0 (.var 10) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _)
      (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _))))) (termBelow_var (by omega))) ?_
  simp only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_and, consO_subst,
    repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), appendO_subst (x := hv0) (Or.inl (by omega)),
    isRawE0_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 11) _ (safe_of_boundIn_below
    (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _)
      (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
  simp only [form_subst_and, consO_subst, repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
    appendO_subst (x := hv1) (Or.inl (by omega)), isRawE0_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
  exact andI (weakHead (weakHead assumeHead)) (andI (weakHead assumeHead) (andI (weakHead hRawA0) hAppA))

theorem appendO_repeatOmega_succ_split {Γ : List Form} {η e k r a : Term}
    (hη : TermBelow 800 η) (he : TermBelow 800 e) (hk : TermBelow 800 k) (hr : TermBelow 800 r) (ha : TermBelow 800 a)
    (hraw : Prov Γ (IsRawE0 η)) (hcnf : Prov Γ (IsCNF e))
    (hrep : Prov Γ (RepeatOmegaO e (.succ k) r)) (happ : Prov Γ (AppendO η r a)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (RepeatOmegaO e k (.var hv0))
      (.and (AppendO η (.var hv0) (.var hv1)) (.and (IsRawE0 (.var hv1)) (AppendO (.var hv1) (omegaPowO e) a)))))) := by
  have hi := inst01234 (Γ := Γ) appendO_repeatOmega_succ_split_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _)
          (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _)))))))))) hη he hk hr ha
  simp only [Form.subst, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 4 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 909 by omega), form_subst_ex_ne (show hv1 ≠ 910 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    isCNF_subst (x := 0) (Or.inl (by omega)), isCNF_subst (x := 1) (Or.inl (by omega)), isCNF_subst (x := 2) (Or.inl (by omega)),
    isCNF_subst (x := 3) (Or.inl (by omega)), isCNF_subst (x := 4) (Or.inl (by omega)),
    isCNF_subst (x := 906) (Or.inr (by omega)), isCNF_subst (x := 907) (Or.inr (by omega)), isCNF_subst (x := 908) (Or.inr (by omega)),
    isCNF_subst (x := 909) (Or.inr (by omega)), isCNF_subst (x := 910) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 3) (Or.inl (by omega)), repeatOmegaO_subst (x := 4) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 909) (Or.inr (by omega)), repeatOmegaO_subst (x := 910) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)),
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
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega, show hv1 ≠ 4 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega, show hv1 ≠ 910 by omega,
    term_subst_of_not_free η 907 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free e 908 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 909 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free e 910 _ (termBelow_not_mem he (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free r 910 _ (termBelow_not_mem hr (by omega))] at hi
  exact impE (impE (impE (impE hi hraw) hcnf) hrep) happ

/-- Level 0: peeling `1` (`η + 1`: `x ↦ x + 1`, `T' < T`). -/
theorem peel_one {Γ : List Form} {η a x T : Term}
    (hη : TermBelow 800 η) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (happ : Prov Γ (AppendO η oneO a)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.and (.lt (.var hv0) T) (HaltsIn η (.succ x) (.var hv0)))) := by
  have hNe : Prov Γ (.neg (.eq a zeroO)) := appendO_ne_zero_cons hη (termBelow_zeroO 800) (termBelow_zeroO 800) ha happ
  have hSucc : Prov Γ (IsSuccO a) := iffER (appendO_isSuccO_iff hη (termBelow_zeroO 800) (termBelow_zeroO 800) ha happ) isSuccO_one
  have hFund : Prov Γ (FundO a x η) := appendO_fundO hη (termBelow_zeroO 800) (termBelow_zeroO 800) ha hx (termBelow_zeroO 800) hη
    happ (fundO_one hx) (appendO_zero_right hη hraw)
  exact haltsIn_step_elim ha hx hη (termBelow_succ hx) hT hh hNe (hardyStepO_succ hFund hSucc)

/-- Level 0 iterated: peeling `k` copies of `1` (`η + k`: `x ↦ x + k`, `T' ≤ T`). -/
theorem peel_nat_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (IsRawE0 (.var 1)) (.imp (RepeatOmegaO zeroO (.var 0) (.var 2))
      (.imp (AppendO (.var 1) (.var 2) (.var 3)) (.imp (HaltsIn (.var 3) (.var 4) (.var 5))
        (.ex hv0 (.and (.le (.var hv0) (.var 5)) (HaltsIn (.var 1) (.add (.var 4) (.var 0)) (.var hv0)))))))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704
    (.imp (IsRawE0 (.var 700)) (.imp (RepeatOmegaO zeroO (.var 0) (.var 701))
    (.imp (AppendO (.var 700) (.var 701) (.var 702)) (.imp (HaltsIn (.var 702) (.var 703) (.var 704))
      (.ex hv0 (.and (.le (.var hv0) (.var 704)) (HaltsIn (.var 700) (.add (.var 703) (.var 0)) (.var hv0))))))))))))
  have hP1 : AllFreeBelow 1 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨⟨⟨h1 | (h2 | (h3 | (h4 | h5))), hne4⟩, hne3⟩, hne2⟩, hne1⟩, hne0⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h2); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3); simp [Term.vars] at this; omega
    · exact Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h4
    · exact Nat.lt_of_not_ge fun hge =>
        not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) h5
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, Form.le, form_subst_and, form_subst_ex_ne (show hv0 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
        (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))))
      haveP hEqR := repeatOmegaO_unique (termBelow_zeroO 800) (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (termBelow_zeroO 800)
        (weakHead (weakHead assumeHead)) (repeatOmegaO_zero (termBelow_zeroO 800))
      haveP hEqA := appendO_unique (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800)
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 700) (by omega))
        (appendO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 702) (by omega))
          (eqRefl _) hEqR (eqRefl _) (weakHead assumeHead))
        (appendO_zero_right (termBelow_var (x := 700) (by omega)) (weakHead (weakHead (weakHead assumeHead))))
      haveP hH := haltsIn_congr (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 704) (by omega))
        (termBelow_var (x := 700) (by omega)) (termBelow_add (termBelow_var (x := 703) (by omega)) (termBelow_zero 800)) (termBelow_var (x := 704) (by omega))
        hEqA (eqSymm (addZero (.var 703))) (eqRefl _) assumeHead
      refine exI hv0 (.var 704) _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega]
      exact andI (leRefl (.var 704)) hH
    · simp only [P, Form.subst, Form.le, form_subst_and, form_subst_ex_ne (show hv0 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show hv0 ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 704 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
          (impI (impI (impI (impI ?_))))))))
      have hCtx : ∀ f ∈ [HaltsIn (.var 702) (.var 703) (.var 704), AppendO (.var 700) (.var 701) (.var 702),
          RepeatOmegaO zeroO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
              · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_not_mem (N := 1) hP1 (by omega)
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (.and (.lt (.var hv0) (.succ (.var 704)))
          (HaltsIn (.var 700) (.add (.var 703) (.succ (.var 0))) (.var hv0)))).freeVars := fun v hv =>
        not_mem_freeVars_ex_if fun hne0 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      haveP hSplit := appendO_repeatOmega_succ_split (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800)
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
        (weakHead (weakHead (weakHead assumeHead))) isCNF_zero (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      refine exE2_as hv0 hv1 10 11 hSplit ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _) (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _))))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])))))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))))) ?_
      simp only [form_subst_and, consO_subst,
        repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
        appendO_subst (x := hv0) (Or.inl (by omega)), appendO_subst (x := hv1) (Or.inl (by omega)),
        isRawE0_subst (x := hv0) (Or.inl (by omega)), isRawE0_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega,
        show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
      haveP hP1 := peel_one (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 702) (by omega))
        (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 704) (by omega))
        (andEL (andER (andER assumeHead))) (andER (andER (andER assumeHead))) (weakHead assumeHead)
      have hCtx12 : ∀ f ∈ [Form.and (RepeatOmegaO zeroO (.var 0) (.var 10))
            (.and (AppendO (.var 700) (.var 10) (.var 11)) (.and (IsRawE0 (.var 11)) (AppendO (.var 11) oneO (.var 702)))),
          HaltsIn (.var 702) (.var 703) (.var 704), AppendO (.var 700) (.var 701) (.var 702),
          RepeatOmegaO zeroO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars]; omega))
            (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      refine exE_as hv0 12 hP1 (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
        (fun f hf => hCtx12 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
        (fun f hf => hCtx12 f hf 12 (Or.inl (by omega))) (hQnf 12 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega]
      haveP hIH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hI1 := allE 701 (.var 10) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
            (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))))
        (termBelow_var (x := 10) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 701 by omega),
        isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)),
        appendO_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega,
        show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega] at hI1
      haveP hI2 := allE 702 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
          (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
            (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
        (termBelow_var (x := 11) (by omega))) hI1
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 702 by omega),
        isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)),
        appendO_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 702 by omega, show (10 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega,
        show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega] at hI2
      haveP hI3 := allE 703 (.succ (.var 703)) _ (safe_of_boundIn_below (lo := 704) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
          (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))
        (termBelow_succ (termBelow_var (x := 703) (by omega)))) hI2
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 703 by omega),
        isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)),
        appendO_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 703 by omega, show (10 : Nat) ≠ 703 by omega, show (11 : Nat) ≠ 703 by omega,
        show (700 : Nat) ≠ 703 by omega, show (704 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega] at hI3
      haveP hI4 := allE 704 (.var 12) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))
        (termBelow_var (x := 12) (by omega))) hI3
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 704 by omega),
        isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)),
        appendO_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 704 by omega, show (10 : Nat) ≠ 704 by omega, show (11 : Nat) ≠ 704 by omega,
        show (700 : Nat) ≠ 704 by omega, show (703 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega] at hI4
      haveP hRes := impE (impE (impE (impE hI4 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andEL (weakHead assumeHead))) (andEL (andER (weakHead assumeHead)))) (andER assumeHead)
      have hCtx13 : ∀ f ∈ [Form.and (.lt (.var 12) (.var 704)) (HaltsIn (.var 11) (.succ (.var 703)) (.var 12)),
          Form.and (RepeatOmegaO zeroO (.var 0) (.var 10))
            (.and (AppendO (.var 700) (.var 10) (.var 11)) (.and (IsRawE0 (.var 11)) (AppendO (.var 11) oneO (.var 702)))),
          HaltsIn (.var 702) (.var 703) (.var 704), AppendO (.var 700) (.var 701) (.var 702),
          RepeatOmegaO zeroO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        · exact hCtx12 f h1 v (by omega)
      refine exE_as hv0 13 hRes (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
        (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
        (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega]
      refine exI hv0 (.var 13) _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega]
      haveP hLe := leOfLt (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead)))
      haveP hEqX := eqTrans (succAdd (.var 703) (.var 0)) (eqSymm (addSucc (.var 703) (.var 0)))
      exact andI hLe (haltsIn_congr (termBelow_var (x := 700) (by omega))
        (termBelow_add (termBelow_succ (termBelow_var (x := 703) (by omega))) (termBelow_var (x := 0) (by omega))) (termBelow_var (x := 13) (by omega))
        (termBelow_var (x := 700) (by omega)) (termBelow_add (termBelow_var (x := 703) (by omega)) (termBelow_succ (termBelow_var (x := 0) (by omega)))) (termBelow_var (x := 13) (by omega))
        (eqRefl _) hEqX (eqRefl _) (andER assumeHead))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) ?_)))))
  haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives hMain))
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), repeatOmegaO_subst (x := 700) (Or.inl (by omega)),
    appendO_subst (x := 700) (Or.inl (by omega)), haltsIn_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega,
    show (703 : Nat) ≠ 700 by omega, show (704 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega] at h1
  haveP h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))))
    (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 701 by omega),
    isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)),
    appendO_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega,
    show (703 : Nat) ≠ 701 by omega, show (704 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega] at h2
  haveP h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 702 by omega),
    isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)),
    appendO_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega,
    show (703 : Nat) ≠ 702 by omega, show (704 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega] at h3
  haveP h4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))
    (termBelow_var (by omega))) h3
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 703 by omega),
    isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)),
    appendO_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega,
    show (3 : Nat) ≠ 703 by omega, show (704 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega] at h4
  haveP h5 := allE 704 (.var 5) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))
    (termBelow_var (by omega))) h4
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv0 ≠ 704 by omega),
    isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)),
    appendO_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega, show (2 : Nat) ≠ 704 by omega,
    show (3 : Nat) ≠ 704 by omega, show (4 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega] at h5
  exact h5

theorem peel_nat {Γ : List Form} {k η r a x T : Term}
    (hk : TermBelow 800 k) (hη : TermBelow 800 η) (hr : TermBelow 800 r) (ha : TermBelow 800 a)
    (hx : TermBelow 800 x) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (hrep : Prov Γ (RepeatOmegaO zeroO k r))
    (happ : Prov Γ (AppendO η r a)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.and (.le (.var hv0) T) (HaltsIn η (.add x k) (.var hv0)))) := by
  have hi := inst012345 (Γ := Γ) peel_nat_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))
    hk hη hr ha hx hT
  simp only [Form.subst, Form.le, form_subst_and,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega), form_subst_ex_ne (show hv0 ≠ 5 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega), form_subst_ex_ne (show hv0 ≠ 911 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)), isRawE0_subst (x := 5) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)), isRawE0_subst (x := 911) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 3) (Or.inl (by omega)), repeatOmegaO_subst (x := 4) (Or.inl (by omega)), repeatOmegaO_subst (x := 5) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 909) (Or.inr (by omega)), repeatOmegaO_subst (x := 910) (Or.inr (by omega)), repeatOmegaO_subst (x := 911) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)), appendO_subst (x := 5) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)), appendO_subst (x := 911) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)), haltsIn_subst (x := 5) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)), haltsIn_subst (x := 911) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 4 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 5 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 910 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega, show hv0 ≠ 5 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega, show hv0 ≠ 911 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 911 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 911 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 911 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 911 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE (impE (impE hi hraw) hrep) happ) hh

/-- Level 1: peeling `ω` (`η + ω`: `x ↦ 2x + 1`, `T' < T`). -/
theorem peel_omega_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (IsRawE0 (.var 0)) (.imp (AppendO (.var 0) omegaO (.var 1)) (.imp (HaltsIn (.var 1) (.var 2) (.var 3))
        (.ex hv0 (.and (.lt (.var hv0) (.var 3)) (HaltsIn (.var 0) (.succ (.add (.var 2) (.var 2))) (.var hv0))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI (impI ?_))))))
  have hCtx4 : ∀ f ∈ [HaltsIn (.var 1) (.var 2) (.var 3), AppendO (.var 0) omegaO (.var 1), IsRawE0 (.var 0)], AllFreeBelow 4 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omegaO 4) (termBelow_var (by omega)))
      · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ4 : AllFreeBelow 4 (.ex hv0 (.and (.lt (.var hv0) (.var 3)) (HaltsIn (.var 0) (.succ (.add (.var 2) (.var 2))) (.var hv0)))) := by
    intro z hz; exact Nat.lt_of_not_ge fun hge =>
      not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) hz
  refine exE_as hv0 10 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_succ (termBelow_var (x := 2) (by omega))))
    (repeatOmegaO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 4) hCtx4 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (freshInCtx_of_below (N := 4) hCtx4 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (2 : Nat) ≠ hv0 by omega]
  have hCtx11 : ∀ f ∈ [RepeatOmegaO zeroO (.succ (.var 2)) (.var 10), HaltsIn (.var 1) (.var 2) (.var 3),
      AppendO (.var 0) omegaO (.var 1), IsRawE0 (.var 0)], AllFreeBelow 11 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 11) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx4 f h1)
  refine exE_as hv0 11 (appendO_total (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega)) (weakHead (weakHead (weakHead assumeHead))))
    (appendO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega]
  haveP hFundOm := fundO_omegaPow_succ (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_var (x := 2) (by omega))
    (termBelow_zeroO 800) (termBelow_var (x := 10) (by omega)) predSuccO_one (weakHead assumeHead)
  haveP hFundA := appendO_fundO (termBelow_var (x := 0) (by omega)) (termBelow_oneO 800) (termBelow_zeroO 800)
    (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (weakHead (weakHead (weakHead assumeHead))) hFundOm assumeHead
  haveP hNotSuccA : .neg (IsSuccO (.var 1)) := negI (negE (not_isSuccO_omegaPow_cons (termBelow_zeroO 800) (termBelow_zeroO 800))
    (iffEL (appendO_isSuccO_iff (termBelow_var (x := 0) (by omega)) (termBelow_oneO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
      (weakHead (weakHead (weakHead (weakHead assumeHead))))) assumeHead))
  haveP hStep := hardyStepO_nonSucc hFundA hNotSuccA
  haveP hNeA := appendO_ne_zero_cons (termBelow_var (x := 0) (by omega)) (termBelow_oneO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
    (weakHead (weakHead (weakHead assumeHead)))
  haveP hUn := haltsIn_step_elim (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))
    (weakHead (weakHead assumeHead)) hNeA hStep
  have hCtx12 : ∀ f ∈ [AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO zeroO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 3), AppendO (.var 0) omegaO (.var 1), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx11 f h1)
  refine exE_as hv0 12 hUn (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (11 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega]
  haveP hPN := peel_nat (termBelow_succ (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 0) (by omega))
    (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 12) (by omega))
    (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andER assumeHead)
  have hCtx13 : ∀ f ∈ [Form.and (.lt (.var 12) (.var 3)) (HaltsIn (.var 11) (.var 2) (.var 12)),
      AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO zeroO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 3), AppendO (.var 0) omegaO (.var 1), IsRawE0 (.var 0)], AllFreeBelow 13 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) hz
    · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
  refine exE_as hv0 13 hPN (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (allFreeBelow_not_mem (N := 4) hQ4 (by omega))
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
  simp only [Form.subst, Form.le, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega]
  refine exI hv0 (.var 13) _ (safe_of_boundIn_below (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (termBelow_var (by omega))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega]
  exact andI (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead)))
    (haltsIn_congr (termBelow_var (x := 0) (by omega)) (termBelow_add (termBelow_var (x := 2) (by omega)) (termBelow_succ (termBelow_var (x := 2) (by omega)))) (termBelow_var (x := 13) (by omega))
      (termBelow_var (x := 0) (by omega)) (termBelow_succ (termBelow_add (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 2) (by omega)))) (termBelow_var (x := 13) (by omega))
      (eqRefl _) (addSucc (.var 2) (.var 2)) (eqRefl _) (andER assumeHead))

theorem peel_omega {Γ : List Form} {η a x T : Term}
    (hη : TermBelow 800 η) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (happ : Prov Γ (AppendO η omegaO a)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.and (.lt (.var hv0) T) (HaltsIn η (.succ (.add x x)) (.var hv0)))) := by
  have hi := inst0123 (Γ := Γ) peel_omega_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))) hη ha hx hT
  simp only [Form.subst, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega), form_subst_ex_ne (show hv0 ≠ 3 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega), form_subst_ex_ne (show hv0 ≠ 909 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)), isRawE0_subst (x := 3) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)), isRawE0_subst (x := 909) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)), appendO_subst (x := 3) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)), appendO_subst (x := 909) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)), haltsIn_subst (x := 3) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)), haltsIn_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 3 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 908 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega,
    term_subst_of_not_free η 907 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega))] at hi
  exact impE (impE (impE hi hraw) happ) hh

/-- Level 1 iterated: peeling `k` copies of `ω` (`η + ω·k`: `x ↦ ≥ 2^k · x`, `T' ≤ T`). -/
theorem peel_omega_rep_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (IsRawE0 (.var 1)) (.imp (RepeatOmegaO oneO (.var 0) (.var 2))
      (.imp (AppendO (.var 1) (.var 2) (.var 3)) (.imp (Pow2O (.var 0) (.var 5))
      (.imp (HaltsIn (.var 3) (.var 4) (.var 6))
        (.ex hv0 (.ex hv1 (.and (.le (.var hv0) (.var 6))
          (.and (.le (.mul (.var 5) (.var 4)) (.var hv1)) (HaltsIn (.var 1) (.var hv1) (.var hv0)))))))))))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
    (.imp (IsRawE0 (.var 700)) (.imp (RepeatOmegaO oneO (.var 0) (.var 701))
    (.imp (AppendO (.var 700) (.var 701) (.var 702)) (.imp (Pow2O (.var 0) (.var 704))
    (.imp (HaltsIn (.var 702) (.var 703) (.var 705))
      (.ex hv0 (.ex hv1 (.and (.le (.var hv0) (.var 705))
        (.and (.le (.mul (.var 704) (.var 703)) (.var hv1)) (HaltsIn (.var 700) (.var hv1) (.var hv0))))))))))))))))
  have hP1 : AllFreeBelow 1 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | h6)))), hne5⟩, hne4⟩, hne3⟩, hne2⟩, hne1⟩, hne0⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h2); simp [consO_vars, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h3); simp [Term.vars] at this; omega
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars pow2Body_valid _ z h4); simp [Term.vars] at this; omega
    · exact Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h5
    · exact Nat.lt_of_not_ge fun hge =>
        not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) h6
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, Form.le, form_subst_and, consO_subst,
        form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 0) (Or.inl (by omega)),
        haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega,
        show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
        (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_))))))))))
      haveP hEqR := repeatOmegaO_unique (termBelow_oneO 800) (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (termBelow_zeroO 800)
        (weakHead (weakHead (weakHead assumeHead))) (repeatOmegaO_zero (termBelow_oneO 800))
      haveP hEqA := appendO_unique (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800)
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 700) (by omega))
        (appendO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 702) (by omega))
          (eqRefl _) hEqR (eqRefl _) (weakHead (weakHead assumeHead)))
        (appendO_zero_right (termBelow_var (x := 700) (by omega)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      haveP hEqP := pow2O_unique (termBelow_zero 800) (termBelow_var (x := 704) (by omega)) (termBelow_succ (termBelow_zero 800))
        (weakHead assumeHead) pow2O_zero
      haveP hMul1 : .eq (.mul (.var 704) (.var 703)) (.var 703) :=
        eqTrans (congrMul hEqP (eqRefl _)) (eqTrans (succMul .zero (.var 703)) (eqTrans (congrAdd (zeroMul (.var 703)) (eqRefl _)) (zeroAdd (.var 703))))
      refine exI hv0 (.var 705) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega,
        show (705 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
      refine exI hv1 (.var 703) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv1 by omega, show (703 : Nat) ≠ hv1 by omega, show (704 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv1 by omega]
      exact andI (leRefl (.var 705)) (andI (leOfEq hMul1)
        (haltsIn_congr (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          hEqA (eqRefl _) (eqRefl _) assumeHead))
    · simp only [P, Form.subst, Form.le, form_subst_and, consO_subst,
        form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 0) (Or.inl (by omega)),
        haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega,
        show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 704 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 705 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
          (impI (impI (impI (impI (impI ?_))))))))))
      have hCtx : ∀ f ∈ [HaltsIn (.var 702) (.var 703) (.var 705), Pow2O (.succ (.var 0)) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
              · rcases List.mem_cons.mp h4 with rfl | h5
                · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
                · have he := List.mem_singleton.mp h5; subst he; exact allFreeBelow_not_mem (N := 1) hP1 (by omega)
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.succ (.var 705)))
          (.and (.lt (.mul (.var 704) (.var 703)) (.succ (.var hv1))) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))).freeVars := fun v hv =>
        not_mem_freeVars_ex_if fun hne0 => not_mem_freeVars_ex_if fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      haveP hSplit := appendO_repeatOmega_succ_split (termBelow_var (x := 700) (by omega)) (termBelow_oneO 800)
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) isCNF_one (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead))
      refine exE2_as hv0 hv1 10 11 hSplit ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _) (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _))))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])))))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))))) ?_
      simp only [form_subst_and, consO_subst,
        repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
        appendO_subst (x := hv0) (Or.inl (by omega)), appendO_subst (x := hv1) (Or.inl (by omega)),
        isRawE0_subst (x := hv0) (Or.inl (by omega)), isRawE0_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega,
        show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega, show (10 : Nat) ≠ hv1 by omega]
      have hCtx12 : ∀ f ∈ [Form.and (RepeatOmegaO oneO (.var 0) (.var 10))
            (.and (AppendO (.var 700) (.var 10) (.var 11)) (.and (IsRawE0 (.var 11)) (AppendO (.var 11) omegaO (.var 702)))),
          HaltsIn (.var 702) (.var 703) (.var 705), Pow2O (.succ (.var 0)) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
            (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
        · exact hCtx f h1 v (by omega)
      refine exE_as hv0 12 (pow2O_total (termBelow_var (x := 0) (by omega))) (pow2O_boundIn _ _) (by omega)
        (fun f hf => hCtx12 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
        (fun f hf => hCtx12 f hf 12 (Or.inl (by omega))) (hQnf 12 (Or.inl (by omega)))
        (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars])) ?_
      simp only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega]
      haveP hEqP := pow2O_unique (termBelow_succ (termBelow_var (x := 0) (by omega)))
        (termBelow_var (x := 704) (by omega)) (termBelow_add (termBelow_var (x := 12) (by omega)) (termBelow_var (x := 12) (by omega)))
        (weakHead (weakHead (weakHead assumeHead))) (pow2O_succ (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 12) (by omega)) assumeHead)
      haveP hPOm := peel_omega (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 702) (by omega))
        (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
        (andEL (andER (andER (weakHead assumeHead)))) (andER (andER (andER (weakHead assumeHead)))) (weakHead (weakHead assumeHead))
      have hCtx13 : ∀ f ∈ [Pow2O (.var 0) (.var 12),
          Form.and (RepeatOmegaO oneO (.var 0) (.var 10))
            (.and (AppendO (.var 700) (.var 10) (.var 11)) (.and (IsRawE0 (.var 11)) (AppendO (.var 11) omegaO (.var 702)))),
          HaltsIn (.var 702) (.var 703) (.var 705), Pow2O (.succ (.var 0)) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (13 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega)
        · exact hCtx12 f h1 v (by omega)
      refine exE_as hv0 13 hPOm (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
        (fun f hf => hCtx13 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
        (fun f hf => hCtx13 f hf 13 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (11 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv0 by omega]
      haveP hIH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hBinner : ∀ f1 f2 f3 f4 f5 f6, AllBoundIn 800 906
          (.imp (IsRawE0 f1) (.imp (RepeatOmegaO oneO (.var 0) f2) (.imp (AppendO f1 f2 f3) (.imp (Pow2O (.var 0) f5)
            (.imp (HaltsIn f3 f4 f6) (.ex hv0 (.ex hv1 (.and (.le (.var hv0) f6)
              (.and (.le (.mul f5 f4) (.var hv1)) (HaltsIn f1 (.var hv1) (.var hv0))))))))))) := fun _ _ _ _ _ _ =>
        allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
          (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))
      haveP hI1 := allE 701 (.var 10) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))))))
        (termBelow_var (x := 10) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 701 by omega), form_subst_ex_ne (show hv1 ≠ 701 by omega),
        isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
        pow2O_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
        show (704 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega, show hv1 ≠ 701 by omega] at hI1
      haveP hI2 := allE 702 (.var 11) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))
        (termBelow_var (x := 11) (by omega))) hI1
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
        isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
        pow2O_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 702 by omega, show (10 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (703 : Nat) ≠ 702 by omega,
        show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at hI2
      haveP hI3 := allE 703 (.succ (.add (.var 703) (.var 703))) _ (safe_of_boundIn_below (lo := 704) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))))
        (termBelow_succ (termBelow_add (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 703) (by omega))))) hI2
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 703 by omega), form_subst_ex_ne (show hv1 ≠ 703 by omega),
        isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
        pow2O_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 703 by omega, show (10 : Nat) ≠ 703 by omega, show (11 : Nat) ≠ 703 by omega, show (700 : Nat) ≠ 703 by omega,
        show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega, show hv1 ≠ 703 by omega] at hI3
      haveP hI4 := allE 704 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))) (termBelow_var (x := 12) (by omega))) hI3
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 704 by omega), form_subst_ex_ne (show hv1 ≠ 704 by omega),
        isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)), appendO_subst (x := 704) (Or.inl (by omega)),
        pow2O_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 704 by omega, show (10 : Nat) ≠ 704 by omega, show (11 : Nat) ≠ 704 by omega, show (700 : Nat) ≠ 704 by omega,
        show (703 : Nat) ≠ 704 by omega, show (705 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega, show hv1 ≠ 704 by omega] at hI4
      haveP hI5 := allE 705 (.var 13) _ (safe_of_boundIn_below (hBinner _ _ _ _ _ _) (termBelow_var (x := 13) (by omega))) hI4
      simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 705 by omega), form_subst_ex_ne (show hv1 ≠ 705 by omega),
        isRawE0_subst (x := 705) (Or.inl (by omega)), repeatOmegaO_subst (x := 705) (Or.inl (by omega)), appendO_subst (x := 705) (Or.inl (by omega)),
        pow2O_subst (x := 705) (Or.inl (by omega)), haltsIn_subst (x := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 705 by omega, show (10 : Nat) ≠ 705 by omega, show (11 : Nat) ≠ 705 by omega, show (12 : Nat) ≠ 705 by omega,
        show (700 : Nat) ≠ 705 by omega, show (703 : Nat) ≠ 705 by omega, show hv0 ≠ 705 by omega, show hv1 ≠ 705 by omega] at hI5
      haveP hRes := impE (impE (impE (impE (impE hI5 (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (andEL (weakHead (weakHead assumeHead)))) (andEL (andER (weakHead (weakHead assumeHead))))) (weakHead assumeHead)) (andER assumeHead)
      have hCtx14 : ∀ f ∈ [Form.and (.lt (.var 13) (.var 705)) (HaltsIn (.var 11) (.succ (.add (.var 703) (.var 703))) (.var 13)),
          Pow2O (.var 0) (.var 12),
          Form.and (RepeatOmegaO oneO (.var 0) (.var 10))
            (.and (AppendO (.var 700) (.var 10) (.var 11)) (.and (IsRawE0 (.var 11)) (AppendO (.var 11) omegaO (.var 702)))),
          HaltsIn (.var 702) (.var 703) (.var 705), Pow2O (.succ (.var 0)) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO oneO (.succ (.var 0)) (.var 701), IsRawE0 (.var 700), P],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        · exact hCtx13 f h1 v (by omega)
      refine exE2_as hv0 hv1 14 15 hRes ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx14 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx14 f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (12 : Nat) ≠ hv0 by omega, show (13 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega,
        show (703 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega, show (12 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega,
        show (14 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (703 : Nat) ≠ hv1 by omega]
      refine exI hv0 (.var 14) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega, show (703 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega,
        show (705 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
      refine exI hv1 (.var 15) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (14 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (703 : Nat) ≠ hv1 by omega,
        show (704 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv1 by omega]
      haveP hLeT := leOfLt (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead)))
      haveP hEqMul : .eq (.mul (.var 704) (.var 703)) (.mul (.var 12) (.add (.var 703) (.var 703))) :=
        eqTrans (congrMul (weakHead (weakHead hEqP)) (eqRefl _))
          (eqTrans (mulAddR (.var 12) (.var 12) (.var 703)) (eqSymm (mulAddL (.var 12) (.var 703) (.var 703))))
      haveP hLeX := leTransCtx (leRwL (.mul (.var 12) (.succ (.add (.var 703) (.var 703)))) (eqSymm hEqMul)
        (mulLeMulL (.var 12) (leOfLt (ltSuccSelf (.add (.var 703) (.var 703)))))) (andEL (andER assumeHead))
      exact andI hLeT (andI hLeX (andER (andER assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
    (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) ?_))))))
  have hBinner : ∀ f1 f2 f3 f4 f5 f6, AllBoundIn 800 906
      (.imp (IsRawE0 f1) (.imp (RepeatOmegaO oneO (.var 0) f2) (.imp (AppendO f1 f2 f3) (.imp (Pow2O (.var 0) f5)
        (.imp (HaltsIn f3 f4 f6) (.ex hv0 (.ex hv1 (.and (.le (.var hv0) f6)
          (.and (.le (.mul f5 f4) (.var hv1)) (HaltsIn f1 (.var hv1) (.var hv0))))))))))) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))
  haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives hMain))
  simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 700 by omega), form_subst_ex_ne (show hv1 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), repeatOmegaO_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)),
    pow2O_subst (x := 700) (Or.inl (by omega)), haltsIn_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    show (704 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega, show hv1 ≠ 700 by omega] at h1
  haveP h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 701 by omega), form_subst_ex_ne (show hv1 ≠ 701 by omega),
    isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
    pow2O_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
    show (704 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega, show hv1 ≠ 701 by omega] at h2
  haveP h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
    isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
    pow2O_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega, show (703 : Nat) ≠ 702 by omega,
    show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at h3
  haveP h4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))) (termBelow_var (by omega))) h3
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 703 by omega), form_subst_ex_ne (show hv1 ≠ 703 by omega),
    isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
    pow2O_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega,
    show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega, show hv1 ≠ 703 by omega] at h4
  haveP h5 := allE 704 (.var 5) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))) (termBelow_var (by omega))) h4
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 704 by omega), form_subst_ex_ne (show hv1 ≠ 704 by omega),
    isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)), appendO_subst (x := 704) (Or.inl (by omega)),
    pow2O_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega, show (2 : Nat) ≠ 704 by omega, show (3 : Nat) ≠ 704 by omega,
    show (4 : Nat) ≠ 704 by omega, show (705 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega, show hv1 ≠ 704 by omega] at h5
  haveP h6 := allE 705 (.var 6) _ (safe_of_boundIn_below (hBinner _ _ _ _ _ _) (termBelow_var (by omega))) h5
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 705 by omega), form_subst_ex_ne (show hv1 ≠ 705 by omega),
    isRawE0_subst (x := 705) (Or.inl (by omega)), repeatOmegaO_subst (x := 705) (Or.inl (by omega)), appendO_subst (x := 705) (Or.inl (by omega)),
    pow2O_subst (x := 705) (Or.inl (by omega)), haltsIn_subst (x := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega, show (3 : Nat) ≠ 705 by omega,
    show (4 : Nat) ≠ 705 by omega, show (5 : Nat) ≠ 705 by omega, show hv0 ≠ 705 by omega, show hv1 ≠ 705 by omega] at h6
  exact h6

theorem peel_omega_rep {Γ : List Form} {k η r a x p T : Term}
    (hk : TermBelow 800 k) (hη : TermBelow 800 η) (hr : TermBelow 800 r) (ha : TermBelow 800 a)
    (hx : TermBelow 800 x) (hp : TermBelow 800 p) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (hrep : Prov Γ (RepeatOmegaO oneO k r))
    (happ : Prov Γ (AppendO η r a)) (hpow : Prov Γ (Pow2O k p)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.le (.var hv0) T) (.and (.le (.mul p x) (.var hv1)) (HaltsIn η (.var hv1) (.var hv0)))))) := by
  have hi := inst0123456 (Γ := Γ) peel_omega_rep_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
    hk hη hr ha hx hp hT
  simp only [Form.subst, Form.le, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega), form_subst_ex_ne (show hv0 ≠ 5 by omega), form_subst_ex_ne (show hv0 ≠ 6 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega), form_subst_ex_ne (show hv0 ≠ 911 by omega), form_subst_ex_ne (show hv0 ≠ 912 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 4 by omega), form_subst_ex_ne (show hv1 ≠ 5 by omega), form_subst_ex_ne (show hv1 ≠ 6 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 909 by omega), form_subst_ex_ne (show hv1 ≠ 910 by omega), form_subst_ex_ne (show hv1 ≠ 911 by omega), form_subst_ex_ne (show hv1 ≠ 912 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)), isRawE0_subst (x := 5) (Or.inl (by omega)), isRawE0_subst (x := 6) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)), isRawE0_subst (x := 911) (Or.inr (by omega)), isRawE0_subst (x := 912) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 3) (Or.inl (by omega)), repeatOmegaO_subst (x := 4) (Or.inl (by omega)), repeatOmegaO_subst (x := 5) (Or.inl (by omega)), repeatOmegaO_subst (x := 6) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 909) (Or.inr (by omega)), repeatOmegaO_subst (x := 910) (Or.inr (by omega)), repeatOmegaO_subst (x := 911) (Or.inr (by omega)), repeatOmegaO_subst (x := 912) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)), appendO_subst (x := 5) (Or.inl (by omega)), appendO_subst (x := 6) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)), appendO_subst (x := 911) (Or.inr (by omega)), appendO_subst (x := 912) (Or.inr (by omega)),
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)), pow2O_subst (x := 2) (Or.inl (by omega)),
    pow2O_subst (x := 3) (Or.inl (by omega)), pow2O_subst (x := 4) (Or.inl (by omega)), pow2O_subst (x := 5) (Or.inl (by omega)), pow2O_subst (x := 6) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)), pow2O_subst (x := 908) (Or.inr (by omega)),
    pow2O_subst (x := 909) (Or.inr (by omega)), pow2O_subst (x := 910) (Or.inr (by omega)), pow2O_subst (x := 911) (Or.inr (by omega)), pow2O_subst (x := 912) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)), haltsIn_subst (x := 5) (Or.inl (by omega)), haltsIn_subst (x := 6) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)), haltsIn_subst (x := 911) (Or.inr (by omega)), haltsIn_subst (x := 912) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega, show hv0 ≠ 5 by omega, show hv0 ≠ 6 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega, show hv0 ≠ 911 by omega, show hv0 ≠ 912 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega, show hv1 ≠ 4 by omega, show hv1 ≠ 5 by omega, show hv1 ≠ 6 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega, show hv1 ≠ 910 by omega, show hv1 ≠ 911 by omega, show hv1 ≠ 912 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 911 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 912 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 911 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 912 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 911 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 912 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 912 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 911 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 912 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free p 912 _ (termBelow_not_mem hp (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hraw) hrep) happ) hpow) hh

/-- Level 2: peeling `ω²` (`η + ω²`, `1 ≤ x`: `x ↦ ≥ 2^(x+1)`, `T' < T`). -/
theorem peel_omega2_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (.le (.succ .zero) (.var 2))
      (.imp (AppendO (.var 0) omega2O (.var 1)) (.imp (Pow2O (.succ (.var 2)) (.var 3))
      (.imp (HaltsIn (.var 1) (.var 2) (.var 4))
        (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.var 4)) (.and (.le (.var 3) (.var hv1)) (HaltsIn (.var 0) (.var hv1) (.var hv0)))))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI (impI (impI ?_)))))))))
  have hCtx5 : ∀ f ∈ [HaltsIn (.var 1) (.var 2) (.var 4), Pow2O (.succ (.var 2)) (.var 3),
      AppendO (.var 0) omega2O (.var 1), Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omega2O 5) (termBelow_var (by omega)))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_lt (termBelow_succ (termBelow_zero 5)) (termBelow_succ (termBelow_var (by omega)))
          · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ5 : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.var 4)) (.and (.le (.var 3) (.var hv1)) (HaltsIn (.var 0) (.var hv1) (.var hv0)))))) := by
    intro z hz; exact Nat.lt_of_not_ge fun hge =>
      not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) hz
  refine exE_as hv0 10 (repeatOmegaO_total (termBelow_oneO 800) (termBelow_succ (termBelow_var (x := 2) (by omega))))
    (repeatOmegaO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) ?_
  simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (2 : Nat) ≠ hv0 by omega]
  have hCtx11 : ∀ f ∈ [RepeatOmegaO oneO (.succ (.var 2)) (.var 10), HaltsIn (.var 1) (.var 2) (.var 4),
      Pow2O (.succ (.var 2)) (.var 3), AppendO (.var 0) omega2O (.var 1), Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 11 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_oneO 11) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx5 f h1)
  refine exE_as hv0 11 (appendO_total (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    (appendO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega]
  haveP hPredTwo := predSuccO_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) predSuccO_one
  haveP hFundOm2 := fundO_omegaPow_succ (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_var (x := 2) (by omega))
    (termBelow_oneO 800) (termBelow_var (x := 10) (by omega)) hPredTwo (weakHead assumeHead)
  haveP hFundA := appendO_fundO (termBelow_var (x := 0) (by omega)) (termBelow_twoO 800) (termBelow_zeroO 800)
    (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (weakHead (weakHead (weakHead (weakHead assumeHead)))) hFundOm2 assumeHead
  haveP hNotSuccA : .neg (IsSuccO (.var 1)) := negI (negE (not_isSuccO_omegaPow_cons (termBelow_zeroO 800) (termBelow_oneO 800))
    (iffEL (appendO_isSuccO_iff (termBelow_var (x := 0) (by omega)) (termBelow_twoO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead))
  haveP hStep := hardyStepO_nonSucc hFundA hNotSuccA
  haveP hNeA := appendO_ne_zero_cons (termBelow_var (x := 0) (by omega)) (termBelow_twoO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
    (weakHead (weakHead (weakHead (weakHead assumeHead))))
  haveP hUn := haltsIn_step_elim (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 4) (by omega))
    (weakHead (weakHead assumeHead)) hNeA hStep
  have hCtx12 : ∀ f ∈ [AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO oneO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 4), Pow2O (.succ (.var 2)) (.var 3), AppendO (.var 0) omega2O (.var 1),
      Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx11 f h1)
  refine exE_as hv0 12 hUn (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (11 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega]
  haveP hRep := peel_omega_rep (termBelow_succ (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 0) (by omega))
    (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 12) (by omega))
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    (weakHead (weakHead assumeHead)) (weakHead assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)
  have hCtx13 : ∀ f ∈ [Form.and (.lt (.var 12) (.var 4)) (HaltsIn (.var 11) (.var 2) (.var 12)),
      AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO oneO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 4), Pow2O (.succ (.var 2)) (.var 3), AppendO (.var 0) omega2O (.var 1),
      Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 13 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) hz
    · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
  refine exE2_as hv0 hv1 13 14 hRep ⟨by omega, by omega⟩ (by omega)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
    (by omega) (by omega) (by omega)
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (freshInCtx_of_below (N := 13) hCtx13 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (freshInCtx_of_below (N := 13) hCtx13 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
      (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
      (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
  simp only [Form.subst, Form.le, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega,
    show (12 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega,
    show (3 : Nat) ≠ hv1 by omega, show (12 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
  refine exI hv0 (.var 13) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 14) _ (safe_of_boundIn_below
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
  haveP hMul1 : .eq (.mul (.var 3) (.succ .zero)) (.var 3) :=
    eqTrans (mulSucc (.var 3) .zero) (eqTrans (congrAdd (mulZero (.var 3)) (eqRefl _)) (zeroAdd (.var 3)))
  haveP hLeP := leTransCtx (leRwL (.mul (.var 3) (.var 2)) hMul1
    (mulLeMulL (.var 3) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) (andEL (andER assumeHead))
  exact andI (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead))) (andI hLeP (andER (andER assumeHead)))

theorem peel_omega2 {Γ : List Form} {η a x p T : Term}
    (hη : TermBelow 800 η) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hp : TermBelow 800 p) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (h1x : Prov Γ (.le (.succ .zero) x))
    (happ : Prov Γ (AppendO η omega2O a)) (hpow : Prov Γ (Pow2O (.succ x) p)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) T) (.and (.le p (.var hv1)) (HaltsIn η (.var hv1) (.var hv0)))))) := by
  have hi := inst01234 (Γ := Γ) peel_omega2_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
    hη ha hx hp hT
  simp only [Form.subst, Form.le, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 4 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 909 by omega), form_subst_ex_ne (show hv1 ≠ 910 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)),
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)), pow2O_subst (x := 2) (Or.inl (by omega)),
    pow2O_subst (x := 3) (Or.inl (by omega)), pow2O_subst (x := 4) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)), pow2O_subst (x := 908) (Or.inr (by omega)),
    pow2O_subst (x := 909) (Or.inr (by omega)), pow2O_subst (x := 910) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)),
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
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega, show hv1 ≠ 4 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega, show hv1 ≠ 910 by omega,
    term_subst_of_not_free η 907 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free p 910 _ (termBelow_not_mem hp (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hraw) h1x) happ) hpow) hh

/-- Level 2 iterated: peeling `k` copies of `ω²` (`η + ω²·k`, `1 ≤ x`: `x ↦ ≥ IterPow2O k x`, `T' ≤ T`). -/
theorem peel_omega2_rep_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (IsRawE0 (.var 1)) (.imp (.le (.succ .zero) (.var 4))
      (.imp (RepeatOmegaO twoO (.var 0) (.var 2)) (.imp (AppendO (.var 1) (.var 2) (.var 3))
      (.imp (IterPow2O (.var 0) (.var 4) (.var 5)) (.imp (HaltsIn (.var 3) (.var 4) (.var 6))
        (.ex hv0 (.ex hv1 (.and (.le (.var hv0) (.var 6)) (.and (.le (.var 5) (.var hv1)) (HaltsIn (.var 1) (.var hv1) (.var hv0))))))))))))))))))) := by
  let P := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
    (.imp (IsRawE0 (.var 700)) (.imp (.le (.succ .zero) (.var 703))
    (.imp (RepeatOmegaO twoO (.var 0) (.var 701)) (.imp (AppendO (.var 700) (.var 701) (.var 702))
    (.imp (IterPow2O (.var 0) (.var 703) (.var 704)) (.imp (HaltsIn (.var 702) (.var 703) (.var 705))
      (.ex hv0 (.ex hv1 (.and (.le (.var hv0) (.var 705)) (.and (.le (.var 704) (.var hv1)) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))))))))))))))
  have hP1 : AllFreeBelow 1 P := by
    intro z hz
    simp only [P, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨h1 | (h2 | (h3 | (h4 | (h5 | (h6 | h7))))), hne5⟩, hne4⟩, hne3⟩, hne2⟩, hne1⟩, hne0⟩
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; omega
    · simp [Form.le, Form.freeVars, Term.vars] at h2; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h3); simp [consO_vars, Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars appendBody_valid _ z h4); simp [Term.vars] at this; omega
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars iterPow2Body_valid _ z h5); simp [Term.vars] at this; omega
    · exact Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h6
    · exact Nat.lt_of_not_ge fun hge =>
        not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) h7
  have hBinner : ∀ f1 f2 f3 f4 f5 f6, AllBoundIn 800 906
      (.imp (IsRawE0 f1) (.imp (.le (.succ .zero) f4) (.imp (RepeatOmegaO twoO (.var 0) f2)
      (.imp (AppendO f1 f2 f3) (.imp (IterPow2O (.var 0) f4 f5) (.imp (HaltsIn f3 f4 f6)
        (.ex hv0 (.ex hv1 (.and (.le (.var hv0) f6) (.and (.le f5 (.var hv1)) (HaltsIn f1 (.var hv1) (.var hv0)))))))))))) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp only [P, Form.subst, Form.le, form_subst_and, consO_subst,
        form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 0) (Or.inl (by omega)),
        haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega,
        show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
        (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _) (impI (impI (impI (impI (impI (impI ?_)))))))))))
      haveP hEqR := repeatOmegaO_unique (termBelow_twoO 800) (termBelow_zero 800) (termBelow_var (x := 701) (by omega)) (termBelow_zeroO 800)
        (weakHead (weakHead (weakHead assumeHead))) (repeatOmegaO_zero (termBelow_twoO 800))
      haveP hEqA := appendO_unique (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800)
        (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 700) (by omega))
        (appendO_congr (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_zeroO 800) (termBelow_var (x := 702) (by omega))
          (eqRefl _) hEqR (eqRefl _) (weakHead (weakHead assumeHead)))
        (appendO_zero_right (termBelow_var (x := 700) (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hCtxB : ∀ f ∈ [HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O .zero (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO .zero (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700)],
          ∀ v, v < 700 ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
              · rcases List.mem_cons.mp h4 with rfl | h5
                · simp [Form.freeVars, Term.vars]; omega
                · have he := List.mem_singleton.mp h5; subst he; exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
      have hQlowB : AllFreeBelow 800 (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.succ (.var 705)))
          (.and (.lt (.var 704) (.succ (.var hv1))) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))) := by
        intro z hz; exact Nat.lt_of_not_ge fun hge =>
          not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
              (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) hz
      have hQnfB : ∀ v, v < 700 → v ∉ (Form.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.succ (.var 705)))
          (.and (.lt (.var 704) (.succ (.var hv1))) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))).freeVars := fun v hv =>
        not_mem_freeVars_ex_if fun hne0 => not_mem_freeVars_ex_if fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      refine iterPow2O_cases 10 11 (termBelow_zero 800) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 704) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtxB f hf y (Or.inr hy)) hQlowB
        (fun f hf => hCtxB f hf 10 (Or.inl (by omega))) (fun f hf => hCtxB f hf 11 (Or.inl (by omega)))
        (hQnfB 10 (by omega)) (hQnfB 11 (by omega))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) ?_ (botE (negE (succNeZero (.var 10)) (eqSymm (andEL assumeHead))))
      refine exI hv0 (.var 705) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
      refine exI hv1 (.var 703) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv1 by omega, show (704 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv1 by omega]
      exact andI (leRefl (.var 705)) (andI (leOfEq (andER assumeHead))
        (haltsIn_congr (termBelow_var (x := 702) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          (termBelow_var (x := 700) (by omega)) (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 705) (by omega))
          (weakHead hEqA) (eqRefl _) (eqRefl _) (weakHead assumeHead)))
    · simp only [P, Form.subst, Form.le, form_subst_and, consO_subst,
        form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega),
        isRawE0_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 0) (Or.inl (by omega)),
        appendO_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 0) (Or.inl (by omega)),
        haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ 0 by omega, show (701 : Nat) ≠ 0 by omega, show (702 : Nat) ≠ 0 by omega,
        show (703 : Nat) ≠ 0 by omega, show (704 : Nat) ≠ 0 by omega, show (705 : Nat) ≠ 0 by omega,
        show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega]
      refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 703 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 704 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
        (allI 705 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hP1 (by omega)) (freshInCtx_nil _))
          (impI (impI (impI (impI (impI (impI ?_)))))))))))
      have hCtx : ∀ f ∈ [HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O (.succ (.var 0)) (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO (.succ (.var 0)) (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega)
            · rcases List.mem_cons.mp h3 with rfl | h4
              · exact hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega)
              · rcases List.mem_cons.mp h4 with rfl | h5
                · simp [Form.freeVars, Term.vars]; omega
                · rcases List.mem_cons.mp h5 with rfl | h6
                  · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
                  · have he := List.mem_singleton.mp h6; subst he; exact allFreeBelow_not_mem (N := 1) hP1 (by omega)
      have hQlow : AllFreeBelow 800 (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.succ (.var 705)))
          (.and (.lt (.var 704) (.succ (.var hv1))) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))) := by
        intro z hz; exact Nat.lt_of_not_ge fun hge =>
          not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
              (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) hz
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.succ (.var 705)))
          (.and (.lt (.var 704) (.succ (.var hv1))) (HaltsIn (.var 700) (.var hv1) (.var hv0)))))).freeVars := fun v hv =>
        not_mem_freeVars_ex_if fun hne0 => not_mem_freeVars_ex_if fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
          (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
      refine iterPow2O_cases 10 11 (termBelow_succ (termBelow_var (x := 0) (by omega)))
        (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 704) (by omega))
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead) (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      haveP hItK := iterPow2O_congr (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 704) (by omega))
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 704) (by omega))
        (succInj (eqSymm (andEL assumeHead))) (eqRefl _) (eqRefl _) (andER (andER assumeHead))
      haveP hSplit := appendO_repeatOmega_succ_split (termBelow_var (x := 700) (by omega)) (termBelow_twoO 800)
        (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 701) (by omega)) (termBelow_var (x := 702) (by omega))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) isCNF_two
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
      have hCtx12 : ∀ f ∈ [Form.and (.eq (.succ (.var 0)) (.succ (.var 10)))
            (.and (Pow2O (.succ (.var 703)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 704))),
          HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O (.succ (.var 0)) (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO (.succ (.var 0)) (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700), P],
          ∀ v, (12 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (hornDerivable_not_free pow2Body_valid (by simp [pairT_vars, Term.vars]; omega))
              (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)))
        · exact hCtx f h1 v (by omega)
      refine exE2_as hv0 hv1 12 13 hSplit ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (allBoundIn_and (appendO_boundIn _ _ _) (allBoundIn_and (isRawE0_boundIn _) (appendO_boundIn _ _ _))))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx12 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx12 f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx12 f hf 12 (Or.inl (by omega))) (fun f hf => hCtx12 f hf 13 (Or.inl (by omega)))
        (hQnf 12 (Or.inl (by omega))) (hQnf 13 (Or.inl (by omega)))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])))))
        (not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
          (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]))
            (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]))
              (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))))) ?_
      simp only [form_subst_and, consO_subst,
        repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), repeatOmegaO_subst (x := hv1) (Or.inl (by omega)),
        appendO_subst (x := hv0) (Or.inl (by omega)), appendO_subst (x := hv1) (Or.inl (by omega)),
        isRawE0_subst (x := hv0) (Or.inl (by omega)), isRawE0_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega, show (702 : Nat) ≠ hv0 by omega,
        show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (702 : Nat) ≠ hv1 by omega, show (12 : Nat) ≠ hv1 by omega]
      haveP hPOm2 := peel_omega2 (termBelow_var (x := 13) (by omega)) (termBelow_var (x := 702) (by omega))
        (termBelow_var (x := 703) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 705) (by omega))
        (andEL (andER (andER assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (andER (andER (andER assumeHead))) (andEL (andER (weakHead assumeHead))) (weakHead (weakHead assumeHead))
      have hCtx14 : ∀ f ∈ [Form.and (RepeatOmegaO twoO (.var 0) (.var 12))
            (.and (AppendO (.var 700) (.var 12) (.var 13)) (.and (IsRawE0 (.var 13)) (AppendO (.var 13) omega2O (.var 702)))),
          Form.and (.eq (.succ (.var 0)) (.succ (.var 10)))
            (.and (Pow2O (.succ (.var 703)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 704))),
          HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O (.succ (.var 0)) (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO (.succ (.var 0)) (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700), P],
          ∀ v, (14 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
            (not_mem_freeVars_and (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars]; omega))
              (not_mem_freeVars_and (hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega))
                (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))))
        · exact hCtx12 f h1 v (by omega)
      refine exE2_as hv0 hv1 14 15 hPOm2 ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx14 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx14 f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx14 f hf 14 (Or.inl (by omega))) (fun f hf => hCtx14 f hf 15 (Or.inl (by omega)))
        (hQnf 14 (Or.inl (by omega))) (hQnf 15 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      simp only [Form.subst, Form.le, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (11 : Nat) ≠ hv0 by omega, show (13 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv0 by omega,
        show hv1 ≠ hv0 by omega, show (11 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega, show (14 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv1 by omega]
      haveP h1LeX1 := leTransCtx (pow2O_pos (termBelow_succ (termBelow_var (x := 703) (by omega)))
        (termBelow_var (x := 11) (by omega)) (andEL (andER (weakHead (weakHead assumeHead))))) (andEL (andER assumeHead))
      have hCtx16 : ∀ f ∈ [Form.and (.lt (.var 14) (.var 705)) (.and (.lt (.var 11) (.succ (.var 15))) (HaltsIn (.var 13) (.var 15) (.var 14))),
          Form.and (RepeatOmegaO twoO (.var 0) (.var 12))
            (.and (AppendO (.var 700) (.var 12) (.var 13)) (.and (IsRawE0 (.var 13)) (AppendO (.var 13) omega2O (.var 702)))),
          Form.and (.eq (.succ (.var 0)) (.succ (.var 10)))
            (.and (Pow2O (.succ (.var 703)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 704))),
          HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O (.succ (.var 0)) (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO (.succ (.var 0)) (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700), P],
          ∀ v, (16 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
            (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
              (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        · exact hCtx14 f h1 v (by omega)
      refine exE_as hv0 16 (iterPow2O_total (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 15) (by omega)))
        (iterPow2O_boundIn _ _ _) (by omega)
        (fun f hf => hCtx16 f hf hv0 (Or.inr (by omega))) (hQnf hv0 (Or.inr (by omega)))
        (fun f hf => hCtx16 f hf 16 (Or.inl (by omega))) (hQnf 16 (Or.inl (by omega)))
        (hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars])) ?_
      simp only [iterPow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (15 : Nat) ≠ hv0 by omega]
      haveP hLeB := iterPow2O_mono_x (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 11) (by omega))
        (termBelow_var (x := 15) (by omega)) (termBelow_var (x := 704) (by omega)) (termBelow_var (x := 16) (by omega))
        (andEL (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead hItK))) assumeHead
      haveP hIH := weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      haveP hI1 := allE 701 (.var 12) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))) (termBelow_var (x := 12) (by omega))) (allE_self 700 _ hIH)
      simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 701 by omega), form_subst_ex_ne (show hv1 ≠ 701 by omega),
        isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
        iterPow2O_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 701 by omega, show (700 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
        show (704 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega, show hv1 ≠ 701 by omega] at hI1
      haveP hI2 := allE 702 (.var 13) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))
        (termBelow_var (x := 13) (by omega))) hI1
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
        isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
        iterPow2O_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 702 by omega, show (12 : Nat) ≠ 702 by omega, show (700 : Nat) ≠ 702 by omega, show (703 : Nat) ≠ 702 by omega,
        show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at hI2
      haveP hI3 := allE 703 (.var 15) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))) (termBelow_var (x := 15) (by omega))) hI2
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 703 by omega), form_subst_ex_ne (show hv1 ≠ 703 by omega),
        isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
        iterPow2O_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 703 by omega, show (12 : Nat) ≠ 703 by omega, show (13 : Nat) ≠ 703 by omega, show (700 : Nat) ≠ 703 by omega,
        show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega, show hv1 ≠ 703 by omega] at hI3
      haveP hI4 := allE 704 (.var 16) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))) (termBelow_var (x := 16) (by omega))) hI3
      simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 704 by omega), form_subst_ex_ne (show hv1 ≠ 704 by omega),
        isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)), appendO_subst (x := 704) (Or.inl (by omega)),
        iterPow2O_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 704 by omega, show (12 : Nat) ≠ 704 by omega, show (13 : Nat) ≠ 704 by omega,
        show (700 : Nat) ≠ 704 by omega, show (705 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega, show hv1 ≠ 704 by omega] at hI4
      haveP hI5 := allE 705 (.var 14) _ (safe_of_boundIn_below (hBinner _ _ _ _ _ _) (termBelow_var (x := 14) (by omega))) hI4
      simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 705 by omega), form_subst_ex_ne (show hv1 ≠ 705 by omega),
        isRawE0_subst (x := 705) (Or.inl (by omega)), repeatOmegaO_subst (x := 705) (Or.inl (by omega)), appendO_subst (x := 705) (Or.inl (by omega)),
        iterPow2O_subst (x := 705) (Or.inl (by omega)), haltsIn_subst (x := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 705 by omega, show (12 : Nat) ≠ 705 by omega, show (13 : Nat) ≠ 705 by omega,
        show (16 : Nat) ≠ 705 by omega, show (700 : Nat) ≠ 705 by omega, show hv0 ≠ 705 by omega, show hv1 ≠ 705 by omega] at hI5
      haveP hRes := impE (impE (impE (impE (impE (impE hI5
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
        (weakHead h1LeX1)) (andEL (weakHead (weakHead assumeHead)))) (andEL (andER (weakHead (weakHead assumeHead)))))
        assumeHead) (andER (andER (weakHead assumeHead)))
      have hCtx17 : ∀ f ∈ [IterPow2O (.var 0) (.var 15) (.var 16),
          Form.and (.lt (.var 14) (.var 705)) (.and (.lt (.var 11) (.succ (.var 15))) (HaltsIn (.var 13) (.var 15) (.var 14))),
          Form.and (RepeatOmegaO twoO (.var 0) (.var 12))
            (.and (AppendO (.var 700) (.var 12) (.var 13)) (.and (IsRawE0 (.var 13)) (AppendO (.var 13) omega2O (.var 702)))),
          Form.and (.eq (.succ (.var 0)) (.succ (.var 10)))
            (.and (Pow2O (.succ (.var 703)) (.var 11)) (IterPow2O (.var 10) (.var 11) (.var 704))),
          HaltsIn (.var 702) (.var 703) (.var 705), IterPow2O (.succ (.var 0)) (.var 703) (.var 704),
          AppendO (.var 700) (.var 701) (.var 702), RepeatOmegaO twoO (.succ (.var 0)) (.var 701),
          Form.lt (.succ .zero) (.succ (.var 703)), IsRawE0 (.var 700), P],
          ∀ v, (17 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free iterPow2Body_valid (by simp [pair3T_vars, Term.vars]; omega)
        · exact hCtx16 f h1 v (by omega)
      refine exE2_as hv0 hv1 17 18 hRes ⟨by omega, by omega⟩ (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
        (by omega) (by omega) (by omega)
        (fun f hf => hCtx17 f hf hv0 (Or.inr (by omega))) (fun f hf => hCtx17 f hf hv1 (Or.inr (by omega)))
        (hQnf hv0 (Or.inr (by omega))) (hQnf hv1 (Or.inr (by omega)))
        (fun f hf => hCtx17 f hf 17 (Or.inl (by omega))) (fun f hf => hCtx17 f hf 18 (Or.inl (by omega)))
        (hQnf 17 (Or.inl (by omega))) (hQnf 18 (Or.inl (by omega)))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
        (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars])
          (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (14 : Nat) ≠ hv0 by omega, show (16 : Nat) ≠ hv0 by omega, show (700 : Nat) ≠ hv0 by omega,
        show hv1 ≠ hv0 by omega, show (14 : Nat) ≠ hv1 by omega, show (16 : Nat) ≠ hv1 by omega, show (17 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega]
      refine exI hv0 (.var 17) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by omega, show (704 : Nat) ≠ hv0 by omega, show (705 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
      refine exI hv1 (.var 18) _ (safe_of_boundIn_below
        (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
      simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (17 : Nat) ≠ hv1 by omega, show (700 : Nat) ≠ hv1 by omega, show (704 : Nat) ≠ hv1 by omega, show (705 : Nat) ≠ hv1 by omega]
      exact andI (leOfLt (leLtTransCtx (andEL assumeHead) (andEL (weakHead (weakHead assumeHead)))))
        (andI (leTransCtx (weakHead hLeB) (andEL (andER assumeHead))) (andER (andER assumeHead)))
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
    (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) ?_))))))
  haveP h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))))
    (termBelow_var (by omega))) (allE_self 0 _ (ofDerives hMain))
  simp only [Form.subst, Form.le, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 700 by omega), form_subst_ex_ne (show hv1 ≠ 700 by omega),
    isRawE0_subst (x := 700) (Or.inl (by omega)), repeatOmegaO_subst (x := 700) (Or.inl (by omega)), appendO_subst (x := 700) (Or.inl (by omega)),
    iterPow2O_subst (x := 700) (Or.inl (by omega)), haltsIn_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 700 by omega, show (701 : Nat) ≠ 700 by omega, show (702 : Nat) ≠ 700 by omega, show (703 : Nat) ≠ 700 by omega,
    show (704 : Nat) ≠ 700 by omega, show (705 : Nat) ≠ 700 by omega, show hv0 ≠ 700 by omega, show hv1 ≠ 700 by omega] at h1
  haveP h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))) (termBelow_var (by omega))) h1
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 701 by omega), form_subst_ex_ne (show hv1 ≠ 701 by omega),
    isRawE0_subst (x := 701) (Or.inl (by omega)), repeatOmegaO_subst (x := 701) (Or.inl (by omega)), appendO_subst (x := 701) (Or.inl (by omega)),
    iterPow2O_subst (x := 701) (Or.inl (by omega)), haltsIn_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 701 by omega, show (1 : Nat) ≠ 701 by omega, show (702 : Nat) ≠ 701 by omega, show (703 : Nat) ≠ 701 by omega,
    show (704 : Nat) ≠ 701 by omega, show (705 : Nat) ≠ 701 by omega, show hv0 ≠ 701 by omega, show hv1 ≠ 701 by omega] at h2
  haveP h3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))))
    (termBelow_var (by omega))) h2
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 702 by omega), form_subst_ex_ne (show hv1 ≠ 702 by omega),
    isRawE0_subst (x := 702) (Or.inl (by omega)), repeatOmegaO_subst (x := 702) (Or.inl (by omega)), appendO_subst (x := 702) (Or.inl (by omega)),
    iterPow2O_subst (x := 702) (Or.inl (by omega)), haltsIn_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 702 by omega, show (1 : Nat) ≠ 702 by omega, show (2 : Nat) ≠ 702 by omega, show (703 : Nat) ≠ 702 by omega,
    show (704 : Nat) ≠ 702 by omega, show (705 : Nat) ≠ 702 by omega, show hv0 ≠ 702 by omega, show hv1 ≠ 702 by omega] at h3
  haveP h4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _)))) (termBelow_var (by omega))) h3
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 703 by omega), form_subst_ex_ne (show hv1 ≠ 703 by omega),
    isRawE0_subst (x := 703) (Or.inl (by omega)), repeatOmegaO_subst (x := 703) (Or.inl (by omega)), appendO_subst (x := 703) (Or.inl (by omega)),
    iterPow2O_subst (x := 703) (Or.inl (by omega)), haltsIn_subst (x := 703) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 703 by omega, show (1 : Nat) ≠ 703 by omega, show (2 : Nat) ≠ 703 by omega, show (3 : Nat) ≠ 703 by omega,
    show (704 : Nat) ≠ 703 by omega, show (705 : Nat) ≠ 703 by omega, show hv0 ≠ 703 by omega, show hv1 ≠ 703 by omega] at h4
  haveP h5 := allE 704 (.var 5) _ (safe_of_boundIn_below (lo := 700) (hi := 906) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (hBinner _ _ _ _ _ _))) (termBelow_var (by omega))) h4
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 704 by omega), form_subst_ex_ne (show hv1 ≠ 704 by omega),
    isRawE0_subst (x := 704) (Or.inl (by omega)), repeatOmegaO_subst (x := 704) (Or.inl (by omega)), appendO_subst (x := 704) (Or.inl (by omega)),
    iterPow2O_subst (x := 704) (Or.inl (by omega)), haltsIn_subst (x := 704) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 704 by omega, show (1 : Nat) ≠ 704 by omega, show (2 : Nat) ≠ 704 by omega, show (3 : Nat) ≠ 704 by omega,
    show (705 : Nat) ≠ 704 by omega, show hv0 ≠ 704 by omega, show hv1 ≠ 704 by omega] at h5
  haveP h6 := allE 705 (.var 6) _ (safe_of_boundIn_below (hBinner _ _ _ _ _ _) (termBelow_var (by omega))) h5
  simp only [Form.subst, form_subst_and, consO_subst, form_subst_ex_ne (show hv0 ≠ 705 by omega), form_subst_ex_ne (show hv1 ≠ 705 by omega),
    isRawE0_subst (x := 705) (Or.inl (by omega)), repeatOmegaO_subst (x := 705) (Or.inl (by omega)), appendO_subst (x := 705) (Or.inl (by omega)),
    iterPow2O_subst (x := 705) (Or.inl (by omega)), haltsIn_subst (x := 705) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 705 by omega, show (1 : Nat) ≠ 705 by omega, show (2 : Nat) ≠ 705 by omega, show (3 : Nat) ≠ 705 by omega,
    show (5 : Nat) ≠ 705 by omega, show hv0 ≠ 705 by omega, show hv1 ≠ 705 by omega] at h6
  exact h6

theorem peel_omega2_rep {Γ : List Form} {k η r a x b T : Term}
    (hk : TermBelow 800 k) (hη : TermBelow 800 η) (hr : TermBelow 800 r) (ha : TermBelow 800 a)
    (hx : TermBelow 800 x) (hb : TermBelow 800 b) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (h1x : Prov Γ (.le (.succ .zero) x)) (hrep : Prov Γ (RepeatOmegaO twoO k r))
    (happ : Prov Γ (AppendO η r a)) (hit : Prov Γ (IterPow2O k x b)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.le (.var hv0) T) (.and (.le b (.var hv1)) (HaltsIn η (.var hv1) (.var hv0)))))) := by
  have hi := inst0123456 (Γ := Γ) peel_omega2_rep_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _) (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))))))))))
    hk hη hr ha hx hb hT
  simp only [Form.subst, Form.le, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega), form_subst_ex_ne (show hv0 ≠ 5 by omega), form_subst_ex_ne (show hv0 ≠ 6 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega), form_subst_ex_ne (show hv0 ≠ 911 by omega), form_subst_ex_ne (show hv0 ≠ 912 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 4 by omega), form_subst_ex_ne (show hv1 ≠ 5 by omega), form_subst_ex_ne (show hv1 ≠ 6 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 909 by omega), form_subst_ex_ne (show hv1 ≠ 910 by omega), form_subst_ex_ne (show hv1 ≠ 911 by omega), form_subst_ex_ne (show hv1 ≠ 912 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)), isRawE0_subst (x := 5) (Or.inl (by omega)), isRawE0_subst (x := 6) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)), isRawE0_subst (x := 911) (Or.inr (by omega)), isRawE0_subst (x := 912) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 0) (Or.inl (by omega)), repeatOmegaO_subst (x := 1) (Or.inl (by omega)), repeatOmegaO_subst (x := 2) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 3) (Or.inl (by omega)), repeatOmegaO_subst (x := 4) (Or.inl (by omega)), repeatOmegaO_subst (x := 5) (Or.inl (by omega)), repeatOmegaO_subst (x := 6) (Or.inl (by omega)),
    repeatOmegaO_subst (x := 906) (Or.inr (by omega)), repeatOmegaO_subst (x := 907) (Or.inr (by omega)), repeatOmegaO_subst (x := 908) (Or.inr (by omega)),
    repeatOmegaO_subst (x := 909) (Or.inr (by omega)), repeatOmegaO_subst (x := 910) (Or.inr (by omega)), repeatOmegaO_subst (x := 911) (Or.inr (by omega)), repeatOmegaO_subst (x := 912) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)), appendO_subst (x := 5) (Or.inl (by omega)), appendO_subst (x := 6) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)), appendO_subst (x := 911) (Or.inr (by omega)), appendO_subst (x := 912) (Or.inr (by omega)),
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)), iterPow2O_subst (x := 2) (Or.inl (by omega)),
    iterPow2O_subst (x := 3) (Or.inl (by omega)), iterPow2O_subst (x := 4) (Or.inl (by omega)), iterPow2O_subst (x := 5) (Or.inl (by omega)), iterPow2O_subst (x := 6) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)), iterPow2O_subst (x := 908) (Or.inr (by omega)),
    iterPow2O_subst (x := 909) (Or.inr (by omega)), iterPow2O_subst (x := 910) (Or.inr (by omega)), iterPow2O_subst (x := 911) (Or.inr (by omega)), iterPow2O_subst (x := 912) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)), haltsIn_subst (x := 5) (Or.inl (by omega)), haltsIn_subst (x := 6) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)), haltsIn_subst (x := 911) (Or.inr (by omega)), haltsIn_subst (x := 912) (Or.inr (by omega)),
    Term.subst, ↓reduceIte,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega, show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega, show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega,
    show (3 : Nat) ≠ 2 by omega, show (4 : Nat) ≠ 2 by omega, show (5 : Nat) ≠ 2 by omega, show (6 : Nat) ≠ 2 by omega,
    show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega,
    show (5 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 4 by omega, show (6 : Nat) ≠ 5 by omega,
    show (906 : Nat) ≠ 1 by omega, show (906 : Nat) ≠ 2 by omega, show (906 : Nat) ≠ 3 by omega, show (906 : Nat) ≠ 4 by omega, show (906 : Nat) ≠ 5 by omega, show (906 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 2 by omega, show (907 : Nat) ≠ 3 by omega, show (907 : Nat) ≠ 4 by omega, show (907 : Nat) ≠ 5 by omega, show (907 : Nat) ≠ 6 by omega,
    show (908 : Nat) ≠ 3 by omega, show (908 : Nat) ≠ 4 by omega, show (908 : Nat) ≠ 5 by omega, show (908 : Nat) ≠ 6 by omega,
    show (909 : Nat) ≠ 4 by omega, show (909 : Nat) ≠ 5 by omega, show (909 : Nat) ≠ 6 by omega,
    show (910 : Nat) ≠ 5 by omega, show (910 : Nat) ≠ 6 by omega, show (911 : Nat) ≠ 6 by omega,
    show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega, show (911 : Nat) ≠ 906 by omega, show (912 : Nat) ≠ 906 by omega,
    show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega, show (911 : Nat) ≠ 907 by omega, show (912 : Nat) ≠ 907 by omega,
    show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega, show (911 : Nat) ≠ 908 by omega, show (912 : Nat) ≠ 908 by omega,
    show (910 : Nat) ≠ 909 by omega, show (911 : Nat) ≠ 909 by omega, show (912 : Nat) ≠ 909 by omega,
    show (911 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 910 by omega, show (912 : Nat) ≠ 911 by omega,
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega, show hv0 ≠ 5 by omega, show hv0 ≠ 6 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega, show hv0 ≠ 911 by omega, show hv0 ≠ 912 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega, show hv1 ≠ 4 by omega, show hv1 ≠ 5 by omega, show hv1 ≠ 6 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega, show hv1 ≠ 910 by omega, show hv1 ≠ 911 by omega, show hv1 ≠ 912 by omega,
    term_subst_of_not_free k 907 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 908 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 909 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 910 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 911 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free k 912 _ (termBelow_not_mem hk (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 911 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 912 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free r 909 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 910 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 911 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free r 912 _ (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 911 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 912 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 911 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 912 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b 912 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE (impE (impE (impE hi hraw) h1x) hrep) happ) hit) hh

/-- Level 3 (master peeling theorem): peeling `ω³` (`η + ω³`, `1 ≤ x`:
    `x ↦ ≥ IterPow2O (S x) x`, `T' < T`). Combined with `iterPow2O_ge_double_exp`
    for `2 ≤ x`, this gives `2^(2^(4*x)) ≤ X` and `T' < T`! -/
theorem peel_omega3_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
      (.imp (IsRawE0 (.var 0)) (.imp (.le (.succ .zero) (.var 2))
      (.imp (AppendO (.var 0) omega3O (.var 1)) (.imp (IterPow2O (.succ (.var 2)) (.var 2) (.var 3))
      (.imp (HaltsIn (.var 1) (.var 2) (.var 4))
        (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.var 4)) (.and (.le (.var 3) (.var hv1)) (HaltsIn (.var 0) (.var hv1) (.var hv0)))))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
    (impI (impI (impI (impI (impI ?_)))))))))
  have hCtx5 : ∀ f ∈ [HaltsIn (.var 1) (.var 2) (.var 4), IterPow2O (.succ (.var 2)) (.var 2) (.var 3),
      AppendO (.var 0) omega3O (.var 1), Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 5 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact allFreeBelow_horn iterPow2Body_valid (termBelow_pair3T (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega)))
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omega3O 5) (termBelow_var (by omega)))
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact allFreeBelow_lt (termBelow_succ (termBelow_zero 5)) (termBelow_succ (termBelow_var (by omega)))
          · have he := List.mem_singleton.mp h4; subst he; exact allFreeBelow_horn rawE0Body_valid (termBelow_var (by omega))
  have hQ5 : AllFreeBelow 5 (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) (.var 4)) (.and (.le (.var 3) (.var hv1)) (HaltsIn (.var 0) (.var hv1) (.var hv0)))))) := by
    intro z hz; exact Nat.lt_of_not_ge fun hge =>
      not_mem_freeVars_ex_if (fun hne0 => not_mem_freeVars_ex_if (fun hne1 => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]; omega)
          (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))) hz
  refine exE_as hv0 10 (repeatOmegaO_total (termBelow_twoO 800) (termBelow_succ (termBelow_var (x := 2) (by omega))))
    (repeatOmegaO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 5) hCtx5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars])) ?_
  simp only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), consO_subst, Term.subst, ↓reduceIte, show (2 : Nat) ≠ hv0 by omega]
  have hCtx11 : ∀ f ∈ [RepeatOmegaO twoO (.succ (.var 2)) (.var 10), HaltsIn (.var 1) (.var 2) (.var 4),
      IterPow2O (.succ (.var 2)) (.var 2) (.var 3), AppendO (.var 0) omega3O (.var 1), Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 11 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_twoO 11) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx5 f h1)
  refine exE_as hv0 11 (appendO_total (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 10) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    (appendO_boundIn _ _ _) (by omega)
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 11) hCtx11 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (hornDerivable_not_free appendBody_valid (by simp [pair3T_vars, Term.vars])) ?_
  simp only [appendO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (10 : Nat) ≠ hv0 by omega]
  haveP hPredTwo := predSuccO_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_zeroO 800) predSuccO_one
  haveP hPredThree := predSuccO_cons (termBelow_zeroO 800) (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_oneO 800) hPredTwo
  haveP hFundOm3 := fundO_omegaPow_succ (termBelow_zeroO 800) (termBelow_twoO 800) (termBelow_var (x := 2) (by omega))
    (termBelow_twoO 800) (termBelow_var (x := 10) (by omega)) hPredThree (weakHead assumeHead)
  haveP hFundA := appendO_fundO (termBelow_var (x := 0) (by omega)) (termBelow_threeO 800) (termBelow_zeroO 800)
    (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega))
    (weakHead (weakHead (weakHead (weakHead assumeHead)))) hFundOm3 assumeHead
  haveP hNotSuccA : .neg (IsSuccO (.var 1)) := negI (negE (not_isSuccO_omegaPow_cons (termBelow_zeroO 800) (termBelow_twoO 800))
    (iffEL (appendO_isSuccO_iff (termBelow_var (x := 0) (by omega)) (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) assumeHead))
  haveP hStep := hardyStepO_nonSucc hFundA hNotSuccA
  haveP hNeA := appendO_ne_zero_cons (termBelow_var (x := 0) (by omega)) (termBelow_threeO 800) (termBelow_zeroO 800) (termBelow_var (x := 1) (by omega))
    (weakHead (weakHead (weakHead (weakHead assumeHead))))
  haveP hUn := haltsIn_step_elim (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 4) (by omega))
    (weakHead (weakHead assumeHead)) hNeA hStep
  have hCtx12 : ∀ f ∈ [AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO twoO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 4), IterPow2O (.succ (.var 2)) (.var 2) (.var 3), AppendO (.var 0) omega3O (.var 1),
      Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 12 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact allFreeBelow_horn appendBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)))
    · exact allFreeBelow_mono (by omega) (hCtx11 f h1)
  refine exE_as hv0 12 hUn (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)) (by omega)
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 12) hCtx12 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]) (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (11 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega]
  haveP hRep := peel_omega2_rep (termBelow_succ (termBelow_var (x := 2) (by omega))) (termBelow_var (x := 0) (by omega))
    (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 11) (by omega)) (termBelow_var (x := 2) (by omega))
    (termBelow_var (x := 3) (by omega)) (termBelow_var (x := 12) (by omega))
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
    (weakHead (weakHead assumeHead)) (weakHead assumeHead) (weakHead (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)
  have hCtx13 : ∀ f ∈ [Form.and (.lt (.var 12) (.var 4)) (HaltsIn (.var 11) (.var 2) (.var 12)),
      AppendO (.var 0) (.var 10) (.var 11), RepeatOmegaO twoO (.succ (.var 2)) (.var 10),
      HaltsIn (.var 1) (.var 2) (.var 4), IterPow2O (.succ (.var 2)) (.var 2) (.var 3), AppendO (.var 0) omega3O (.var 1),
      Form.le (.succ .zero) (.var 2), IsRawE0 (.var 0)], AllFreeBelow 13 f := by
    intro f hf; rcases List.mem_cons.mp hf with rfl | h1
    · exact fun z hz => Nat.lt_of_not_ge fun hge => not_mem_freeVars_and (by simp [Form.freeVars, Term.vars]; omega)
        (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) hz
    · exact allFreeBelow_mono (by omega) (hCtx12 f h1)
  refine exE2_as hv0 hv1 13 14 hRep ⟨by omega, by omega⟩ (by omega)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
    (by omega) (by omega) (by omega)
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (freshInCtx_of_below (N := 13) hCtx13 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (freshInCtx_of_below (N := 13) hCtx13 (by omega)) (freshInCtx_of_below (N := 13) hCtx13 (by omega))
    (allFreeBelow_not_mem (N := 5) hQ5 (by omega)) (allFreeBelow_not_mem (N := 5) hQ5 (by omega))
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
      (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))
    (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars]) (not_mem_freeVars_and (by simp [Form.le, Form.freeVars, Term.vars])
      (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) ?_
  simp only [Form.subst, Form.le, form_subst_and, haltsIn_subst (x := hv0) (Or.inl (by omega)), haltsIn_subst (x := hv1) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega, show (12 : Nat) ≠ hv0 by omega,
    show hv1 ≠ hv0 by omega, show (0 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega, show (12 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
  refine exI hv0 (.var 13) _ (safe_of_boundIn_below (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))) (termBelow_var (by omega))) ?_
  simp only [Form.subst, form_subst_and, form_subst_ex_ne (show hv1 ≠ hv0 by omega), haltsIn_subst (x := hv0) (Or.inl (by omega)),
    Term.subst, ↓reduceIte, show (0 : Nat) ≠ hv0 by omega, show (3 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega, show hv1 ≠ hv0 by omega]
  refine exI hv1 (.var 14) _ (safe_of_boundIn_below
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))) (termBelow_var (by omega))) ?_
  simp only [Form.subst, form_subst_and, haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega, show (4 : Nat) ≠ hv1 by omega, show (13 : Nat) ≠ hv1 by omega]
  exact andI (leLtTransCtx (andEL assumeHead) (andEL (weakHead assumeHead))) (andI (andEL (andER assumeHead)) (andER (andER assumeHead)))

theorem peel_omega3 {Γ : List Form} {η a x b T : Term}
    (hη : TermBelow 800 η) (ha : TermBelow 800 a) (hx : TermBelow 800 x) (hb : TermBelow 800 b) (hT : TermBelow 800 T)
    (hraw : Prov Γ (IsRawE0 η)) (h1x : Prov Γ (.le (.succ .zero) x))
    (happ : Prov Γ (AppendO η omega3O a)) (hit : Prov Γ (IterPow2O (.succ x) x b)) (hh : Prov Γ (HaltsIn a x T)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.lt (.var hv0) T) (.and (.le b (.var hv1)) (HaltsIn η (.var hv1) (.var hv0)))))) := by
  have hi := inst01234 (Γ := Γ) peel_omega3_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (appendO_boundIn _ _ _)
      (allBoundIn_imp (iterPow2O_boundIn _ _ _) (allBoundIn_imp (haltsIn_boundIn _ _ _) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _))))))))))
    hη ha hx hb hT
  simp only [Form.subst, Form.le, form_subst_and, consO_subst,
    form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv0 ≠ 2 by omega),
    form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv0 ≠ 4 by omega),
    form_subst_ex_ne (show hv0 ≠ 906 by omega), form_subst_ex_ne (show hv0 ≠ 907 by omega), form_subst_ex_ne (show hv0 ≠ 908 by omega),
    form_subst_ex_ne (show hv0 ≠ 909 by omega), form_subst_ex_ne (show hv0 ≠ 910 by omega),
    form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 2 by omega),
    form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 4 by omega),
    form_subst_ex_ne (show hv1 ≠ 906 by omega), form_subst_ex_ne (show hv1 ≠ 907 by omega), form_subst_ex_ne (show hv1 ≠ 908 by omega),
    form_subst_ex_ne (show hv1 ≠ 909 by omega), form_subst_ex_ne (show hv1 ≠ 910 by omega),
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)), isRawE0_subst (x := 2) (Or.inl (by omega)),
    isRawE0_subst (x := 3) (Or.inl (by omega)), isRawE0_subst (x := 4) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)), isRawE0_subst (x := 908) (Or.inr (by omega)),
    isRawE0_subst (x := 909) (Or.inr (by omega)), isRawE0_subst (x := 910) (Or.inr (by omega)),
    appendO_subst (x := 0) (Or.inl (by omega)), appendO_subst (x := 1) (Or.inl (by omega)), appendO_subst (x := 2) (Or.inl (by omega)),
    appendO_subst (x := 3) (Or.inl (by omega)), appendO_subst (x := 4) (Or.inl (by omega)),
    appendO_subst (x := 906) (Or.inr (by omega)), appendO_subst (x := 907) (Or.inr (by omega)), appendO_subst (x := 908) (Or.inr (by omega)),
    appendO_subst (x := 909) (Or.inr (by omega)), appendO_subst (x := 910) (Or.inr (by omega)),
    iterPow2O_subst (x := 0) (Or.inl (by omega)), iterPow2O_subst (x := 1) (Or.inl (by omega)), iterPow2O_subst (x := 2) (Or.inl (by omega)),
    iterPow2O_subst (x := 3) (Or.inl (by omega)), iterPow2O_subst (x := 4) (Or.inl (by omega)),
    iterPow2O_subst (x := 906) (Or.inr (by omega)), iterPow2O_subst (x := 907) (Or.inr (by omega)), iterPow2O_subst (x := 908) (Or.inr (by omega)),
    iterPow2O_subst (x := 909) (Or.inr (by omega)), iterPow2O_subst (x := 910) (Or.inr (by omega)),
    haltsIn_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 2) (Or.inl (by omega)),
    haltsIn_subst (x := 3) (Or.inl (by omega)), haltsIn_subst (x := 4) (Or.inl (by omega)),
    haltsIn_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 908) (Or.inr (by omega)),
    haltsIn_subst (x := 909) (Or.inr (by omega)), haltsIn_subst (x := 910) (Or.inr (by omega)),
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
    show hv0 ≠ 0 by omega, show hv0 ≠ 1 by omega, show hv0 ≠ 2 by omega, show hv0 ≠ 3 by omega, show hv0 ≠ 4 by omega,
    show hv0 ≠ 906 by omega, show hv0 ≠ 907 by omega, show hv0 ≠ 908 by omega, show hv0 ≠ 909 by omega, show hv0 ≠ 910 by omega,
    show hv1 ≠ 0 by omega, show hv1 ≠ 1 by omega, show hv1 ≠ 2 by omega, show hv1 ≠ 3 by omega, show hv1 ≠ 4 by omega,
    show hv1 ≠ 906 by omega, show hv1 ≠ 907 by omega, show hv1 ≠ 908 by omega, show hv1 ≠ 909 by omega, show hv1 ≠ 910 by omega,
    term_subst_of_not_free η 907 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 908 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 909 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free η 910 _ (termBelow_not_mem hη (by omega)),
    term_subst_of_not_free a 908 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 909 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free a 910 _ (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free x 909 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free x 910 _ (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free b 910 _ (termBelow_not_mem hb (by omega))] at hi
  exact impE (impE (impE (impE (impE hi hraw) h1x) happ) hit) hh

end PAKit.Peel

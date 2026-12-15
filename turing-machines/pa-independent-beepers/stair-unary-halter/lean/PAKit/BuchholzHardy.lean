import PAKit.BuchholzEval
import PAKit.PeelOmega3

/-!
# Buchholz Descent to Hardy Contradiction (`BuchholzHardy`)

Connects the Buchholz infinitary proof-code evaluator (`PAKit.BuchholzEval`) with
the Hardy `ω^3`-peeling theorem (`PAKit.PeelOmega3`) and Hardy monotonicity (`PAKit.Peel`)
inside `BeeperPA.Spec.PA`:

1. `stepBoundP_le_double_exp`: if `s + (cap + 4) ≤ x`, `StepBoundP (pairT ctx cap) s s'`,
   `Pow2O (4 * x) p0`, and `Pow2O p0 q`, then `s' + (cap + 8) ≤ q`.
2. `shift3O_isRawE0`, `tauO_lt_omegaPow`, `tauO_le_add`: ordinal-shift & `τ_k` helpers.
3. `no_haltsIn_valid_root_closed`: by strong induction on Hardy halting time `T`,
   no valid root proof code at `nilL`, rank `0` can have `HaltsIn (shift3(α) + ω^3) x T`
   whenever `s + (cap + 4) ≤ x`.
4. `valid_root_tau_not_hardy_s` / `valid_root_tau_not_hardy`: under `H_Hardy`, no valid
   root proof code at `nilL`, rank `0` can have ordinal `α < τ_k`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

private theorem tbV (N x : Nat) (h : x < N) : TermBelow N (.var x) := termBelow_var h

private theorem withHead1 {A Q : Form} {Δ : List Form}
    (k : Prov (A :: Δ) A → (∀ {f}, Prov Δ f → Prov (A :: Δ) f) → Prov (A :: Δ) Q) :
    Prov (A :: Δ) Q :=
  k assumeHead (fun hx => weakHead hx)

private theorem allE_hi {Γ : List Form} {x : Nat} {t : Term} {f : Form}
    (h : Prov Γ (.all x f)) (hs : SafeSubst x t f) : Prov Γ (f.subst x t) :=
  allE x t f hs h

/-! ## 1. Elementary Arithmetic & `StepBoundP` Double-Exponential Domination -/

private theorem numAddEq {Δ : List Form} (m : Nat) :
    (n : Nat) → Prov Δ (.eq (.add (.num m) (.num n)) (.num (m + n)))
  | 0 => addZero (.num m)
  | n + 1 => eqTrans (addSucc (.num m) (.num n)) (congrSucc (numAddEq m n))

private theorem numMulEq {Δ : List Form} (m : Nat) :
    (n : Nat) → Prov Δ (.eq (.mul (.num m) (.num n)) (.num (m * n)))
  | 0 => mulZero (.num m)
  | n + 1 => eqTrans (mulSucc (.num m) (.num n))
      (eqTrans (congrAddL (.num m) (numMulEq m n)) (numAddEq (m * n) m))

private theorem numLe {Δ : List Form} {m n : Nat} (h : m ≤ n) : Prov Δ (.le (.num m) (.num n)) :=
  numLt (Nat.lt_succ_of_le h)

private theorem oneMulEq {Δ : List Form} (t : Term) : Prov Δ (.eq (.mul (.num 1) t) t) :=
  eqTrans (succMul .zero t) (eqTrans (congrAddL t (zeroMul t)) (zeroAdd t))

private theorem twoMulEq {Δ : List Form} (t : Term) : Prov Δ (.eq (.mul (.num 2) t) (.add t t)) :=
  eqTrans (succMul (.num 1) t) (congrAddL t (oneMulEq t))

private theorem addTwoEq {Δ : List Form} (t : Term) :
    Prov Δ (.eq (.add t (.num 2)) (.succ (.succ t))) :=
  eqTrans (addSucc t (.num 1)) (congrSucc (eqTrans (addSucc t .zero) (congrSucc (addZero t))))

private theorem addAddSucc {Δ : List Form} (a b c : Term) :
    Prov Δ (.eq (.add a (.add b (.succ c))) (.succ (.add a (.add b c)))) :=
  eqTrans (congrAddR a (addSucc b c)) (addSucc a (.add b c))

private theorem addSucc4Eq {Δ : List Form} (a b : Term) :
    Prov Δ (.eq (.succ (.succ (.succ (.succ (.add a (.add b (.num 4))))))) (.add a (.add b (.num 8)))) :=
  eqSymm (eqTrans (addAddSucc a b (.num 7))
    (congrSucc (eqTrans (addAddSucc a b (.num 6))
      (congrSucc (eqTrans (addAddSucc a b (.num 5))
        (congrSucc (addAddSucc a b (.num 4))))))))

private theorem pow2O_four {Δ : List Form} : Prov Δ (Pow2O (.num 4) (.num 16)) := by
  have h1 : Prov Δ (Pow2O (.num 1) (.num 2)) :=
    pow2O_congr (termBelow_num 800 1) (termBelow_add (termBelow_num 800 1) (termBelow_num 800 1))
      (termBelow_num 800 1) (termBelow_num 800 2) (eqRefl _) (numAddEq 1 1)
      (pow2O_succ (termBelow_zero 800) (termBelow_num 800 1) pow2O_zero)
  have h2 : Prov Δ (Pow2O (.num 2) (.num 4)) :=
    pow2O_congr (termBelow_num 800 2) (termBelow_add (termBelow_num 800 2) (termBelow_num 800 2))
      (termBelow_num 800 2) (termBelow_num 800 4) (eqRefl _) (numAddEq 2 2)
      (pow2O_succ (termBelow_num 800 1) (termBelow_num 800 2) h1)
  have h3 : Prov Δ (Pow2O (.num 3) (.num 8)) :=
    pow2O_congr (termBelow_num 800 3) (termBelow_add (termBelow_num 800 4) (termBelow_num 800 4))
      (termBelow_num 800 3) (termBelow_num 800 8) (eqRefl _) (numAddEq 4 4)
      (pow2O_succ (termBelow_num 800 2) (termBelow_num 800 4) h2)
  exact pow2O_congr (termBelow_num 800 4) (termBelow_add (termBelow_num 800 8) (termBelow_num 800 8))
    (termBelow_num 800 4) (termBelow_num 800 16) (eqRefl _) (numAddEq 8 8)
    (pow2O_succ (termBelow_num 800 3) (termBelow_num 800 8) h3)

/-- Core double-exponential domination: if `s + (cap + 4) ≤ x`, `b2 = 2^((s+2)*(cap+2))`,
    `s' ≤ 8 * b2`, `p0 = 2^(4 * x)`, and `q = 2^p0`, then `s' + (cap + 8) ≤ q`. -/
theorem stepBound_le_double_exp_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (.le (.add (.var 0) (.add (.var 1) (.num 4))) (.var 2))
        (.imp (Pow2O (.mul (.succ (.succ (.var 0))) (.succ (.succ (.var 1)))) (.var 6))
          (.imp (.le (.var 3) (.mul (.num 8) (.var 6)))
            (.imp (Pow2O (.mul (.num 4) (.var 2)) (.var 4))
              (.imp (Pow2O (.var 4) (.var 5))
                (.le (.add (.var 3) (.add (.var 1) (.num 8))) (.var 5)))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
    (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _)
      (allI 6 (freshInCtx_nil _) (impI (impI (impI (impI (impI ?_)))))))))))
  let s : Term := .var 0
  let cap : Term := .var 1
  let x : Term := .var 2
  let s' : Term := .var 3
  let p0 : Term := .var 4
  let q : Term := .var 5
  let b2 : Term := .var 6
  let A : Term := .mul (.succ (.succ s)) (.succ (.succ cap))
  let Δ0 : List Form := [Pow2O p0 q, Pow2O (.mul (.num 4) x) p0, .le s' (.mul (.num 8) b2),
    Pow2O A b2, .le (.add s (.add cap (.num 4))) x]
  have hCtx7 : CtxFreeBelow 7 Δ0 :=
    ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (tbV 7 4 (by omega)) (tbV 7 5 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_num 7 4) (tbV 7 2 (by omega))) (tbV 7 4 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_le (tbV 7 3 (by omega)) (termBelow_mul (termBelow_num 7 8) (tbV 7 6 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_succ (termBelow_succ (tbV 7 0 (by omega)))) (termBelow_succ (termBelow_succ (tbV 7 1 (by omega))))) (tbV 7 6 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_le (termBelow_add (tbV 7 0 (by omega)) (termBelow_add (tbV 7 1 (by omega)) (termBelow_num 7 4))) (tbV 7 2 (by omega)))
      (ctxFreeBelow_nil 7)))))
  have hQ7 : AllFreeBelow 7 (.le (.add s' (.add cap (.num 8))) q) :=
    allFreeBelow_le (termBelow_add (tbV 7 3 (by omega)) (termBelow_add (tbV 7 1 (by omega)) (termBelow_num 7 8))) (tbV 7 5 (by omega))
  -- Unpack u = 2^(2 * x) into var 10
  have hPow2x : Prov Δ0 (.ex hv0 (Pow2O (.mul (.num 2) x) (.var hv0))) :=
    pow2O_total (termBelow_mul (termBelow_num 800 2) (tbV8 2))
  refine exE1_low hv0 10 hPow2x (by omega) ⟨by omega, by omega⟩ (pow2O_boundIn _ _)
    (ctxFreeBelow_mono (N := 10) (by omega) hCtx7) (allFreeBelow_mono (by omega) hQ7)
    (allFreeBelow_ex fun z hz => by
      have h := (pairT_vars (.mul (.num 2) x) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz)
      simp only [x, Term.vars, Term.num, List.mem_append, List.mem_singleton, List.not_mem_nil] at h
      rcases h with (h | rfl) | rfl
      · exact nomatch h
      · exact Or.inr (by omega)
      · exact Or.inl rfl) fun _ => ?_
  simp (disch := omega) only [pow2O_subst (x := hv0) (Or.inl (by omega)), x, Term.subst, Term.num, ↓reduceIte]
  refine withHead1 fun hu hW => ?_
  have hq : Prov _ (Pow2O p0 q) := hW assumeHead
  have hp0 : Prov _ (Pow2O (.mul (.num 4) x) p0) := hW (weakHead assumeHead)
  have hs' : Prov _ (.le s' (.mul (.num 8) b2)) := hW (weakHead (weakHead assumeHead))
  have hb2 : Prov _ (Pow2O A b2) := hW (weakHead (weakHead (weakHead assumeHead)))
  have h4 : Prov _ (.le (.add s (.add cap (.num 4))) x) := hW (weakHead (weakHead (weakHead (weakHead assumeHead))))
  let u : Term := .var 10
  -- (1) cap + 8 ≤ 4 * (cap + 2)
  have h4Cap2Eq : ∀ {Γ}, Prov Γ (.eq (.mul (.num 4) (.succ (.succ cap))) (.add (.mul (.num 4) cap) (.num 8))) :=
    eqTrans (mulSucc (.num 4) (.succ cap))
      (eqTrans (congrAddL (.num 4) (mulSucc (.num 4) cap))
        (eqTrans (addAssoc (.mul (.num 4) cap) (.num 4) (.num 4))
          (congrAddR (.mul (.num 4) cap) (numAddEq 4 4))))
  have hCapLe4Cap : ∀ {Γ}, Prov Γ (.le cap (.mul (.num 4) cap)) :=
    leRwL (.mul (.num 4) cap) (oneMulEq cap) (mulLeMulR cap (numLe (m := 1) (n := 4) (by omega)))
  have hCap8Le4Cap2 : ∀ {Γ}, Prov Γ (.le (.add cap (.num 8)) (.mul (.num 4) (.succ (.succ cap)))) :=
    leRwR (.add cap (.num 8)) (eqSymm h4Cap2Eq) (addLeAddR (.num 8) hCapLe4Cap)
  -- (2) 4 * (cap + 2) ≤ 2 * A ≤ 2 * b2
  have h2LeS2 : ∀ {Γ}, Prov Γ (.le (.num 2) (.succ (.succ s))) :=
    succLtSucc (succLtSucc (zeroLtSucc s))
  have h4Le2S2 : ∀ {Γ}, Prov Γ (.le (.num 4) (.mul (.num 2) (.succ (.succ s)))) :=
    leRwL (.mul (.num 2) (.succ (.succ s))) (numMulEq 2 2) (mulLeMulL (.num 2) h2LeS2)
  have h4Cap2Le2A : ∀ {Γ}, Prov Γ (.le (.mul (.num 4) (.succ (.succ cap))) (.mul (.num 2) A)) :=
    leRwR (.mul (.num 4) (.succ (.succ cap))) (mulAssoc (.num 2) (.succ (.succ s)) (.succ (.succ cap)))
      (mulLeMulR (.succ (.succ cap)) h4Le2S2)
  have hALeB2 : Prov _ (.le A b2) :=
    leOfLt (pow2O_gt (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 0))) (termBelow_succ (termBelow_succ (tbV8 1)))) (tbV8 6) hb2)
  have hCap8Le2B2 : Prov _ (.le (.add cap (.num 8)) (.mul (.num 2) b2)) :=
    leTransCtx hCap8Le4Cap2 (leTransCtx h4Cap2Le2A (mulLeMulL (.num 2) hALeB2))
  -- (3) s' + (cap + 8) ≤ 16 * b2
  have h8Plus2 : ∀ {Γ}, Prov Γ (.eq (.add (.mul (.num 8) b2) (.mul (.num 2) b2)) (.mul (.num 10) b2)) :=
    eqTrans (eqSymm (mulAddR (.num 8) (.num 2) b2)) (congrMulL b2 (numAddEq 8 2))
  have hLhsLe16B2 : Prov _ (.le (.add s' (.add cap (.num 8))) (.mul (.num 16) b2)) :=
    leTransCtx (leTransCtx (addLeAddR (.add cap (.num 8)) hs') (addLeAddL (.mul (.num 8) b2) hCap8Le2B2))
      (leRwL (.mul (.num 16) b2) (eqSymm h8Plus2) (mulLeMulR b2 (numLe (m := 10) (n := 16) (by omega))))
  -- (4) Pow2O (A + 4) (16 * b2)
  have hPow16B2 : Prov _ (Pow2O (.add A (.num 4)) (.mul (.num 16) b2)) :=
    pow2O_congr (termBelow_add (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 0))) (termBelow_succ (termBelow_succ (tbV8 1)))) (termBelow_num 800 4))
      (termBelow_mul (tbV8 6) (termBelow_num 800 16))
      (termBelow_add (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 0))) (termBelow_succ (termBelow_succ (tbV8 1)))) (termBelow_num 800 4))
      (termBelow_mul (termBelow_num 800 16) (tbV8 6)) (eqRefl _) (mulComm b2 (.num 16))
      (pow2O_add_mul (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 0))) (termBelow_succ (termBelow_succ (tbV8 1))))
        (termBelow_num 800 4) (tbV8 6) (termBelow_num 800 16) hb2 pow2O_four)
  -- (5) A + 4 ≤ x * S x
  have hS2LeX : Prov _ (.le (.succ (.succ s)) x) :=
    leTransCtx (leRwL (.add s (.add cap (.num 4))) (addTwoEq s)
      (addLeAddL s (leTransCtx (numLe (m := 2) (n := 4) (by omega)) (rightLeAdd cap (.num 4))))) h4
  have hCap2LeX : Prov _ (.le (.succ (.succ cap)) x) :=
    leTransCtx (leRwL (.add cap (.num 4)) (addTwoEq cap) (addLeAddL cap (numLe (m := 2) (n := 4) (by omega))))
      (leTransCtx (rightLeAdd s (.add cap (.num 4))) h4)
  have h4LeX : Prov _ (.le (.num 4) x) :=
    leTransCtx (rightLeAdd cap (.num 4)) (leTransCtx (rightLeAdd s (.add cap (.num 4))) h4)
  have hALeXX : Prov _ (.le A (.mul x x)) :=
    leTransCtx (mulLeMulR (.succ (.succ cap)) hS2LeX) (mulLeMulL x hCap2LeX)
  have hA4LeXSx : Prov _ (.le (.add A (.num 4)) (.mul x (.succ x))) :=
    leRwR (.add A (.num 4)) (eqSymm (mulSucc x x))
      (leTransCtx (addLeAddR (.num 4) hALeXX) (addLeAddL (.mul x x) h4LeX))
  -- (6) x * S x ≤ u * u = p0
  have hPowUU : Prov _ (Pow2O (.mul (.num 4) x) (.mul u u)) :=
    pow2O_congr (termBelow_add (termBelow_mul (termBelow_num 800 2) (tbV8 2)) (termBelow_mul (termBelow_num 800 2) (tbV8 2)))
      (termBelow_mul (tbV8 10) (tbV8 10)) (termBelow_mul (termBelow_num 800 4) (tbV8 2)) (termBelow_mul (tbV8 10) (tbV8 10))
      (eqTrans (eqSymm (mulAddR (.num 2) (.num 2) x)) (congrMulL x (numAddEq 2 2))) (eqRefl _)
      (pow2O_add_mul (termBelow_mul (termBelow_num 800 2) (tbV8 2)) (termBelow_mul (termBelow_num 800 2) (tbV8 2))
        (tbV8 10) (tbV8 10) hu hu)
  have hUUeqP0 : Prov _ (.eq (.mul u u) p0) :=
    pow2O_unique (termBelow_mul (termBelow_num 800 4) (tbV8 2)) (termBelow_mul (tbV8 10) (tbV8 10)) (tbV8 4) hPowUU hp0
  have h2xLeU : Prov _ (.le (.mul (.num 2) x) u) :=
    leOfLt (pow2O_gt (termBelow_mul (termBelow_num 800 2) (tbV8 2)) (tbV8 10) hu)
  have h1LeX : Prov _ (.le (.num 1) x) := leTransCtx (numLe (m := 1) (n := 4) (by omega)) h4LeX
  have hSxLe2x : Prov _ (.le (.succ x) (.mul (.num 2) x)) :=
    leRwR (.succ x) (eqSymm (twoMulEq x))
      (leRwL (.add x x) (eqTrans (addSucc x .zero) (congrSucc (addZero x))) (addLeAddL x h1LeX))
  have hSxLeU : Prov _ (.le (.succ x) u) := leTransCtx hSxLe2x h2xLeU
  have hXLeU : Prov _ (.le x u) := leTransCtx (leOfLt (ltSuccSelf x)) hSxLeU
  have hXSxLeP0 : Prov _ (.le (.mul x (.succ x)) p0) :=
    leRwR (.mul x (.succ x)) hUUeqP0 (leTransCtx (mulLeMulR (.succ x) hXLeU) (mulLeMulL u hSxLeU))
  -- (7) 16 * b2 ≤ q
  have h16B2LeQ : Prov _ (.le (.mul (.num 16) b2) q) :=
    pow2O_mono (termBelow_add (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 0))) (termBelow_succ (termBelow_succ (tbV8 1)))) (termBelow_num 800 4))
      (tbV8 4) (termBelow_mul (termBelow_num 800 16) (tbV8 6)) (tbV8 5)
      (leTransCtx hA4LeXSx hXSxLeP0) hPow16B2 hq
  exact leTransCtx hLhsLe16B2 h16B2LeQ

theorem stepBoundP_le_double_exp_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
      (.imp (.le (.add (.var 2) (.add (.var 1) (.num 4))) (.var 3))
        (.imp (StepBoundP (pairT (.var 0) (.var 1)) (.var 2) (.var 4))
          (.imp (Pow2O (.mul (.num 4) (.var 3)) (.var 5))
            (.imp (Pow2O (.var 5) (.var 6))
              (.le (.add (.var 4) (.add (.var 1) (.num 8))) (.var 6))))))))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
    (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _)
      (allI 6 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))))))
  have hCtx7 : CtxFreeBelow 7 [Pow2O (.var 5) (.var 6), Pow2O (.mul (.num 4) (.var 3)) (.var 5),
      StepBoundP (pairT (.var 0) (.var 1)) (.var 2) (.var 4),
      .le (.add (.var 2) (.add (.var 1) (.num 4))) (.var 3)] :=
    ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (tbV 7 5 (by omega)) (tbV 7 6 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_horn pow2Body_valid (termBelow_pairT (termBelow_mul (termBelow_num 7 4) (tbV 7 3 (by omega))) (tbV 7 5 (by omega))))
    (ctxFreeBelow_cons (fun z hz => by
      rcases stepBoundP_freeVars (pairT (.var 0) (.var 1)) (.var 2) (.var 4) z hz with h | h | h
      · simp [pairT_vars, Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega)
    (ctxFreeBelow_cons (allFreeBelow_le (termBelow_add (tbV 7 2 (by omega)) (termBelow_add (tbV 7 1 (by omega)) (termBelow_num 7 4))) (tbV 7 3 (by omega)))
      (ctxFreeBelow_nil 7))))
  have hQ7 : AllFreeBelow 7 (.le (.add (.var 4) (.add (.var 1) (.num 8))) (.var 6)) :=
    allFreeBelow_le (termBelow_add (tbV 7 4 (by omega)) (termBelow_add (tbV 7 1 (by omega)) (termBelow_num 7 8))) (tbV 7 6 (by omega))
  -- Unpack StepBoundP at weakHead (weakHead assumeHead) using exE3_low via exE_list_700_head? Use exE3_low directly:
  have hSB : Prov [Pow2O (.var 5) (.var 6), Pow2O (.mul (.num 4) (.var 3)) (.var 5),
      StepBoundP (pairT (.var 0) (.var 1)) (.var 2) (.var 4),
      .le (.add (.var 2) (.add (.var 1) (.num 4))) (.var 3)]
      (StepBoundP (pairT (.var 0) (.var 1)) (.var 2) (.var 4)) := weakHead (weakHead assumeHead)
  refine exE3_low fb0 fb1 fb2 10 11 12 hSB (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
    (ctxFreeBelow_mono (N := 10) (by omega) hCtx7) (allFreeBelow_mono (by omega) hQ7)
    (fun z hz => by
      rcases stepBoundP_freeVars (pairT (.var 0) (.var 1)) (.var 2) (.var 4) z hz with h | h | h
      · simp [pairT_vars, Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega) ?_
  simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
    pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)),
    pow2O_subst (x := fb2) (Or.inl (by omega)), Term.subst, Term.num, ↓reduceIte, if_neg]
  refine withHead1 fun hUn hW => ?_
  have hCapEq : Prov _ (.eq (.var 11) (.var 1)) := eqSymm (pair_injR (andEL hUn))
  have hPowB2 := pow2O_congr
    (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 11)))) (tbV8 12)
    (termBelow_mul (termBelow_succ (termBelow_succ (tbV8 2))) (termBelow_succ (termBelow_succ (tbV8 1)))) (tbV8 12)
    (congrMulR (.succ (.succ (.var 2))) (congrSucc (congrSucc hCapEq))) (eqRefl _) (andEL (andER hUn))
  have hi := hW (inst0123456 stepBound_le_double_exp_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _)
      (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (pow2O_boundIn _ _)
        (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))))
    (tbV8 2) (tbV8 1) (tbV8 3) (tbV8 4) (tbV8 5) (tbV8 6) (tbV8 12))
  simp (disch := omega) only [Form.subst, subst_le,
    pow2O_subst (x := 0) (Or.inl (by omega)), pow2O_subst (x := 1) (Or.inl (by omega)),
    pow2O_subst (x := 2) (Or.inl (by omega)), pow2O_subst (x := 3) (Or.inl (by omega)),
    pow2O_subst (x := 4) (Or.inl (by omega)), pow2O_subst (x := 5) (Or.inl (by omega)),
    pow2O_subst (x := 6) (Or.inl (by omega)),
    pow2O_subst (x := 906) (Or.inr (by omega)), pow2O_subst (x := 907) (Or.inr (by omega)),
    pow2O_subst (x := 908) (Or.inr (by omega)), pow2O_subst (x := 909) (Or.inr (by omega)),
    pow2O_subst (x := 910) (Or.inr (by omega)), pow2O_subst (x := 911) (Or.inr (by omega)),
    pow2O_subst (x := 912) (Or.inr (by omega)), Term.subst, Term.num, ↓reduceIte, if_neg] at hi
  exact impE (impE (impE (impE (impE hi (hW (weakHead (weakHead (weakHead assumeHead))))) hPowB2)
    (andER (andER hUn))) (hW (weakHead assumeHead))) (hW assumeHead)

theorem stepBoundP_le_double_exp {Δ : List Form} {ctx cap s x s' p0 q : Term}
    (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (hs : TermBelow 800 s) (hx : TermBelow 800 x)
    (hs' : TermBelow 800 s') (hp0 : TermBelow 800 p0) (hq : TermBelow 800 q)
    (h4 : Prov Δ (.le (.add s (.add cap (.num 4))) x))
    (hsb : Prov Δ (StepBoundP (pairT ctx cap) s s'))
    (hPow1 : Prov Δ (Pow2O (.mul (.num 4) x) p0))
    (hPow2 : Prov Δ (Pow2O p0 q)) :
    Prov Δ (.le (.add s' (.add cap (.num 8))) q) := by
  have hi := inst0123456 (Γ := Δ) stepBoundP_le_double_exp_closed
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (stepBoundP_boundIn _ _ _)
      (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_imp (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))))
    hctx hcap hs hx hs' hp0 hq
  have hSBLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 u,
      (StepBoundP a0 a1 a2).subst z u = StepBoundP (a0.subst z u) (a1.subst z u) (a2.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _
  have hSBHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 u,
      (StepBoundP a0 a1 a2).subst z u = StepBoundP (a0.subst z u) (a1.subst z u) (a2.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inr (by omega)) _ _ _ _
  have hPLo : ∀ {z : Nat} (_ : z < 800) a0 a1 u,
      (Pow2O a0 a1).subst z u = Pow2O (a0.subst z u) (a1.subst z u) :=
    fun hz _ _ _ => pow2O_subst (Or.inl (by omega)) _ _ _
  have hPHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 u,
      (Pow2O a0 a1).subst z u = Pow2O (a0.subst z u) (a1.subst z u) :=
    fun hz _ _ _ => pow2O_subst (Or.inr (by omega)) _ _ _
  simp (disch := omega) only [Form.subst, subst_le, Code.pairT_subst, hSBLo, hSBHi, hPLo, hPHi,
    Term.subst, Term.num, ↓reduceIte, if_neg,
    tb_sub_800 hctx, tb_sub_800 hcap, tb_sub_800 hs, tb_sub_800 hx, tb_sub_800 hs', tb_sub_800 hp0] at hi
  exact impE (impE (impE (impE hi h4) hsb) hPow1) hPow2

/-! ## 2. `shift3O_isRawE0`, `tauO_lt_omegaPow`, `tauO_le_add`, and `h_hardy_inst` -/

theorem shift3O_isRawE0_closed :
    Derives (.all 0 (.all 1 (.imp (IsRawE0 (.var 0)) (.imp (Shift3O (.var 0) (.var 1)) (IsRawE0 (.var 1)))))) := by
  let F := Form.all 700 (.imp (IsRawE0 (.var 0)) (.imp (Shift3O (.var 0) (.var 700)) (IsRawE0 (.var 700))))
  have hBF : ValidIndBound F := validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_of_boundIn (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (isRawE0_boundIn _))))
  have hF1 : AllFreeBelow 1 F := allFreeBelow_all fun z hz => by
    simp only [Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · have := hornDerivable_freeVars rawE0Body_valid _ z h1; simp [Term.vars] at this; exact Or.inr (by omega)
    · rcases (pairT_vars (.var 0) (.var 700) z).mp (hornDerivable_freeVars shift3Body_valid _ z h2) with h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h
    · have := hornDerivable_freeVars rawE0Body_valid _ z h3; simp [Term.vars] at this; exact Or.inl this
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow := allFreeBelow_IH1 hF1
    refine allI 700 (freshInCtx_cons (allFreeBelow_not_mem (N := 1) hIHLow (by omega)) (freshInCtx_nil _)) (impI (impI ?_))
    have hCtx : ∀ f ∈ [Shift3O (.var 0) (.var 700), IsRawE0 (.var 0),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))],
        ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
      intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
      · exact hornDerivable_not_free shift3Body_valid (by simp [pairT_vars, Term.vars]; omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
        · have he := List.mem_singleton.mp h2; subst he; exact allFreeBelow_not_mem (N := 1) hIHLow (by omega)
    have hQlow : AllFreeBelow 800 (IsRawE0 (.var 700)) :=
      allFreeBelow_horn rawE0Body_valid (tbV8 700)
    have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (IsRawE0 (.var 700)).freeVars := fun v hv =>
      hornDerivable_not_free rawE0Body_valid (by simp [Term.vars]; omega)
    refine shift3O_cases 10 11 12 13 (tbV8 0) (tbV8 700) ⟨by omega, by omega, by omega, by omega⟩
      (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
      ⟨fun f hf => hCtx f hf 10 (Or.inl (by omega)), fun f hf => hCtx f hf 11 (Or.inl (by omega)),
       fun f hf => hCtx f hf 12 (Or.inl (by omega)), fun f hf => hCtx f hf 13 (Or.inl (by omega))⟩
      ⟨hQnf 10 (Or.inl (by omega)), hQnf 11 (Or.inl (by omega)), hQnf 12 (Or.inl (by omega)), hQnf 13 (Or.inl (by omega))⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · exact isRawE0_congr (termBelow_zeroO 800) (tbV8 700) (eqSymm (andER assumeHead)) isRawE0_zero
    · refine withHead1 fun hCase hW => ?_
      have hRawER := isRawE0_cons_inv (tbV8 10) (tbV8 11)
        (isRawE0_congr (tbV8 0) (termBelow_consO (tbV8 10) (tbV8 11)) (andEL hCase) (hW (weakHead assumeHead)))
      have hRawE' := addO_three_isRawE0 (tbV8 10) (tbV8 12) (andEL hRawER) (andEL (andER (andER hCase)))
      have hLtR := ltRwR (.var 11) (eqSymm (andEL hCase)) (consO_tail_lt (.var 10) (.var 11))
      have hIH := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (hW (weakHead (weakHead assumeHead))) (tbV 700 11 (by omega)) hLtR
      simp (disch := omega) only [F, Form.subst, isRawE0_subst (x := 0) (Or.inl (by omega)),
        shift3O_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hIH
      have hI13 := allE 700 (.var 13) _ (safe_of_boundIn_below
        (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (isRawE0_boundIn _))) (tbV8 13)) hIH
      simp (disch := omega) only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)),
        shift3O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hI13
      have hRawR' := impE (impE hI13 (andER hRawER)) (andER (andER (andER hCase)))
      exact isRawE0_congr (termBelow_consO (tbV8 12) (tbV8 13)) (tbV8 700) (eqSymm (andEL (andER hCase)))
        (isRawE0_cons (tbV8 12) (tbV8 13) hRawE' hRawR')
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (isRawE0_boundIn _))) (tbV8 1))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp (disch := omega) only [Form.subst, isRawE0_subst (x := 700) (Or.inl (by omega)),
    shift3O_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h1
  exact h1

theorem shift3O_isRawE0 {Δ : List Form} {a sa : Term} (ha : TermBelow 800 a) (hsa : TermBelow 800 sa)
    (hr : Prov Δ (IsRawE0 a)) (hsh : Prov Δ (Shift3O a sa)) : Prov Δ (IsRawE0 sa) := by
  have hi := inst01 (Γ := Δ) shift3O_isRawE0_closed
    (allBoundIn_imp (isRawE0_boundIn _) (allBoundIn_imp (shift3O_boundIn _ _) (isRawE0_boundIn _))) ha hsa
  simp (disch := omega) only [Form.subst,
    isRawE0_subst (x := 0) (Or.inl (by omega)), isRawE0_subst (x := 1) (Or.inl (by omega)),
    isRawE0_subst (x := 906) (Or.inr (by omega)), isRawE0_subst (x := 907) (Or.inr (by omega)),
    shift3O_subst (x := 0) (Or.inl (by omega)), shift3O_subst (x := 1) (Or.inl (by omega)),
    shift3O_subst (x := 906) (Or.inr (by omega)), shift3O_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 ha] at hi
  exact impE (impE hi hr) hsh

/-- `τ_k < ω^(τ_k) = τ_{k+1}` for all `k`. -/
theorem tauO_lt_omegaPow_closed :
    Derives (.all 0 (.all 1 (.imp (TauO (.var 0) (.var 1)) (LtO (.var 1) (omegaPowO (.var 1)))))) := by
  let P := Form.all 700 (.imp (TauO (.var 0) (.var 700)) (LtO (.var 700) (omegaPowO (.var 700))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp (disch := omega) only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), omegaPowO_subst, Term.subst, ↓reduceIte, if_neg]
      refine allI 700 (freshInCtx_nil _) (impI ?_)
      have h0 : Prov [TauO .zero (.var 700)] (.eq zeroO (.var 700)) :=
        tauO_unique (termBelow_zero 800) (termBelow_zeroO 800) (tbV8 700) tauO_zero assumeHead
      exact ltO_congr (termBelow_zeroO 800) (termBelow_omegaPowO (termBelow_zeroO 800))
        (tbV8 700) (termBelow_omegaPowO (tbV8 700)) h0 (consO_congr h0 (eqRefl _))
        (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800))
    · simp (disch := omega) only [P, Form.subst, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), omegaPowO_subst, Term.subst, ↓reduceIte, if_neg]
      refine allI 700 (freshInCtx_cons (not_mem_freeVars_all (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      have hCtx : ∀ f ∈ [TauO (.succ (.var 0)) (.var 700), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · have he := List.mem_singleton.mp h1; subst he
          exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
            (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
            (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, omegaPowO, consO_vars, zeroO, Term.vars]; omega))))
      have hQlow : AllFreeBelow 800 (LtO (.var 700) (omegaPowO (.var 700))) :=
        allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 700) (termBelow_omegaPowO (tbV8 700)) (termBelow_zero 800))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LtO (.var 700) (omegaPowO (.var 700))).freeVars := fun v hv =>
        hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, omegaPowO, consO_vars, zeroO, Term.vars]; omega)
      refine tauO_cases 10 11 (termBelow_succ (tbV8 0)) (tbV8 700) (by omega) (by omega) (by omega)
        (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        assumeHead (botE (negE (succNeZero (.var 0)) (andEL assumeHead))) ?_
      refine withHead1 fun hCase hW => ?_
      have hT11 := tauO_congr (tbV8 10) (tbV8 11) (tbV8 0) (tbV8 11)
        (eqSymm (succInj (andEL hCase))) (eqRefl _) (andER (andER hCase))
      have hIH := allE 700 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (tauO_boundIn _ _) (cmpO_boundIn _ _ _)) (tbV8 11)) (hW (weakHead assumeHead))
      simp (disch := omega) only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)),
        cmpO_subst (x := 700) (Or.inl (by omega)), omegaPowO_subst, Term.subst, ↓reduceIte, if_neg] at hIH
      have hLt11 := impE hIH hT11
      have hEq7 := eqSymm (andEL (andER hCase))
      exact ltO_congr (termBelow_omegaPowO (tbV8 11)) (termBelow_omegaPowO (termBelow_omegaPowO (tbV8 11)))
        (tbV8 700) (termBelow_omegaPowO (tbV8 700)) hEq7 (consO_congr hEq7 (eqRefl _))
        (omegaPowO_lt_omegaPowO (tbV8 11) (termBelow_omegaPowO (tbV8 11)) hLt11)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) ?_)
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below
    (allBoundIn_imp (tauO_boundIn _ _) (cmpO_boundIn _ _ _)) (tbV8 1)) (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp (disch := omega) only [Form.subst, tauO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), omegaPowO_subst, Term.subst, ↓reduceIte, if_neg] at h1
  exact h1

theorem tauO_lt_omegaPow {Δ : List Form} {k τ : Term} (hk : TermBelow 800 k) (hτ : TermBelow 800 τ)
    (ht : Prov Δ (TauO k τ)) : Prov Δ (LtO τ (omegaPowO τ)) := by
  have hi := inst01 (Γ := Δ) tauO_lt_omegaPow_closed
    (allBoundIn_imp (tauO_boundIn _ _) (cmpO_boundIn _ _ _)) hk hτ
  simp (disch := omega) only [Form.subst, omegaPowO_subst,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hk] at hi
  exact impE hi ht

/-- Monotonicity of `τ_k` under addition: `TauO k τ1 → TauO (k + d) τ2 → LeO τ1 τ2`. -/
theorem tauO_le_add_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (TauO (.var 1) (.var 2)) (.imp (TauO (.add (.var 1) (.var 0)) (.var 3)) (LeO (.var 2) (.var 3)))))))) := by
  let P := Form.all 700 (.all 701 (.all 702
    (.imp (TauO (.var 700) (.var 701)) (.imp (TauO (.add (.var 700) (.var 0)) (.var 702)) (LeO (.var 701) (.var 702))))))
  have hMain : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp (disch := omega) only [P, Form.subst, form_subst_or, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (impI (impI ?_))))
      refine withHead1 fun hT0 hW => ?_
      have hT2 := tauO_congr (termBelow_add (tbV8 700) (termBelow_zero 800)) (tbV8 702) (tbV8 700) (tbV8 702)
        (addZero (.var 700)) (eqRefl _) hT0
      exact orIR (tauO_unique (tbV8 700) (tbV8 701) (tbV8 702) (hW assumeHead) hT2)
    · simp (disch := omega) only [P, Form.subst, form_subst_or, tauO_subst (x := 0) (Or.inl (by omega)),
        cmpO_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      have hPFr : ∀ v, 700 ≤ v → v < 703 → v ∉ P.freeVars := fun v ha hb => by
        dsimp only [P]
        by_cases h0 : v = 700; · subst h0; exact not_mem_freeVars_all (Or.inl rfl)
        by_cases h1 : v = 701; · subst h1; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))
        have h2 : v = 702 := by omega
        subst h2; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inl rfl)))))
      refine allI 700 (freshInCtx_cons (hPFr 700 (by omega) (by omega)) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (hPFr 701 (by omega) (by omega)) (freshInCtx_nil _))
          (allI 702 (freshInCtx_cons (hPFr 702 (by omega) (by omega)) (freshInCtx_nil _)) (impI (impI ?_))))
      have hCtx : ∀ f ∈ [TauO (.add (.var 700) (.succ (.var 0))) (.var 702), TauO (.var 700) (.var 701), P],
          ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ f.freeVars := by
        intro f hf v hv; rcases List.mem_cons.mp hf with rfl | h1
        · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega)
          · have he := List.mem_singleton.mp h2; subst he
            exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr
              (not_mem_freeVars_imp (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
                (not_mem_freeVars_imp (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]; omega))
                  (not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
                    (by simp [Form.freeVars, Term.vars]; omega)))))))))
      have hQlow : AllFreeBelow 800 (LeO (.var 701) (.var 702)) :=
        allFreeBelow_or (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV8 701) (tbV8 702) (termBelow_zero 800)))
          (allFreeBelow_eq (tbV8 701) (tbV8 702))
      have hQnf : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (LeO (.var 701) (.var 702)).freeVars := fun v hv =>
        not_mem_freeVars_or (hornDerivable_not_free cmpBody_valid (by simp [pair3T_vars, Term.vars]; omega))
          (by simp [Form.freeVars, Term.vars]; omega)
      have hTSucc : Prov [TauO (.add (.var 700) (.succ (.var 0))) (.var 702), TauO (.var 700) (.var 701), P]
          (TauO (.succ (.add (.var 700) (.var 0))) (.var 702)) :=
        tauO_congr (termBelow_add (tbV8 700) (termBelow_succ (tbV8 0))) (tbV8 702)
          (termBelow_succ (termBelow_add (tbV8 700) (tbV8 0))) (tbV8 702)
          (addSucc (.var 700) (.var 0)) (eqRefl _) assumeHead
      refine tauO_cases 10 11 (termBelow_succ (termBelow_add (tbV8 700) (tbV8 0))) (tbV8 702)
        (by omega) (by omega) (by omega) (fun y hy f hf => hCtx f hf y (Or.inr hy)) hQlow
        (fun f hf => hCtx f hf 10 (Or.inl (by omega))) (fun f hf => hCtx f hf 11 (Or.inl (by omega)))
        (hQnf 10 (Or.inl (by omega))) (hQnf 11 (Or.inl (by omega)))
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        hTSucc (botE (negE (succNeZero (.add (.var 700) (.var 0))) (andEL assumeHead))) ?_
      refine withHead1 fun hCase hW => ?_
      have hT11 := tauO_congr (tbV8 10) (tbV8 11) (termBelow_add (tbV8 700) (tbV8 0)) (tbV8 11)
        (eqSymm (succInj (andEL hCase))) (eqRefl _) (andER (andER hCase))
      have hI0 := allE_self 700 _ (hW (weakHead (weakHead assumeHead)))
      have hI1 := allE_self 701 _ hI0
      have hI2 := allE 702 (.var 11) _ (safe_of_boundIn_below
        (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _)
          (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 11)) hI1
      simp (disch := omega) only [Form.subst, form_subst_or, tauO_subst (x := 702) (Or.inl (by omega)),
        cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hI2
      have hLe11 := impE (impE hI2 (hW (weakHead assumeHead))) hT11
      have hLt11 := ltO_congr (tbV8 11) (termBelow_omegaPowO (tbV8 11)) (tbV8 11) (tbV8 702)
        (eqRefl _) (eqSymm (andEL (andER hCase)))
        (tauO_lt_omegaPow (termBelow_add (tbV8 700) (tbV8 0)) (tbV8 11) hT11)
      exact orIL (ltO_of_leO_of_ltO (tbV8 701) (tbV8 11) (tbV8 702) hLe11 hLt11)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _)
        (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))))) (tbV 701 1 (by omega)))
    (allE_self 0 _ (ofDerives (Γ := []) hMain))
  simp (disch := omega) only [Form.subst, form_subst_or, tauO_subst (x := 700) (Or.inl (by omega)),
    cmpO_subst (x := 700) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _)
        (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))))) (tbV 702 2 (by omega))) h1
  simp (disch := omega) only [Form.subst, form_subst_or, tauO_subst (x := 701) (Or.inl (by omega)),
    cmpO_subst (x := 701) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _)
      (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) (tbV8 3)) h2
  simp (disch := omega) only [Form.subst, form_subst_or, tauO_subst (x := 702) (Or.inl (by omega)),
    cmpO_subst (x := 702) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h3
  exact h3

theorem tauO_le_add {Δ : List Form} {k d τ1 τ2 : Term}
    (hk : TermBelow 800 k) (hd : TermBelow 800 d) (h1 : TermBelow 800 τ1) (h2 : TermBelow 800 τ2)
    (ht1 : Prov Δ (TauO k τ1)) (ht2 : Prov Δ (TauO (.add k d) τ2)) : Prov Δ (LeO τ1 τ2) := by
  have hi := inst0123 (Γ := Δ) tauO_le_add_closed
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (tauO_boundIn _ _)
      (allBoundIn_or (cmpO_boundIn _ _ _) (allBoundIn_eq _ _ _ _)))) hd hk h1 h2
  simp (disch := omega) only [Form.subst, form_subst_or,
    tauO_subst (x := 0) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)),
    tauO_subst (x := 2) (Or.inl (by omega)), tauO_subst (x := 3) (Or.inl (by omega)),
    tauO_subst (x := 906) (Or.inr (by omega)), tauO_subst (x := 907) (Or.inr (by omega)),
    tauO_subst (x := 908) (Or.inr (by omega)), tauO_subst (x := 909) (Or.inr (by omega)),
    cmpO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
    cmpO_subst (x := 2) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
    cmpO_subst (x := 906) (Or.inr (by omega)), cmpO_subst (x := 907) (Or.inr (by omega)),
    cmpO_subst (x := 908) (Or.inr (by omega)), cmpO_subst (x := 909) (Or.inr (by omega)),
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hd, tb_sub_800 hk, tb_sub_800 h1] at hi
  exact impE (impE hi ht1) ht2

private theorem h_hardy_freeVars (z : Nat) : z ∉ H_Hardy.freeVars := by
  simp only [H_Hardy, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append]
  rintro ⟨⟨h1 | h2, hne1⟩, hne0⟩
  · rcases (pairT_vars (.succ (.succ (.succ (.var 0)))) (.var 1) z).mp (hornDerivable_freeVars tauBody_valid _ z h1) with h | h <;>
      simp [Term.vars] at h <;> omega
  · simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at h2
    exact haltsIn_not_free (z := z) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h2.1

/-- Renames `H_Hardy`'s quantifiers to `(906, 907, hv0)` for capture-free instantiation at any `TermBelow 800`. -/
theorem h_hardy_to_hv0 :
    Derives (.imp H_Hardy (.all 906 (.all 907 (.imp (TauO (.succ (.succ (.succ (.var 906)))) (.var 907))
      (.ex hv0 (HaltsIn (.var 907) (.var 906) (.var hv0))))))) := by
  refine impI (allI 906 (freshInCtx_cons (h_hardy_freeVars 906) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (h_hardy_freeVars 907) (freshInCtx_nil _)) (impI ?_)))
  have hH0 : Prov [TauO (.succ (.succ (.succ (.var 906)))) (.var 907), H_Hardy]
      (.all 0 (.all 1 (.imp (TauO (.succ (.succ (.succ (.var 0)))) (.var 1)) (.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2)))))) :=
    weakHead assumeHead
  have h0 := allE_hi (t := .var 906) hH0 (safe_of_not_bound fun z hz hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [Form.ex, boundVars, List.mem_cons, List.mem_append] at hz
    rcases hz with h | h | h | h
    · omega
    · have := tauO_boundIn (.succ (.succ (.succ (.var 0)))) (.var 1) 906 h; omega
    · omega
    · have := haltsIn_boundIn (.var 1) (.var 0) (.var 2) 906 h; omega)
  simp (disch := omega) only [Form.subst, form_subst_ex_ne (show (2 : Nat) ≠ 0 by omega),
    tauO_subst (x := 0) (Or.inl (by omega)), haltsIn_subst (x := 0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h0
  have h1 := allE_hi (t := .var 907) h0 (safe_of_not_bound fun z hz hm => by
    simp only [Term.vars, List.mem_singleton] at hm; subst hm
    simp only [Form.ex, boundVars, List.mem_cons, List.mem_append] at hz
    rcases hz with h | h | h
    · have := tauO_boundIn (.succ (.succ (.succ (.var 906)))) (.var 1) 907 h; omega
    · omega
    · have := haltsIn_boundIn (.var 1) (.var 906) (.var 2) 907 h; omega)
  simp (disch := omega) only [Form.subst, form_subst_ex_ne (show (2 : Nat) ≠ 1 by omega),
    tauO_subst (x := 1) (Or.inl (by omega)), haltsIn_subst (x := 1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at h1
  have hEx := impE h1 assumeHead
  refine exE 2
    (freshInCtx_cons (hornDerivable_not_free tauBody_valid (by simp [pairT_vars, Term.vars]))
      (freshInCtx_cons (h_hardy_freeVars 2) (freshInCtx_nil _)))
    (not_mem_freeVars_ex (Or.inr (haltsIn_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))) hEx ?_
  refine exI hv0 (.var 2) _ (safe_of_boundIn_below (haltsIn_boundIn _ _ _) (tbV8 2)) ?_
  simp (disch := omega) only [haltsIn_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
  exact assumeHead

theorem h_hardy_inst {Δ : List Form} {x τ : Term} (hx : TermBelow 800 x) (hτ : TermBelow 800 τ)
    (hH : Prov Δ H_Hardy) (ht : Prov Δ (TauO (.succ (.succ (.succ x))) τ)) :
    Prov Δ (.ex hv0 (HaltsIn τ x (.var hv0))) := by
  have h0 := impE (ofDerives (Γ := Δ) h_hardy_to_hv0) hH
  have h1 := allE 906 x _ (safe_of_boundIn_below (lo := 800) (hi := 908)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (haltsIn_boundIn _ _ _))))) hx) h0
  simp (disch := omega) only [Form.subst, form_subst_ex_ne (show hv0 ≠ 906 by omega),
    tauO_subst (x := 906) (Or.inr (by omega)), haltsIn_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte, if_neg] at h1
  have h2 := allE 907 τ _ (safe_of_boundIn_below
    (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_ex (by omega) (by omega) (haltsIn_boundIn _ _ _))) hτ) h1
  simp (disch := omega) only [Form.subst, form_subst_ex_ne (show hv0 ≠ 907 by omega),
    tauO_subst (x := 907) (Or.inr (by omega)), haltsIn_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hx] at h2
  exact impE h2 ht

/-! ## 3. Main Descent Theorem (`no_haltsIn_valid_root`) -/

private def nhBody (O : BuchholzOracle) (T ctx cap h α s x sa t : Term) : Form :=
  .imp (Valid O (pairT ctx cap) h nilL α .zero s)
    (.imp (Shift3O α sa)
      (.imp (AppendO sa omega3O t)
        (.imp (.le (.add s (.add cap (.num 4))) x)
          (.neg (HaltsIn t x T)))))

private theorem nhBody_boundIn (O : BuchholzOracle) (T ctx cap h α s x sa t : Term) :
    AllBoundIn 800 906 (nhBody O T ctx cap h α s x sa t) :=
  allBoundIn_imp (valid_boundIn O _ _ _ _ _ _)
    (allBoundIn_imp (shift3O_boundIn _ _)
      (allBoundIn_imp (appendO_boundIn _ _ _)
        (allBoundIn_imp (allBoundIn_lt _ _ _ _)
          (allBoundIn_neg (haltsIn_boundIn _ _ _)))))

private theorem nhBody_subst (O : BuchholzOracle) {z : Nat} (hz : z < 800 ∨ 906 ≤ z)
    (T ctx cap h α s x sa t u : Term) :
    (nhBody O T ctx cap h α s x sa t).subst z u =
      nhBody O (T.subst z u) (ctx.subst z u) (cap.subst z u) (h.subst z u) (α.subst z u)
        (s.subst z u) (x.subst z u) (sa.subst z u) (t.subst z u) := by
  have hz900 : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
  have hz850 : z < 850 ∨ 906 ≤ z := hz.imp (by omega) id
  simp only [nhBody, Form.subst, subst_le, Code.pairT_subst, valid_subst O hz900,
    shift3O_subst hz900, appendO_subst hz900, haltsIn_subst hz850,
    omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO, consT, Term.subst, Term.num, nilL]

/-- By strong induction on Hardy halting time `T`, no valid root proof at `nilL`, rank `0`
    can have `HaltsIn (shift3(α) + ω^3) x T` when `s + (cap + 4) ≤ x`. -/
theorem no_haltsIn_valid_root_closed (O : BuchholzStepOracle) :
    Derives (.all 0 (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
      (nhBody O.toBuchholzOracle (.var 0) (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707))))))))))) := by
  let F := Form.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707
    (nhBody O.toBuchholzOracle (.var 0) (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707)))))))))
  have hBF : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))))))
  have hF1 : AllFreeBelow 1 F := by
    refine allFreeBelow_all fun z hz => ?_
    simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨⟨hb, h707⟩, h706⟩, h705⟩, h704⟩, h703⟩, h702⟩, h701⟩
    by_cases h700 : z = 700; · exact Or.inl h700
    right
    simp only [nhBody, Form.le, Form.freeVars, List.mem_append] at hb
    rcases hb with hv | hsh | happ | hle | hh
    · rcases (validTuple_vars (pairT (.var 700) (.var 701)) (.var 702) nilL (.var 703) .zero (.var 704) z).mp
        (hornDerivable_freeVars (validBody_valid O.toBuchholzOracle) _ z hv) with h | h | h | h | h | h
      · simp [pairT_vars, Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h
      · simp [Term.vars] at h; omega
    · rcases (pairT_vars (.var 703) (.var 706) z).mp (hornDerivable_freeVars shift3Body_valid _ z hsh) with h | h <;>
        (simp [Term.vars] at h; omega)
    · rcases (pair3T_vars (.var 706) omega3O (.var 707) z).mp (hornDerivable_freeVars appendBody_valid _ z happ) with h | h | h
      · simp [Term.vars] at h; omega
      · simp [omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO_vars, Term.vars] at h
      · simp [Term.vars] at h; omega
    · simp [Term.vars, Term.num] at hle; omega
    · by_cases hlt : z < 1; · exact hlt
      exact absurd hh (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
  have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
  have hSubNH : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 u,
      (nhBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8).subst z u =
        nhBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u)
          (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) :=
    fun hz _ _ _ _ _ _ _ _ _ _ => nhBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _
  refine strongInd1 hBF ?_
  have hIHLow := allFreeBelow_IH1 hF1
  have hFr : ∀ v, 1 ≤ v → FreshInCtx v [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))] :=
    fun v hv => freshInCtx_cons (allFreeBelow_not_mem hIHLow hv) (freshInCtx_nil _)
  -- First prove in low variables 1..8 (ctx=1, cap=2, h=3, α=4, s=5, x=6, sa=7, t=8)
  have hLow : Prov [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
      (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8
        (nhBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)))))))))) := by
    refine allI 1 (hFr 1 (by omega)) (allI 2 (hFr 2 (by omega)) (allI 3 (hFr 3 (by omega))
      (allI 4 (hFr 4 (by omega)) (allI 5 (hFr 5 (by omega)) (allI 6 (hFr 6 (by omega))
        (allI 7 (hFr 7 (by omega)) (allI 8 (hFr 8 (by omega))
          (impI (impI (impI (impI (negI ?_))))))))))))
    let Δ0 : List Form := [HaltsIn (.var 8) (.var 6) (.var 0),
      .le (.add (.var 5) (.add (.var 2) (.num 4))) (.var 6),
      AppendO (.var 7) omega3O (.var 8), Shift3O (.var 4) (.var 7),
      Valid O.toBuchholzOracle (pairT (.var 1) (.var 2)) (.var 3) nilL (.var 4) .zero (.var 5),
      .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
    have hCtx9 : CtxFreeBelow 9 Δ0 :=
      ctxFreeBelow_cons (fun z hz => Nat.lt_of_not_ge fun hge => haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz)
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_add (tbV 9 5 (by omega)) (termBelow_add (tbV 9 2 (by omega)) (termBelow_num 9 4))) (tbV 9 6 (by omega)))
      (ctxFreeBelow_cons (allFreeBelow_horn appendBody_valid (termBelow_pair3T (tbV 9 7 (by omega)) (termBelow_omega3O 9) (tbV 9 8 (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn shift3Body_valid (termBelow_pairT (tbV 9 4 (by omega)) (tbV 9 7 (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O.toBuchholzOracle)
        (termBelow_validTuple (termBelow_pairT (tbV 9 1 (by omega)) (tbV 9 2 (by omega))) (tbV 9 3 (by omega))
          (termBelow_zero 9) (tbV 9 4 (by omega)) (termBelow_zero 9) (tbV 9 5 (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_mono (by omega) hIHLow) (ctxFreeBelow_nil 9))))))
    have hBot : AllFreeBelow 9 Form.bot := fun _ h => nomatch h
    -- Step 1: evalRoot_empty_zero_rep -> StepRes -> unpack (h'=10, α'=11, s'=12)
    have hStep : Prov Δ0 (StepRes O.toBuchholzOracle (pairT (.var 1) (.var 2)) nilL (.var 4) .zero (.var 5)) :=
      evalRoot_empty_zero_rep O (termBelow_pairT (tbV8 1) (tbV8 2)) (tbV8 3) (tbV8 4) (tbV8 5)
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
    refine stepRes_elim O.toBuchholzOracle 10 (by omega) (by omega)
      (termBelow_pairT (tbV 9 1 (by omega)) (tbV 9 2 (by omega))) (termBelow_zero 9) (tbV 9 4 (by omega))
      (termBelow_zero 9) (tbV 9 5 (by omega)) hCtx9 hBot hStep ?_
    intro Δ1 hCtx13 l1 hVal' hLtα _ hSB
    have hHalt0 : Prov Δ1 (HaltsIn (.var 8) (.var 6) (.var 0)) := l1 assumeHead
    have hBnd0 : Prov Δ1 (.le (.add (.var 5) (.add (.var 2) (.num 4))) (.var 6)) := l1 (weakHead assumeHead)
    have hApp0 : Prov Δ1 (AppendO (.var 7) omega3O (.var 8)) := l1 (weakHead (weakHead assumeHead))
    have hSh0 : Prov Δ1 (Shift3O (.var 4) (.var 7)) := l1 (weakHead (weakHead (weakHead assumeHead)))
    have hVal0 : Prov Δ1 (Valid O.toBuchholzOracle (pairT (.var 1) (.var 2)) (.var 3) nilL (.var 4) .zero (.var 5)) :=
      l1 (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hIH0 : Prov Δ1 (.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))) :=
      l1 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hCNFα := valid_isCNF O.toBuchholzOracle (termBelow_pairT (tbV8 1) (tbV8 2)) (tbV8 3) (termBelow_zero 800) (tbV8 4) (termBelow_zero 800) (tbV8 5) hVal0
    have hCN' := valid_isCNF_normLeP O.toBuchholzOracle (termBelow_pairT (tbV8 1) (tbV8 2)) (tbV8 10) (termBelow_zero 800) (tbV8 11) (termBelow_zero 800) (tbV8 12) hVal'
    have hCNFα' := andEL hCN'; have hNormP' := andER hCN'
    have hRawα := isCNF_to_raw (tbV8 4) hCNFα
    have hRawα' := isCNF_to_raw (tbV8 11) hCNFα'
    -- Step 2: sa' = 13 (Shift3O α' sa')
    refine exE1_low hv0 13 (shift3O_total (tbV8 11) hRawα') (by omega) ⟨by omega, by omega⟩ (shift3O_boundIn _ _)
      hCtx13 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        rcases (pairT_vars (.var 11) (.var hv0) z).mp (hornDerivable_freeVars shift3Body_valid _ z hz) with h | h <;> simp [Term.vars] at h
        · exact Or.inr (by omega)
        · exact Or.inl h) fun hCtx14 => ?_
    simp (disch := omega) only [shift3O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx14 ⊢
    refine withHead1 fun hSh' w1 => ?_
    have hRawSa' := shift3O_isRawE0 (tbV8 11) (tbV8 13) (w1 hRawα') hSh'
    -- Step 3: t' = 14 (AppendO sa' omega3O t')
    refine exE1_low hv0 14 (appendO_total (tbV8 13) (termBelow_omega3O 800) hRawSa') (by omega) ⟨by omega, by omega⟩
      (appendO_boundIn _ _ _) hCtx14 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        rcases (pair3T_vars (.var 13) omega3O (.var hv0) z).mp (hornDerivable_freeVars appendBody_valid _ z hz) with h | h | h <;>
          simp [omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO_vars, Term.vars] at h
        · exact Or.inr (by omega)
        · exact Or.inl h) fun hCtx15 => ?_
    simp (disch := omega) only [appendO_subst (x := hv0) (Or.inl (by omega)), omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO, consT, Code.pairT_subst, Term.subst, ↓reduceIte, if_neg] at hCtx15 ⊢
    refine withHead1 fun hApp' w2 => ?_
    -- Step 4: B = 15 (IterPow2O (S x) x B)
    refine exE1_low hv0 15 (iterPow2O_total (termBelow_succ (tbV8 6)) (tbV8 6)) (by omega) ⟨by omega, by omega⟩
      (iterPow2O_boundIn _ _ _) hCtx15 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        rcases (pair3T_vars (.succ (.var 6)) (.var 6) (.var hv0) z).mp (hornDerivable_freeVars iterPow2Body_valid _ z hz) with h | h | h <;> simp [Term.vars] at h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl h) fun hCtx16 => ?_
    simp (disch := omega) only [iterPow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx16 ⊢
    refine withHead1 fun hIt w3 => ?_
    -- Step 5: peel_omega3 -> T1 = 16, X1 = 17
    have lA : ∀ {f}, Prov Δ1 f → Prov _ f := fun hx => w3 (w2 (w1 hx))
    have hCNFSaT := shift3O_append_omega3_isCNF (tbV8 4) (tbV8 7) (tbV8 8) (lA hCNFα) (lA hSh0) (lA hApp0)
    have h4LeX : Prov _ (.le (.num 4) (.var 6)) :=
      leTransCtx (rightLeAdd (.var 2) (.num 4)) (leTransCtx (rightLeAdd (.var 5) (.add (.var 2) (.num 4))) (lA hBnd0))
    have h1LeX : Prov _ (.le (.succ .zero) (.var 6)) := leTransCtx (numLe (m := 1) (n := 4) (by omega)) h4LeX
    have hPeel := peel_omega3 (tbV8 7) (tbV8 8) (tbV8 6) (tbV8 15) (tbV8 0)
      (isCNF_to_raw (tbV8 7) (andEL hCNFSaT)) h1LeX (lA hApp0) hIt (lA hHalt0)
    refine exE2_low hv0 hv1 16 17 hPeel (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
      hCtx16 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with (rfl | rfl) | ((rfl | rfl) | hh)
        · exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact absurd rfl hz.2
        · by_cases h0 : z = hv0; · exact Or.inl h0
          by_cases hlt : z < 16; · exact Or.inr hlt
          exact absurd hh (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
    simp (disch := omega) only [form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)),
      haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    have hCtx18 : CtxFreeBelow 18 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_lt (tbV 18 16 (by omega)) (tbV 18 0 (by omega)))
        (allFreeBelow_and (allFreeBelow_le (tbV 18 15 (by omega)) (tbV 18 17 (by omega)))
          (fun z hz => Nat.lt_of_not_ge fun hge => haltsIn_not_free (a := .var 7) (x := .var 17) (T := .var 16)
            (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz)))
      (ctxFreeBelow_mono (by omega) hCtx16)
    refine withHead1 fun hPRes w4 => ?_
    -- Step 6: p0 = 18 (Pow2O (4 * x) p0), q = 19 (Pow2O p0 q)
    refine exE1_low hv0 18 (pow2O_total (termBelow_mul (termBelow_num 800 4) (tbV8 6))) (by omega) ⟨by omega, by omega⟩
      (pow2O_boundIn _ _) hCtx18 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        rcases (pairT_vars (.mul (.num 4) (.var 6)) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz) with h | h <;>
          simp [Term.vars, Term.num] at h
        · exact Or.inr (by omega)
        · exact Or.inl h) fun hCtx19 => ?_
    simp (disch := omega) only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, Term.num, ↓reduceIte, if_neg] at hCtx19 ⊢
    refine withHead1 fun hPow1 w5 => ?_
    refine exE1_low hv0 19 (pow2O_total (tbV8 18)) (by omega) ⟨by omega, by omega⟩
      (pow2O_boundIn _ _) hCtx19 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        rcases (pairT_vars (.var 18) (.var hv0) z).mp (hornDerivable_freeVars pow2Body_valid _ z hz) with h | h <;> simp [Term.vars] at h
        · exact Or.inr (by omega)
        · exact Or.inl h) fun hCtx20 => ?_
    simp (disch := omega) only [pow2O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx20 ⊢
    refine withHead1 fun hPow2 w6 => ?_
    -- Step 7: s' + (cap + 8) ≤ q ≤ B ≤ X1
    have lB : ∀ {f}, Prov Δ1 f → Prov _ f := fun hx => w6 (w5 (w4 (lA hx)))
    have h4LeX' : Prov _ (.le (.num 4) (.var 6)) := w6 (w5 (w4 h4LeX))
    have h2LeX : Prov _ (.le (.succ (.succ .zero)) (.var 6)) := leTransCtx (numLe (m := 2) (n := 4) (by omega)) h4LeX'
    have h3LeSx : Prov _ (.le (.succ (.succ (.succ .zero))) (.succ (.var 6))) :=
      leTransCtx (leTransCtx (numLe (m := 3) (n := 4) (by omega)) h4LeX') (leOfLt (ltSuccSelf (.var 6)))
    have hS'LeQ := stepBoundP_le_double_exp (tbV8 1) (tbV8 2) (tbV8 5) (tbV8 6) (tbV8 12) (tbV8 18) (tbV8 19)
      (lB hBnd0) (lB hSB) (w6 hPow1) hPow2
    have hQLeB := iterPow2O_ge_double_exp (tbV8 6) (termBelow_succ (tbV8 6)) (tbV8 18) (tbV8 19) (tbV8 15)
      h2LeX h3LeSx (w6 hPow1) hPow2 (w6 (w5 (w4 hIt)))
    have hS'8LeX1 : Prov _ (.le (.add (.var 12) (.add (.var 2) (.num 8))) (.var 17)) :=
      leTransCtx hS'LeQ (leTransCtx hQLeB (andEL (andER (w6 (w5 hPRes)))))
    -- Step 8: NormLeO t' X1 & LeO t' sa & IsCNF t'
    have hCNFSa'T' := shift3O_append_omega3_isCNF (tbV8 11) (tbV8 13) (tbV8 14) (lB hCNFα') (w6 (w5 (w4 (w3 (w2 hSh'))))) (w6 (w5 (w4 (w3 hApp'))))
    have hLeT'Sa := shift3O_lt_imp_append_omega3_le (tbV8 11) (tbV8 4) (tbV8 13) (tbV8 7) (tbV8 14)
      (lB hRawα') (lB hRawα) (lB hLtα) (w6 (w5 (w4 (w3 (w2 hSh'))))) (lB hSh0) (w6 (w5 (w4 (w3 hApp'))))
    have hNormα' := normLeP_elim (tbV8 1) (tbV8 2) (tbV8 11) (tbV8 12) (lB hNormP')
    have hNormSa' := normLeO_shift3 (tbV8 11) (termBelow_add (tbV8 12) (termBelow_add (tbV8 2) (termBelow_num 800 4))) (tbV8 13)
      (lB hRawα') hNormα' (w6 (w5 (w4 (w3 (w2 hSh')))))
    have h3LeM : ∀ {Γ}, Prov Γ (.le (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.add (.var 12) (.add (.var 2) (.num 4))))))) :=
      succLtSucc (succLtSucc (succLtSucc (zeroLtSucc _)))
    have hNormT'0 := normLeO_append_omega3 (tbV8 13)
      (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_add (tbV8 12) (termBelow_add (tbV8 2) (termBelow_num 800 4)))))) (tbV8 14)
      (isCNF_to_raw (tbV8 13) (andEL hCNFSa'T')) h3LeM hNormSa' (w6 (w5 (w4 (w3 hApp'))))
    have hNormT'8 := normLeO_congr (tbV8 14)
      (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_add (tbV8 12) (termBelow_add (tbV8 2) (termBelow_num 800 4)))))))
      (tbV8 14) (termBelow_add (tbV8 12) (termBelow_add (tbV8 2) (termBelow_num 800 8)))
      (eqRefl _) (addSucc4Eq (.var 12) (.var 2)) hNormT'0
    have hNormT'X1 := normLeO_mono (tbV8 14) (termBelow_add (tbV8 12) (termBelow_add (tbV8 2) (termBelow_num 800 8))) (tbV8 17)
      (isCNF_to_raw (tbV8 14) (andER hCNFSa'T')) hS'8LeX1 hNormT'8
    -- Step 9: haltsIn_mono -> T2 = 20, X2 = 21
    have hMono := haltsIn_mono (tbV8 7) (tbV8 14) (tbV8 17) (tbV8 16)
      (andEL (w6 (w5 (w4 hCNFSaT)))) (andER hCNFSa'T') hLeT'Sa hNormT'X1 (andER (andER (w6 (w5 hPRes))))
    refine exE2_low hv0 hv1 20 21 hMono (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
      hCtx20 (allFreeBelow_mono (by omega) hBot)
      (allFreeBelow_ex fun z hz => by
        simp only [Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
        rcases hz.1 with (rfl | rfl) | ((rfl | rfl) | hh)
        · exact Or.inl rfl
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact absurd rfl hz.2
        · by_cases h0 : z = hv0; · exact Or.inl h0
          by_cases hlt : z < 20; · exact Or.inr hlt
          exact absurd hh (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
    simp (disch := omega) only [form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)),
      haltsIn_subst (x := hv1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    refine withHead1 fun hMRes w7 => ?_
    -- Step 10: apply IH at T2 = 20 < T = 0!
    have hLtT2 : Prov _ (.lt (.var 20) (.var 0)) := leLtTransCtx (andEL hMRes) (andEL (w7 (w6 (w5 hPRes))))
    have hBnd2 : Prov _ (.le (.add (.var 12) (.add (.var 2) (.num 4))) (.var 21)) :=
      leTransCtx (addLeAddL (.var 12) (addLeAddL (.var 2) (numLe (m := 4) (n := 8) (by omega))))
        (leTransCtx (w7 hS'8LeX1) (andEL (andER hMRes)))
    have hInst := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (w7 (lB hIH0)) (tbV 700 20 (by omega)) hLtT2
    simp (disch := omega) only [F, hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at hInst
    have e0 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))))))
      (tbV 701 1 (by omega))) hInst
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e0
    have e1 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))))))
      (tbV 702 2 (by omega))) e0
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e1
    have e2 := allE 702 (.var 10) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))))
      (tbV 703 10 (by omega))) e1
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e2
    have e3 := allE 703 (.var 11) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))))
      (tbV 704 11 (by omega))) e2
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e3
    have e4 := allE 704 (.var 12) _ (safe_of_boundIn_below (lo := 705) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))
      (tbV 705 12 (by omega))) e3
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e4
    have e5 := allE 705 (.var 21) _ (safe_of_boundIn_below (lo := 706) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))
      (tbV 706 21 (by omega))) e4
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e5
    have e6 := allE 706 (.var 13) _ (safe_of_boundIn_below (lo := 707) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))
      (tbV 707 13 (by omega))) e5
    simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e6
    have e7 := allE 707 (.var 14) _ (safe_of_boundIn_below (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _) (tbV8 14)) e6
    simp (disch := omega) only [hSubNH, Term.subst, ↓reduceIte, if_neg] at e7
    exact negE (impE (impE (impE (impE e7 (w7 (lB hVal'))) (w7 (w6 (w5 (w4 (w3 (w2 hSh'))))))) (w7 (w6 (w5 (w4 (w3 hApp')))))) hBnd2)
      (andER (andER hMRes))
  -- Rename low 1..8 -> 700..707
  have hSafeMid : ∀ {k w : Nat} {f : Form}, 700 ≤ w → w < 800 → (∀ z ∈ boundVars f, z < 9 ∨ 800 ≤ z) → SafeSubst k (.var w) f :=
    fun {_ w _} hw1 hw2 hbf => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; rcases hbf z hz with h | h <;> omega
  have hBAll : ∀ {x : Nat} {f : Form}, x < 9 → (∀ z ∈ boundVars f, z < 9 ∨ 800 ≤ z) → (∀ z ∈ boundVars (.all x f), z < 9 ∨ 800 ≤ z) :=
    fun hx hf z hz => by rcases List.mem_cons.mp hz with rfl | hm; exact Or.inl hx; exact hf z hm
  have hBNH : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8, ∀ z ∈ boundVars (nhBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8), z < 9 ∨ 800 ≤ z :=
    fun _ _ _ _ _ _ _ _ _ z hz => Or.inr (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ z hz).1
  refine allI 700 (hFr 700 (by omega)) (allI 701 (hFr 701 (by omega)) (allI 702 (hFr 702 (by omega))
    (allI 703 (hFr 703 (by omega)) (allI 704 (hFr 704 (by omega)) (allI 705 (hFr 705 (by omega))
      (allI 706 (hFr 706 (by omega)) (allI 707 (hFr 707 (by omega)) ?_)))))))
  have s1 := allE 1 (.var 700) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _))))))))) hLow
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s1
  have s2 := allE 2 (.var 701) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _)))))))) s1
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s2
  have s3 := allE 3 (.var 702) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _))))))) s2
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s3
  have s4 := allE 4 (.var 703) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _)))))) s3
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s4
  have s5 := allE 5 (.var 704) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _))))) s4
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s5
  have s6 := allE 6 (.var 705) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _)))) s5
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s6
  have s7 := allE 7 (.var 706) _ (hSafeMid (by omega) (by omega)
    (hBAll (by omega) (hBNH _ _ _ _ _ _ _ _ _))) s6
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at s7
  have s8 := allE 8 (.var 707) _ (safe_of_boundIn_below (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _) (tbV8 707)) s7
  simp (disch := omega) only [hSubNH, Term.subst, ↓reduceIte, if_neg] at s8
  exact s8

/-! ## 4. Hardy Bridge Theorem (`valid_root_tau_not_hardy`) -/

/-- Under `H_Hardy`, no valid root proof code at `nilL`, cut rank `0`, and arbitrary shift `s`
    can have ordinal `α < τ_k`. -/
theorem valid_root_tau_not_hardy_s_closed (O : BuchholzStepOracle) :
    Derives (.imp H_Hardy (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (.imp (Valid O.toBuchholzOracle (.var 0) (.var 1) nilL (.var 2) .zero (.var 3))
        (.imp (TauO (.var 4) (.var 5))
          (.neg (LtO (.var 2) (.var 5)))))))))))) := by
  refine impI (allI 0 (freshInCtx_cons (h_hardy_freeVars 0) (freshInCtx_nil _))
    (allI 1 (freshInCtx_cons (h_hardy_freeVars 1) (freshInCtx_nil _))
    (allI 2 (freshInCtx_cons (h_hardy_freeVars 2) (freshInCtx_nil _))
    (allI 3 (freshInCtx_cons (h_hardy_freeVars 3) (freshInCtx_nil _))
    (allI 4 (freshInCtx_cons (h_hardy_freeVars 4) (freshInCtx_nil _))
    (allI 5 (freshInCtx_cons (h_hardy_freeVars 5) (freshInCtx_nil _))
      (impI (impI (negI ?_)))))))))
  let Δ0 : List Form := [LtO (.var 2) (.var 5), TauO (.var 4) (.var 5),
    Valid O.toBuchholzOracle (.var 0) (.var 1) nilL (.var 2) .zero (.var 3), H_Hardy]
  have hCtx6 : CtxFreeBelow 6 Δ0 :=
    ctxFreeBelow_cons (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (tbV 6 2 (by omega)) (tbV 6 5 (by omega)) (termBelow_zero 6)))
    (ctxFreeBelow_cons (allFreeBelow_horn tauBody_valid (termBelow_pairT (tbV 6 4 (by omega)) (tbV 6 5 (by omega))))
    (ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O.toBuchholzOracle)
      (termBelow_validTuple (tbV 6 0 (by omega)) (tbV 6 1 (by omega)) (termBelow_zero 6) (tbV 6 2 (by omega)) (termBelow_zero 6) (tbV 6 3 (by omega))))
    (ctxFreeBelow_cons (fun z hz => absurd hz (h_hardy_freeVars z)) (ctxFreeBelow_nil 6))))
  have hBot : AllFreeBelow 6 Form.bot := fun _ h => nomatch h
  have hCN : Prov Δ0 (.and (IsCNF (.var 2)) (NormLeP (.var 0) (.var 2) (.var 3))) :=
    valid_isCNF_normLeP O.toBuchholzOracle (tbV8 0) (tbV8 1) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (tbV8 3)
      (weakHead (weakHead assumeHead))
  -- Unpack NormLeP (.var 0) (.var 2) (.var 3) -> ctx = 10, cap = 11
  refine exE2_low fb0 fb1 10 11 (andER hCN) (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _))
    (ctxFreeBelow_mono (N := 10) (by omega) hCtx6) (allFreeBelow_mono (by omega) hBot)
    (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 2) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
  simp (disch := omega) only [form_subst_and, Form.subst, Code.pairT_subst,
    normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)), Term.subst, Term.num, ↓reduceIte, if_neg]
  have hCtx12 : CtxFreeBelow 12 _ := ctxFreeBelow_cons
    (allFreeBelow_and (allFreeBelow_eq (tbV 12 0 (by omega)) (termBelow_pairT (tbV 12 10 (by omega)) (tbV 12 11 (by omega))))
      (allFreeBelow_horn normLeBody_valid (termBelow_pairT (tbV 12 2 (by omega))
        (termBelow_add (tbV 12 3 (by omega)) (termBelow_add (tbV 12 11 (by omega)) (termBelow_num 12 4))))))
    (ctxFreeBelow_mono (by omega) hCtx6)
  refine withHead1 fun hNP w1 => ?_
  have hRawα := isCNF_to_raw (tbV8 2) (w1 (andEL hCN))
  -- Set x := k + (s + (cap + 8))
  let xT : Term := .add (.var 4) (.add (.var 3) (.add (.var 11) (.num 8)))
  have hxTB12 : TermBelow 12 xT := termBelow_add (tbV 12 4 (by omega))
    (termBelow_add (tbV 12 3 (by omega)) (termBelow_add (tbV 12 11 (by omega)) (termBelow_num 12 8)))
  have hxTB8 : TermBelow 800 xT := termBelow_mono (by omega) hxTB12
  -- τ' = 12 (TauO (S (S (S xT))) τ')
  refine exE1_low hv0 12 (tauO_total (termBelow_succ (termBelow_succ (termBelow_succ hxTB8)))) (by omega) ⟨by omega, by omega⟩
    (tauO_boundIn _ _) hCtx12 (allFreeBelow_mono (by omega) hBot)
    (allFreeBelow_ex fun z hz => by
      rcases (pairT_vars (.succ (.succ (.succ xT))) (.var hv0) z).mp (hornDerivable_freeVars tauBody_valid _ z hz) with h | h
      · exact Or.inr (termBelow_succ (termBelow_succ (termBelow_succ hxTB12)) z h)
      · simp [Term.vars] at h; exact Or.inl h) fun hCtx13 => ?_
  simp (disch := omega) only [tauO_subst (x := hv0) (Or.inl (by omega)), xT, Term.subst, Term.num, ↓reduceIte, if_neg] at hCtx13 ⊢
  refine withHead1 fun hTau' w2 => ?_
  -- sa = 13 (Shift3O α sa)
  refine exE1_low hv0 13 (shift3O_total (tbV8 2) (w2 hRawα)) (by omega) ⟨by omega, by omega⟩
    (shift3O_boundIn _ _) hCtx13 (allFreeBelow_mono (by omega) hBot)
    (allFreeBelow_ex fun z hz => by
      rcases (pairT_vars (.var 2) (.var hv0) z).mp (hornDerivable_freeVars shift3Body_valid _ z hz) with h | h <;> simp [Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h) fun hCtx14 => ?_
  simp (disch := omega) only [shift3O_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx14 ⊢
  refine withHead1 fun hSh w3 => ?_
  have hRawSa := shift3O_isRawE0 (tbV8 2) (tbV8 13) (w3 (w2 hRawα)) hSh
  -- t = 14 (AppendO sa omega3O t)
  refine exE1_low hv0 14 (appendO_total (tbV8 13) (termBelow_omega3O 800) hRawSa) (by omega) ⟨by omega, by omega⟩
    (appendO_boundIn _ _ _) hCtx14 (allFreeBelow_mono (by omega) hBot)
    (allFreeBelow_ex fun z hz => by
      rcases (pair3T_vars (.var 13) omega3O (.var hv0) z).mp (hornDerivable_freeVars appendBody_valid _ z hz) with h | h | h <;>
        simp [omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO_vars, Term.vars] at h
      · exact Or.inr (by omega)
      · exact Or.inl h) fun hCtx15 => ?_
  simp (disch := omega) only [appendO_subst (x := hv0) (Or.inl (by omega)), omega3O, threeO, twoO, oneO, zeroO, omegaPowO, consO, consT, Code.pairT_subst, Term.subst, ↓reduceIte, if_neg] at hCtx15 ⊢
  refine withHead1 fun hApp w4 => ?_
  -- Instantiate H_Hardy at (xT, τ' = 12) -> T0 = 15 (HaltsIn τ' xT T0)
  have hHInst := h_hardy_inst hxTB8 (tbV8 12) (w4 (w3 (w2 (w1 (weakHead (weakHead (weakHead assumeHead))))))) (w4 (w3 hTau'))
  refine exE1_low hv0 15 hHInst (by omega) ⟨by omega, by omega⟩ (haltsIn_boundIn _ _ _)
    hCtx15 (allFreeBelow_mono (by omega) hBot)
    (allFreeBelow_ex fun z hz => by
      by_cases h0 : z = hv0; · exact Or.inl h0
      by_cases hlt : z < 15; · exact Or.inr hlt
      exact absurd hz (haltsIn_not_free (by simp [Term.vars]; omega) (termBelow_not_mem (termBelow_mono (by omega : 12 ≤ 15) hxTB12) (by omega)) (by simp [Term.vars]; omega))) fun hCtx16 => ?_
  simp (disch := omega) only [haltsIn_subst (x := hv0) (Or.inl (by omega)), xT, Term.subst, Term.num, ↓reduceIte, if_neg] at hCtx16 ⊢
  refine withHead1 fun hHalt0 w5 => ?_
  have l0 : ∀ {f}, Prov Δ0 f → Prov _ f := fun hx => w5 (w4 (w3 (w2 (w1 hx))))
  -- Show S (S (S xT)) = k + (s + (cap + 11)), hence LeO τ τ', LtO α τ', LtO t τ'
  have hAdd3Succ : ∀ {Δ' : List Form} (a b c d : Term),
      Prov Δ' (.eq (.add a (.add b (.add c (.succ d)))) (.succ (.add a (.add b (.add c d))))) :=
    fun a b c d => eqTrans (congrAddR a (addAddSucc b c d)) (addSucc a (.add b (.add c d)))
  have hS3xEq : ∀ {Δ'}, Prov Δ' (.eq (.succ (.succ (.succ xT))) (.add (.var 4) (.add (.var 3) (.add (.var 11) (.num 11))))) :=
    eqSymm (eqTrans (hAdd3Succ (.var 4) (.var 3) (.var 11) (.num 10))
      (congrSucc (eqTrans (hAdd3Succ (.var 4) (.var 3) (.var 11) (.num 9))
        (congrSucc (hAdd3Succ (.var 4) (.var 3) (.var 11) (.num 8))))))
  have hTau'Add := tauO_congr (termBelow_succ (termBelow_succ (termBelow_succ hxTB8))) (tbV8 12)
    (termBelow_add (tbV8 4) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 11)))) (tbV8 12)
    hS3xEq (eqRefl _) (w5 (w4 (w3 hTau')))
  have hLeTau := tauO_le_add (tbV8 4) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 11)))
    (tbV8 5) (tbV8 12) (l0 (weakHead assumeHead)) hTau'Add
  have hLtατ' := ltO_of_ltO_of_leO (tbV8 2) (tbV8 5) (tbV8 12) (l0 assumeHead) hLeTau
  have hLtTτ' := shift3O_tau_lt (tbV8 2) hxTB8 (tbV8 12) (tbV8 13) (tbV8 14)
    (w5 (w4 (w3 (w2 hRawα)))) (w5 (w4 (w3 hTau'))) hLtατ' (w5 (w4 hSh)) (w5 hApp)
  -- NormLeO t xT & IsCNF t & IsCNF τ'
  have hCNFSaT := shift3O_append_omega3_isCNF (tbV8 2) (tbV8 13) (tbV8 14) (l0 (andEL hCN)) (w5 (w4 hSh)) (w5 hApp)
  have hCNFτ' := tauO_isCNF (termBelow_succ (termBelow_succ (termBelow_succ hxTB8))) (tbV8 12) (w5 (w4 (w3 hTau')))
  have hNormSa := normLeO_shift3 (tbV8 2) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4))) (tbV8 13)
    (w5 (w4 (w3 (w2 hRawα)))) (andER (w5 (w4 (w3 (w2 hNP))))) (w5 (w4 hSh))
  have h3LeM : ∀ {Δ'}, Prov Δ' (.le (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.add (.var 3) (.add (.var 11) (.num 4))))))) :=
    succLtSucc (succLtSucc (succLtSucc (zeroLtSucc _)))
  have hNormT0 := normLeO_append_omega3 (tbV8 13)
    (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4)))))) (tbV8 14)
    (isCNF_to_raw (tbV8 13) (andEL hCNFSaT)) h3LeM hNormSa (w5 hApp)
  have hNormT8 := normLeO_congr (tbV8 14)
    (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_succ (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 4)))))))
    (tbV8 14) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 8)))
    (eqRefl _) (addSucc4Eq (.var 3) (.var 11)) hNormT0
  have hNormTX := normLeO_mono (tbV8 14) (termBelow_add (tbV8 3) (termBelow_add (tbV8 11) (termBelow_num 800 8))) hxTB8
    (isCNF_to_raw (tbV8 14) (andER hCNFSaT)) (rightLeAdd (.var 4) _) hNormT8
  -- haltsIn_mono -> T1 = 16, X1 = 17
  have hMono := haltsIn_mono (tbV8 12) (tbV8 14) hxTB8 (tbV8 15) hCNFτ' (andER hCNFSaT) (orIL hLtTτ') hNormTX hHalt0
  refine exE2_low hv0 hv1 16 17 hMono (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (haltsIn_boundIn _ _ _)))
    hCtx16 (allFreeBelow_mono (by omega) hBot)
    (allFreeBelow_ex fun z hz => by
      simp only [Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hz
      rcases hz.1 with (rfl | rfl) | (hx | hh)
      · exact Or.inl rfl
      · exact Or.inr (by omega)
      · rcases hx with hx | rfl
        · exact Or.inr (termBelow_mono (by omega) hxTB12 z hx)
        · exact absurd rfl hz.2
      · by_cases h0 : z = hv0; · exact Or.inl h0
        by_cases hlt : z < 16; · exact Or.inr hlt
        exact absurd hh (haltsIn_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) ?_
  simp (disch := omega) only [form_subst_and, subst_le, haltsIn_subst (x := hv0) (Or.inl (by omega)),
    haltsIn_subst (x := hv1) (Or.inl (by omega)), xT, Term.subst, Term.num, ↓reduceIte, if_neg]
  refine withHead1 fun hMRes w6 => ?_
  -- Instantiate no_haltsIn_valid_root_closed O at (T1=16, ctx=10, cap=11, h=1, α=2, s=3, X1=17, sa=13, t=14)
  have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
  have hSubNH : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 u,
      (nhBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8).subst z u =
        nhBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u)
          (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) :=
    fun hz _ _ _ _ _ _ _ _ _ _ => nhBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _
  have e0 := allE 0 (.var 16) _ (safe_of_boundIn_below (lo := 700) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))))))))
    (tbV 700 16 (by omega))) (ofDerives (Γ := []) (no_haltsIn_valid_root_closed O))
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e0
  have e1 := allE 700 (.var 10) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))))))
    (tbV 701 10 (by omega))) e0
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e1
  have e2 := allE 701 (.var 11) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))))))
    (tbV 702 11 (by omega))) e1
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e2
  have e3 := allE 702 (.var 1) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))))
    (tbV 703 1 (by omega))) e2
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e3
  have e4 := allE 703 (.var 2) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))))
    (tbV 704 2 (by omega))) e3
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e4
  have e5 := allE 704 (.var 3) _ (safe_of_boundIn_below (lo := 705) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))))
    (tbV 705 3 (by omega))) e4
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e5
  have e6 := allE 705 (.var 17) _ (safe_of_boundIn_below (lo := 706) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _))))
    (tbV 706 17 (by omega))) e5
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e6
  have e7 := allE 706 (.var 13) _ (safe_of_boundIn_below (lo := 707) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _)))
    (tbV 707 13 (by omega))) e6
  simp (disch := omega) only [hAllNe, hSubNH, Term.subst, ↓reduceIte, if_neg] at e7
  have e8 := allE 707 (.var 14) _ (safe_of_boundIn_below (nhBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _) (tbV8 14)) e7
  simp (disch := omega) only [hSubNH, Term.subst, ↓reduceIte, if_neg] at e8
  have hValP := valid_congr O.toBuchholzOracle (tbV8 0) (tbV8 1) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (tbV8 3)
    (termBelow_pairT (tbV8 10) (tbV8 11)) (tbV8 1) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (tbV8 3)
    (andEL (w6 (w5 (w4 (w3 (w2 hNP)))))) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _)
    (w6 (l0 (weakHead (weakHead assumeHead))))
  have hBnd1 : Prov _ (.le (.add (.var 3) (.add (.var 11) (.num 4))) (.var 17)) :=
    leTransCtx (addLeAddL (.var 3) (addLeAddL (.var 11) (numLe (m := 4) (n := 8) (by omega))))
      (leTransCtx (rightLeAdd (.var 4) _) (andEL (andER hMRes)))
  exact negE (impE (impE (impE (impE (ofDerives e8) hValP) (w6 (w5 (w4 hSh)))) (w6 (w5 hApp))) hBnd1) (andER (andER hMRes))

theorem valid_root_tau_not_hardy_s (O : BuchholzStepOracle) {Δ : List Form} {p h α s k τ : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hk : TermBelow 800 k) (hτ : TermBelow 800 τ)
    (hH : Prov Δ H_Hardy)
    (hV : Prov Δ (Valid O.toBuchholzOracle p h nilL α .zero s))
    (hT : Prov Δ (TauO k τ)) (hLt : Prov Δ (LtO α τ)) :
    Prov Δ .bot := by
  have hB : AllBoundIn 800 906 (.imp (Valid O.toBuchholzOracle (.var 0) (.var 1) nilL (.var 2) .zero (.var 3))
      (.imp (TauO (.var 4) (.var 5)) (.neg (LtO (.var 2) (.var 5))))) :=
    allBoundIn_imp (valid_boundIn O.toBuchholzOracle _ _ _ _ _ _)
      (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_neg (cmpO_boundIn _ _ _)))
  have hVLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 u,
      (Valid O.toBuchholzOracle a0 a1 a2 a3 a4 a5).subst z u =
        Valid O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) :=
    fun hz _ _ _ _ _ _ _ => valid_subst O.toBuchholzOracle (Or.inl (by omega)) _ _ _ _ _ _ _
  have hVHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 a3 a4 a5 u,
      (Valid O.toBuchholzOracle a0 a1 a2 a3 a4 a5).subst z u =
        Valid O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) :=
    fun hz _ _ _ _ _ _ _ => valid_subst O.toBuchholzOracle (Or.inr hz) _ _ _ _ _ _ _
  have hTLo : ∀ {z : Nat} (_ : z < 800) a0 a1 u, (TauO a0 a1).subst z u = TauO (a0.subst z u) (a1.subst z u) :=
    fun hz _ _ _ => tauO_subst (Or.inl (by omega)) _ _ _
  have hTHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 u, (TauO a0 a1).subst z u = TauO (a0.subst z u) (a1.subst z u) :=
    fun hz _ _ _ => tauO_subst (Or.inr hz) _ _ _
  have hCLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 u, (CmpO a0 a1 a2).subst z u = CmpO (a0.subst z u) (a1.subst z u) (a2.subst z u) :=
    fun hz _ _ _ _ => cmpO_subst (Or.inl (by omega)) _ _ _ _
  have hCHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 u, (CmpO a0 a1 a2).subst z u = CmpO (a0.subst z u) (a1.subst z u) (a2.subst z u) :=
    fun hz _ _ _ _ => cmpO_subst (Or.inr hz) _ _ _ _
  have hClose6 : Derives (.all 906 (.all 907 (.all 908 (.all 909 (.all 910 (.all 911
      (.imp H_Hardy (.imp (Valid O.toBuchholzOracle (.var 906) (.var 907) nilL (.var 908) .zero (.var 909))
        (.imp (TauO (.var 910) (.var 911)) (.neg (LtO (.var 908) (.var 911)))))))))))) := by
    refine allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _)
      (allI 909 (freshInCtx_nil _) (allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (impI ?_))))))
    refine withHead1 fun hHH _ => ?_
    have r0 := impE (ofDerives (valid_root_tau_not_hardy_s_closed O)) hHH
    have r1 := allE_hi (t := .var 906) r0 (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))))))
      (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, nilL, Term.subst, ↓reduceIte, if_neg] at r1
    have r2 := allE_hi (t := .var 907) r1 (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) hB)))))
      (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, Term.subst, ↓reduceIte, if_neg] at r2
    have r3 := allE_hi (t := .var 908) r2 (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))))
      (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, Term.subst, ↓reduceIte, if_neg] at r3
    have r4 := allE_hi (t := .var 909) r3 (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) hB)))
      (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, Term.subst, ↓reduceIte, if_neg] at r4
    have r5 := allE_hi (t := .var 910) r4 (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB))
      (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, Term.subst, ↓reduceIte, if_neg] at r5
    have r6 := allE_hi (t := .var 911) r5 (safe_of_boundIn_outside hB (fun z hz => by simp [Term.vars] at hz; omega))
    simp (disch := omega) only [Form.subst, hVLo, hTLo, hCLo, Term.subst, ↓reduceIte, if_neg] at r6
    exact r6
  have hImp6 : Derives (.imp H_Hardy (.all 906 (.all 907 (.all 908 (.all 909 (.all 910 (.all 911
      (.imp (Valid O.toBuchholzOracle (.var 906) (.var 907) nilL (.var 908) .zero (.var 909))
        (.imp (TauO (.var 910) (.var 911)) (.neg (LtO (.var 908) (.var 911)))))))))))) := by
    refine impI (allI 906 (freshInCtx_cons (h_hardy_freeVars 906) (freshInCtx_nil _))
      (allI 907 (freshInCtx_cons (h_hardy_freeVars 907) (freshInCtx_nil _))
      (allI 908 (freshInCtx_cons (h_hardy_freeVars 908) (freshInCtx_nil _))
      (allI 909 (freshInCtx_cons (h_hardy_freeVars 909) (freshInCtx_nil _))
      (allI 910 (freshInCtx_cons (h_hardy_freeVars 910) (freshInCtx_nil _))
      (allI 911 (freshInCtx_cons (h_hardy_freeVars 911) (freshInCtx_nil _)) ?_))))))
    exact impE (allE_self 911 _ (allE_self 910 _ (allE_self 909 _ (allE_self 908 _ (allE_self 907 _ (allE_self 906 _ (ofDerives hClose6))))))) assumeHead
  have q0 := impE (ofDerives (Γ := Δ) hImp6) hH
  have q1 := allE_hi (t := p) q0 (safe_of_boundIn_below (lo := 800) (hi := 912)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)))))) hp)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, nilL, Term.subst, ↓reduceIte, if_neg] at q1
  have q2 := allE_hi (t := h) q1 (safe_of_boundIn_below (lo := 800) (hi := 912)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) hB))))) hh)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp] at q2
  have q3 := allE_hi (t := α) q2 (safe_of_boundIn_below (lo := 800) (hi := 912)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)))) ha)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hh] at q3
  have q4 := allE_hi (t := s) q3 (safe_of_boundIn_below (lo := 800) (hi := 912)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_mono (by omega) (by omega) hB))) hs)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 ha] at q4
  have q5 := allE_hi (t := k) q4 (safe_of_boundIn_below (lo := 800) (hi := 912)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) hB)) hk)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 ha, tb_sub_800 hs] at q5
  have q6 := allE_hi (t := τ) q5 (safe_of_boundIn_below hB hτ)
  simp (disch := omega) only [Form.subst, hVHi, hTHi, hCHi, Term.subst, ↓reduceIte, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 ha, tb_sub_800 hs, tb_sub_800 hk] at q6
  exact negE (impE (impE q6 hV) hT) hLt

/-- Specialization of `valid_root_tau_not_hardy_s` to `s = 0`. -/
theorem valid_root_tau_not_hardy (O : BuchholzStepOracle) {Δ : List Form} {p h α k τ : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (ha : TermBelow 800 α) (hk : TermBelow 800 k) (hτ : TermBelow 800 τ)
    (hH : Prov Δ H_Hardy)
    (hV : Prov Δ (Valid O.toBuchholzOracle p h nilL α .zero .zero))
    (hT : Prov Δ (TauO k τ)) (hLt : Prov Δ (LtO α τ)) :
    Prov Δ .bot :=
  valid_root_tau_not_hardy_s O hp hh ha (termBelow_zero 800) hk hτ hH hV hT hLt

end PAKit.Buchholz

import PAKit.BuchholzEval1

/-!
# Buchholz Proof-Code Evaluator, Part 2 (`BuchholzEval`)

Builds on `PAKit.BuchholzEval1` to establish:
- `StepOrGround O p Γ α r s := .or (StepRes O p Γ α r s) (IsGround O p Γ α r s)`,
- `eval_step_closed` and `eval_step`: every valid proof code either performs one ordinal-decreasing
  step (`StepRes`, with `LtO α' α`, `s ≤ s'`, `StepBoundP p s s'`) or reduces to a ground proof
  (`IsGround`), proved by strong induction on proof-code size `h`,
- `evalRoot_empty_zero_rep`: at the empty sequent `nilL` and cut rank `0`, `IsGround` is
  contradictory, so `Valid O p h nilL α .zero s` unconditionally produces a single-step descent
  `StepRes O p nilL α .zero s`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 1. `StepOrGround` and `esBody` -/

/-- Outcome of one evaluation call: either a strictly smaller ordinal step (`StepRes`)
    or a ground proof (`IsGround`). -/
def StepOrGround (O : BuchholzOracle) (p Γ α r s : Term) : Form :=
  .or (StepRes O p Γ α r s) (IsGround O p Γ α r s)

theorem stepOrGround_boundIn (O : BuchholzOracle) (p Γ α r s : Term) :
    AllBoundIn 800 906 (StepOrGround O p Γ α r s) :=
  allBoundIn_or (stepRes_boundIn O _ _ _ _ _) (isGround_boundIn O _ _ _ _ _)

theorem stepOrGround_subst (O : BuchholzOracle) {z : Nat} (hz : z < 800 ∨ 906 ≤ z) (p Γ α r s u : Term) :
    (StepOrGround O p Γ α r s).subst z u =
      StepOrGround O (p.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  simp only [StepOrGround, form_subst_or, stepRes_subst O (by omega) (by omega) (by omega) (hz.imp (by omega) id),
    isGround_subst O hz]

theorem allFreeBelow_stepOrGround (O : BuchholzOracle) {N : Nat} {p Γ α r s : Term}
    (hp : TermBelow N p) (hG : TermBelow N Γ) (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s) :
    AllFreeBelow N (StepOrGround O p Γ α r s) :=
  allFreeBelow_or (allFreeBelow_stepRes O hp hG ha hr hs) (allFreeBelow_isGround O hp hG ha hr hs)

private def esBody (O : BuchholzOracle) (h p Γ α r s : Term) : Form :=
  .imp (Valid O p h Γ α r s) (StepOrGround O p Γ α r s)

private theorem esBody_boundIn (O : BuchholzOracle) (h p Γ α r s : Term) :
    AllBoundIn 800 906 (esBody O h p Γ α r s) :=
  allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (stepOrGround_boundIn O _ _ _ _ _)

private theorem esBody_subst (O : BuchholzOracle) {z : Nat} (hz : z < 800 ∨ 906 ≤ z)
    (h p Γ α r s u : Term) :
    (esBody O h p Γ α r s).subst z u =
      esBody O (h.subst z u) (p.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  simp only [esBody, Form.subst, valid_subst O (hz.imp (by omega) id), stepOrGround_subst O hz]

private theorem tbV (N x : Nat) (h : x < N) : TermBelow N (.var x) := termBelow_var h

private theorem withHead1 {A Q : Form} {Δ : List Form}
    (k : Prov (A :: Δ) A → (∀ {f}, Prov Δ f → Prov (A :: Δ) f) → Prov (A :: Δ) Q) :
    Prov (A :: Δ) Q :=
  k assumeHead (fun hx => weakHead hx)

private theorem withHead2 {A B Q : Form} {Δ : List Form}
    (k : Prov (A :: B :: Δ) A → Prov (A :: B :: Δ) B → (∀ {f}, Prov Δ f → Prov (A :: B :: Δ) f) → Prov (A :: B :: Δ) Q) :
    Prov (A :: B :: Δ) Q :=
  k assumeHead (weakHead assumeHead) (fun hx => weakHead (weakHead hx))

private theorem withHead3 {A B C Q : Form} {Δ : List Form}
    (k : Prov (A :: B :: C :: Δ) A → Prov (A :: B :: C :: Δ) B → Prov (A :: B :: C :: Δ) C →
        (∀ {f}, Prov Δ f → Prov (A :: B :: C :: Δ) f) → Prov (A :: B :: C :: Δ) Q) :
    Prov (A :: B :: C :: Δ) Q :=
  k assumeHead (weakHead assumeHead) (weakHead (weakHead assumeHead)) (fun hx => weakHead (weakHead (weakHead hx)))

/-! ## 2. Wrapper Branches of `eval_step` -/

/-- Branch 8 (`pInvAndL`): evaluate premise `d` on `andF A B :: Γ`. -/
private theorem es_invAndL (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 21 Δ)
    (hRec : Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (consL (andF (.var 15) (.var 16)) (.var 2)) (.var 3) (.var 4) (.var 5)))
    (hmemA : Prov Δ (MemL (.var 15) (.var 2)))
    (hokAB : Prov Δ (FormOk nilL (andF (.var 15) (.var 16)))) :
    Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 21 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepOrGround O.toBuchholzOracle (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))
  refine orE hRec ?_ ?_
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_stepRes O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine stepRes_elim O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead ?_
    intro Δ' _ l hv' hlt hle hsb
    exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 25)))
      (tbV8 2) (tbV8 3) (tbV8 26) (tbV8 4) (tbV8 5) (tbV8 27)
      (valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 25) (tbV8 2) (tbV8 26) (tbV8 4) (tbV8 27)
        (l (weakHead hmemA)) (l (weakHead hokAB)) hv') hlt hle hsb)
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_isGround O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine isGround_cases O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- GTrue
      intro Δ' _ _ hcnf hnorm hm
      have hmG := orE (memL_cons_inv (termBelow_trueF 800) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      exact orIR (isGround_true O.toBuchholzOracle hcnf hnorm hmG)
    · -- GOr1
      intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 15) (tbV8 25) (tbV8 2) (l (weakHead hmemA))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · -- GOr2
      intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 15) (tbV8 26) (tbV8 2) (l (weakHead hmemA))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · -- GAnd (principal vs side!)
      intro Δ' _ l hcnf hnorm hm hok hlt1 hlt2 hp1 hp2
      refine orE (memL_cons_inv (termBelow_andF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm) ?_ ?_
      · -- Principal: andF 25 26 = andF 15 16 → drop to α1 = .var 29
        refine withHead1 fun hEq hW => ?_
        have eA := pair_injL (tag_inj hEq)
        have hV1a := valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
          (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 15) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
          (eqRefl _) (eqRefl _) (cons_congr eA (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (hW hp1)
        have hAbs := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 15) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
          (subL_cons_head (tbV8 15) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) (hW (l (weakHead hmemA)))) hV1a
        have hInv := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
          (tbV8 2) (tbV8 29) (tbV8 4) (tbV8 5) (hW (l (weakHead hmemA))) (hW (l (weakHead hokAB))) hAbs
        exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27)))
          (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 4) (tbV8 5) (tbV8 5) hInv (hW hlt1) (leRefl _)
          (stepBoundP_refl_of_normLeP (tbV8 1) (tbV8 3) (tbV8 5) (hW hnorm)))
      · -- Side: andF 25 26 ∈ Γ
        refine withHead1 fun hmG hW => ?_
        have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
          (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (hW hp1)
        have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
          (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
          (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (hW hp2)
        have hW1 := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
          (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
          (memL_tail (tbV8 15) (tbV8 25) (tbV8 2) (hW (l (weakHead hmemA)))) (hW (l (weakHead hokAB))) hSw1
        have hW2 := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
          (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
          (memL_tail (tbV8 15) (tbV8 26) (tbV8 2) (hW (l (weakHead hmemA)))) (hW (l (weakHead hokAB))) hSw2
        exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
          (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27)))
          (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
          (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5)
          (hW hcnf) (hW hnorm) hmG (hW hok) (hW hlt1) (hW hlt2) hW1 hW2)
    · -- GEx
      intro Δ' _ l hcnf hnorm hm hok hwb hinst hadd hv
      have hmG := orE (memL_cons_inv (termBelow_exF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 30) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 30) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 30) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
        (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 15) (tbV8 30) (tbV8 2) (l (weakHead hmemA))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (tbV8 27)
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hmG hok hwb hinst hadd hW)
    · -- GCut
      intro Δ' _ l hcnf hnorm hok hneg hrk hlt1 hlt2 hp1 hp2
      have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hp1
      have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hp2
      have hW1 := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 15) (tbV8 25) (tbV8 2) (l (weakHead hmemA))) (l (weakHead hokAB)) hSw1
      have hW2 := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 15) (tbV8 26) (tbV8 2) (l (weakHead hmemA))) (l (weakHead hokAB)) hSw2
      exact orIR (isGround_cut O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27)))
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hok hneg hrk hlt1 hlt2 hW1 hW2)
    · -- GAll
      intro Δ' _ l hv hm hia
      have hmG := orE (memL_cons_inv (termBelow_allF (tbV8 26) (tbV8 27)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hW := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 25) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
        (l (weakHead hmemA)) (l (weakHead hokAB)) hv
      exact orIR (isGround_all O.toBuchholzOracle (tbV8 1)
        (termBelow_tagT 8 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 25)))
        (tbV8 26) (tbV8 27) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hW hmG
        (isAll_invAndL (tbV8 15) (tbV8 16) (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) hia))

/-- Branch 9 (`pInvAndR`): mirror of `es_invAndL` on `B`. -/
private theorem es_invAndR (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 21 Δ)
    (hRec : Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (consL (andF (.var 15) (.var 16)) (.var 2)) (.var 3) (.var 4) (.var 5)))
    (hmemB : Prov Δ (MemL (.var 16) (.var 2)))
    (hokAB : Prov Δ (FormOk nilL (andF (.var 15) (.var 16)))) :
    Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 21 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepOrGround O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine orE hRec ?_ ?_
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_stepRes O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine stepRes_elim O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead ?_
    intro Δ' _ l hv' hlt hle hsb
    exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 25)))
      (tbV8 2) (tbV8 3) (tbV8 26) (tbV8 4) (tbV8 5) (tbV8 27)
      (valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 25) (tbV8 2) (tbV8 26) (tbV8 4) (tbV8 27)
        (l (weakHead hmemB)) (l (weakHead hokAB)) hv') hlt hle hsb)
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_isGround O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine isGround_cases O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_andF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro Δ' _ _ hcnf hnorm hm
      have hmG := orE (memL_cons_inv (termBelow_trueF 800) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      exact orIR (isGround_true O.toBuchholzOracle hcnf hnorm hmG)
    · intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 16) (tbV8 25) (tbV8 2) (l (weakHead hmemB))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 16) (tbV8 26) (tbV8 2) (l (weakHead hmemB))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · intro Δ' _ l hcnf hnorm hm hok hlt1 hlt2 hp1 hp2
      refine orE (memL_cons_inv (termBelow_andF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm) ?_ ?_
      · -- Principal: andF 25 26 = andF 15 16 → drop to α2 = .var 30
        refine withHead1 fun hEq hW => ?_
        have eB := pair_injR (tag_inj hEq)
        have hV2b := valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 28)
          (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2))) (tbV8 30) (tbV8 4) (tbV8 5)
          (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 16) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2))) (tbV8 30) (tbV8 4) (tbV8 5)
          (eqRefl _) (eqRefl _) (cons_congr eB (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (hW hp2)
        have hAbs := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
          (termBelow_consL (tbV8 16) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
          (subL_cons_head (tbV8 16) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) (hW (l (weakHead hmemB)))) hV2b
        have hInv := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
          (tbV8 2) (tbV8 30) (tbV8 4) (tbV8 5) (hW (l (weakHead hmemB))) (hW (l (weakHead hokAB))) hAbs
        exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
          (tbV8 2) (tbV8 3) (tbV8 30) (tbV8 4) (tbV8 5) (tbV8 5) hInv (hW hlt2) (leRefl _)
          (stepBoundP_refl_of_normLeP (tbV8 1) (tbV8 3) (tbV8 5) (hW hnorm)))
      · refine withHead1 fun hmG hW => ?_
        have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
          (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (hW hp1)
        have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
          (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
          (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) (hW hp2)
        have hW1 := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
          (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
          (memL_tail (tbV8 16) (tbV8 25) (tbV8 2) (hW (l (weakHead hmemB)))) (hW (l (weakHead hokAB))) hSw1
        have hW2 := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
          (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
          (memL_tail (tbV8 16) (tbV8 26) (tbV8 2) (hW (l (weakHead hmemB)))) (hW (l (weakHead hokAB))) hSw2
        exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
          (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27)))
          (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
          (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5)
          (hW hcnf) (hW hnorm) hmG (hW hok) (hW hlt1) (hW hlt2) hW1 hW2)
    · intro Δ' _ l hcnf hnorm hm hok hwb hinst hadd hv
      have hmG := orE (memL_cons_inv (termBelow_exF (tbV8 25) (tbV8 26)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 30) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 30) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 30) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
        (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 16) (tbV8 30) (tbV8 2) (l (weakHead hmemB))) (l (weakHead hokAB)) hSw
      exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (tbV8 27)
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hmG hok hwb hinst hadd hW)
    · intro Δ' _ l hcnf hnorm hok hneg hrk hlt1 hlt2 hp1 hp2
      have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hp1
      have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_andF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2)) hp2
      have hW1 := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 16) (tbV8 25) (tbV8 2) (l (weakHead hmemB))) (l (weakHead hokAB)) hSw1
      have hW2 := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 28)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
        (memL_tail (tbV8 16) (tbV8 26) (tbV8 2) (l (weakHead hmemB))) (l (weakHead hokAB)) hSw2
      exact orIR (isGround_cut O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 27)))
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hok hneg hrk hlt1 hlt2 hW1 hW2)
    · intro Δ' _ l hv hm hia
      have hmG := orE (memL_cons_inv (termBelow_allF (tbV8 26) (tbV8 27)) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hW := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 25) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
        (l (weakHead hmemB)) (l (weakHead hokAB)) hv
      exact orIR (isGround_all O.toBuchholzOracle (tbV8 1)
        (termBelow_tagT 9 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 25)))
        (tbV8 26) (tbV8 27) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hW hmG
        (isAll_invAndR (tbV8 15) (tbV8 16) (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) hia))

/-- Branch 10 (`pAppAll`): evaluate premise `d` on `allF x a :: Γ`; principal `GAll` invokes `applyAll`. -/
private theorem es_appAll (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 21 Δ)
    (hRec : Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (consL (allF (.var 15) (.var 16)) (.var 2)) (.var 3) (.var 4) (.var 5)))
    (hwb : Prov Δ (WithinBoundP (.var 1) (.var 5) (.var 17)))
    (hinst : Prov Δ (InstF (.var 15) (.var 17) (.var 16) (.var 19)))
    (hmemAn : Prov Δ (MemL (.var 19) (.var 2)))
    (hokAll : Prov Δ (FormOk nilL (allF (.var 15) (.var 16)))) :
    Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 21 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepOrGround O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine orE hRec ?_ ?_
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_stepRes O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_allF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine stepRes_elim O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_allF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead ?_
    intro Δ' _ l hv' hlt hle hsb
    exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 25)))
      (tbV8 2) (tbV8 3) (tbV8 26) (tbV8 4) (tbV8 5) (tbV8 27)
      (valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 25) (tbV8 19)
        (tbV8 2) (tbV8 26) (tbV8 4) (tbV8 27)
        (withinBoundP_mono_s (tbV8 1) (tbV8 5) (tbV8 27) (tbV8 17) hle (l (weakHead hwb)))
        (l (weakHead hinst)) (l (weakHead hmemAn)) (l (weakHead hokAll)) hv') hlt hle hsb)
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_isGround O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (termBelow_allF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
        (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine isGround_cases O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (termBelow_allF (tbV 21 15 (by omega)) (tbV 21 16 (by omega))) (tbV 21 2 (by omega)))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro Δ' _ _ hcnf hnorm hm
      have hmG := orE (memL_cons_inv (termBelow_trueF 800) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      exact orIR (isGround_true O.toBuchholzOracle hcnf hnorm hmG)
    · intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27) (tbV8 19)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 25) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw
      exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · intro Δ' _ l hcnf hnorm hm hok hadd hv
      have hmG := orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 28) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27) (tbV8 19)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 26) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw
      exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27))) (tbV8 2) (tbV8 3) (tbV8 28) (tbV8 4) (tbV8 5)
        hcnf hnorm hmG hok hadd hW)
    · intro Δ' _ l hcnf hnorm hm hok hlt1 hlt2 hp1 hp2
      have hmG := orE (memL_cons_inv (termBelow_andF (tbV8 25) (tbV8 26)) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hp1
      have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hp2
      have hW1 := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27) (tbV8 19)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 25) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw1
      have hW2 := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28) (tbV8 19)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 26) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw2
      exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27)))
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hmG hok hlt1 hlt2 hW1 hW2)
    · intro Δ' _ l hcnf hnorm hm hok hwb2 hinst2 hadd hv
      have hmG := orE (memL_cons_inv (termBelow_exF (tbV8 25) (tbV8 26)) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) hm)
        (tag_contra (by omega) assumeHead) assumeHead
      have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 30) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 30) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 30) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hv
      have hW := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28) (tbV8 19)
        (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 30) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw
      exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (tbV8 27)
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hmG hok hwb2 hinst2 hadd hW)
    · intro Δ' _ l hcnf hnorm hok hneg hrk hlt1 hlt2 hp1 hp2
      have hSw1 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 25) (tbV8 2)))
        (tbV8 29) (tbV8 4) (tbV8 5) (subL_swap (tbV8 25) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hp1
      have hSw2 := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
        (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (termBelow_consL (tbV8 26) (tbV8 2)))
        (tbV8 30) (tbV8 4) (tbV8 5) (subL_swap (tbV8 26) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) hp2
      have hW1 := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27) (tbV8 19)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 25) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw1
      have hW2 := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28) (tbV8 19)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5)
        (l (weakHead hwb)) (l (weakHead hinst)) (memL_tail (tbV8 19) (tbV8 26) (tbV8 2) (l (weakHead hmemAn))) (l (weakHead hokAll)) hSw2
      exact orIR (isGround_cut O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 27)))
        (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 28)))
        (tbV8 2) (tbV8 3) (tbV8 29) (tbV8 30) (tbV8 4) (tbV8 5) hcnf hnorm hok hneg hrk hlt1 hlt2 hW1 hW2)
    · -- GAll: principal (`= allF 15 16` → `applyAll`) vs side (`≠ allF 15 16`)
      intro Δ' hC' l hv hm hia
      refine orE (em (.eq (allF (.var 26) (.var 27)) (allF (.var 15) (.var 16)))) ?_ ?_
      · refine withHead1 fun hEq hW => ?_
        have hIA' := isAll_congr (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) (tbV8 25) (termBelow_allF (tbV8 15) (tbV8 16))
          (eqRefl _) hEq (hW hia)
        have hApp := applyAll O (tbV8 25) (tbV8 1) (tbV8 15) (tbV8 16)
          (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) (tbV8 3) (tbV8 4) (tbV8 5) (tbV8 17) (tbV8 19)
          (hW hv) hIA' (hW (l (weakHead hwb))) (hW (l (weakHead hinst)))
        have hC2 : CtxFreeBelow 31 _ := ctxFreeBelow_cons
          (allFreeBelow_eq (termBelow_allF (tbV 31 26 (by omega)) (tbV 31 27 (by omega)))
            (termBelow_allF (tbV 31 15 (by omega)) (tbV 31 16 (by omega)))) hC'
        refine stepRes_elim O.toBuchholzOracle 32 (by omega) (by omega) (tbV 31 1 (by omega))
          (termBelow_consL (tbV 31 19 (by omega)) (termBelow_consL (termBelow_allF (tbV 31 15 (by omega)) (tbV 31 16 (by omega))) (tbV 31 2 (by omega))))
          (tbV 31 3 (by omega)) (tbV 31 4 (by omega)) (tbV 31 5 (by omega)) hC2 (allFreeBelow_mono (by omega) hQ) hApp ?_
        intro Δ'' _ l2 hv'' hlt hle hsb
        have hAbs := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 32)
          (termBelow_consL (tbV8 19) (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)))
          (termBelow_consL (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2)) (tbV8 33) (tbV8 4) (tbV8 34)
          (subL_cons_head (tbV8 19) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) (l2 (hW (l (weakHead hmemAn))))) hv''
        have hW2 := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 32) (tbV8 19)
          (tbV8 2) (tbV8 33) (tbV8 4) (tbV8 34)
          (withinBoundP_mono_s (tbV8 1) (tbV8 5) (tbV8 34) (tbV8 17) hle (l2 (hW (l (weakHead hwb)))))
          (l2 (hW (l (weakHead hinst)))) (l2 (hW (l (weakHead hmemAn)))) (l2 (hW (l (weakHead hokAll)))) hAbs
        exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1)
          (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 32)))
          (tbV8 2) (tbV8 3) (tbV8 33) (tbV8 4) (tbV8 5) (tbV8 34) hW2 hlt hle hsb)
      · refine withHead1 fun hNe hW => ?_
        have hmG := orE (memL_cons_inv (termBelow_allF (tbV8 26) (tbV8 27)) (termBelow_allF (tbV8 15) (tbV8 16)) (tbV8 2) (hW hm))
          (botE (negE (weakHead hNe) assumeHead)) assumeHead
        have hAppV := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 25) (tbV8 19)
          (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hwb))) (hW (l (weakHead hinst))) (hW (l (weakHead hmemAn))) (hW (l (weakHead hokAll))) (hW hv)
        exact orIR (isGround_all O.toBuchholzOracle (tbV8 1)
          (termBelow_tagT 10 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 25)))
          (tbV8 26) (tbV8 27) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hAppV hmG
          (isAll_appAll (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) hNe (hW hia)))

/-- Principal `pRed` reduction when `d2` is `GOr1` on `nC = orF A B`. -/
private theorem es_red_or1_princ (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 32 Δ)
    (eα : Prov Δ (.eq (.var 3) (consO (.var 15) (.var 12))))
    (hcnfμ : Prov Δ (IsCNF (.var 15))) (hnormμ : Prov Δ (NormLeP (.var 1) (.var 15) (.var 5)))
    (hpos : Prov Δ (IsPosF (.var 16))) (hokC : Prov Δ (FormOk nilL (.var 16)))
    (hnegC : Prov Δ (NegF (.var 16) (.var 17))) (hrkC : Prov Δ (RankLe (.var 16) (.var 4)))
    (hle1 : Prov Δ (LeO (.var 20) (omegaPowO (.var 15)))) (hle2 : Prov Δ (LeO (.var 12) (omegaPowO (.var 15))))
    (hp1 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 18) (consL (.var 16) (.var 2)) (.var 20) (.var 4) (.var 5)))
    (hAdd1 : Prov Δ (AddOneLt (.var 28) (.var 12)))
    (hPrem : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 27) (consL (.var 25) (consL (.var 17) (.var 2))) (.var 28) (.var 4) (.var 5)))
    (hEq : Prov Δ (.eq (orF (.var 25) (.var 26)) (.var 17))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 32 (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  have hNegOr := negF_congr (tbV8 16) (tbV8 17) (tbV8 16) (termBelow_orF (tbV8 25) (tbV8 26)) (eqRefl _) (eqSymm hEq) hnegC
  have hInv := isPosF_neg_or_inv (tbV8 16) (tbV8 25) (tbV8 26) hokC hpos hNegOr
  refine exE2_low fb0 fb1 40 41 hInv (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))
    (ctxFreeBelow_mono (N := 40) (by omega) hCtx) (allFreeBelow_mono (by omega) hQ)
    (allFreeBelow_ex fun z hz => by
      simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
      rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
      · exact Or.inr (by omega)
      · exact Or.inl rfl
      · exact absurd rfl hz.2
      · rcases (pairT_vars (.var fb0) (.var 25) z).mp (hornDerivable_freeVars negFBody_valid _ z h1) with h | h <;> simp [Term.vars] at h
        · subst h; exact Or.inl rfl
        · subst h; exact Or.inr (by omega)
      · rcases (pairT_vars (.var fb1) (.var 26) z).mp (hornDerivable_freeVars negFBody_valid _ z h2) with h | h <;> simp [Term.vars] at h
        · subst h; exact absurd rfl hz.2
        · subst h; exact Or.inr (by omega)) ?_
  simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
  have hCtx42 : CtxFreeBelow 42 _ := ctxFreeBelow_cons
    (allFreeBelow_and (allFreeBelow_eq (tbV 42 16 (by omega)) (termBelow_andF (tbV 42 40 (by omega)) (tbV 42 41 (by omega))))
      (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (tbV 42 40 (by omega)) (tbV 42 25 (by omega))))
        (allFreeBelow_horn negFBody_valid (termBelow_pairT (tbV 42 41 (by omega)) (tbV 42 26 (by omega))))))
    (ctxFreeBelow_mono (by omega) hCtx)
  refine exE1_low fb0 42 (weakHead hAdd1) (by omega) ⟨by omega, by omega⟩
    (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _)) hCtx42 (allFreeBelow_mono (by omega) hQ)
    (fun z hz => by rcases addOneLt_freeVars (.var 28) (.var 12) z hz with h | h <;> simp [Term.vars] at h <;> omega) fun _ => ?_
  simp (disch := omega) only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)),
    consO_subst, Term.subst, ↓reduceIte, if_neg]
  refine withHead2 fun hA hInv2 hW => ?_
  have hAddO := andEL hA; have hLtβ := andER hA
  have hCnfNorm := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 27)
    (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hPrem)
  have hcnfβ0 := andEL hCnfNorm; have hnormβ0 := andER hCnfNorm
  have hrβ0 := isCNF_to_raw (tbV8 28) hcnfβ0
  have hrμ := isCNF_to_raw (tbV8 15) (hW hcnfμ)
  have hcnfβ0' := addO_isCNF (tbV8 28) (termBelow_oneO 800) (tbV8 42) hcnfβ0 isCNF_one hAddO
  have hnormβ0' := normLeP_addOne (tbV8 1) (tbV8 28) (tbV8 42) (tbV8 5) hrβ0 hnormβ0 hAddO
  have hleβ0' : Prov _ (LeO (.var 42) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 42) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hLtβ (hW hle2))
  have hcnfNew := isCNF_cons_of_le_omegaPow (tbV8 15) (tbV8 42) (hW hcnfμ) hcnfβ0' hleβ0'
  have hLeS := hW (leOfLt (ltSuccSelf (.var 5)))
  have hnormμ' := normLeP_mono_s (tbV8 1) (tbV8 15) (tbV8 5) (termBelow_succ (tbV8 5)) hrμ hLeS (hW hnormμ)
  have hnormNew := normLeP_consO_of_le (tbV8 1) (tbV8 15) (tbV8 42) (termBelow_succ (tbV8 5))
    hrμ (isCNF_to_raw (tbV8 42) hcnfβ0') hleβ0' hnormμ' hnormβ0'
  have hLtβ0β0' := ltO_addOneO (tbV8 28) (tbV8 42) hrβ0 hAddO
  have hLt0β0' := ltO_of_leO_of_ltO (termBelow_zeroO 800) (tbV8 28) (tbV8 42) (zeroO_leO (tbV8 28) hrβ0) hLtβ0β0'
  have hLt1 := ltO_of_leO_of_ltO (tbV8 20) (termBelow_omegaPowO (tbV8 15)) (termBelow_consO (tbV8 15) (tbV8 42))
    (hW hle1) (ltO_cons_intro_tail (tbV8 15) (termBelow_zeroO 800) (tbV8 42) hrμ hLt0β0')
  have hLt2 := ltO_cons_intro_tail (tbV8 15) (tbV8 28) (tbV8 42) hrμ hLtβ0β0'
  have hleβ0 : Prov _ (LeO (.var 28) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 28) (tbV8 42) (termBelow_omegaPowO (tbV8 15)) hLtβ0β0' hleβ0')
  have eC : Prov _ (.eq (.var 16) (andF (.var 40) (.var 41))) := andEL hInv2
  have hneg1 : Prov _ (NegF (.var 40) (.var 25)) := andEL (andER hInv2)
  have hokAnd := formOk_congr (termBelow_zero 800) (tbV8 16) (termBelow_zero 800) (termBelow_andF (tbV8 40) (tbV8 41)) (eqRefl _) eC (hW hokC)
  have hokC1 := andEL (formOk_nil_bin_inv 6 (Or.inl rfl) (tbV8 40) (tbV8 41) hokAnd)
  have hrkC1 := andEL (rankLe_and_to_lt (tbV8 40) (tbV8 41) (tbV8 4) hokAnd
    (rankLe_congr (tbV8 16) (tbV8 4) (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 4) eC (eqRefl _) (hW hrkC)))
  have hp1L := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (termBelow_consL (tbV8 40) (tbV8 2)))
    (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18)
      (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2))
      (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (termBelow_consL (tbV8 40) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2) (termBelow_consL (tbV8 40) (tbV8 2))
        (subL_cons_right (tbV8 40) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2))))
      (valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (tbV8 1) (tbV8 18) (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (eqRefl _) (eqRefl _) (cons_congr eC (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (hW hp1)))
  have hLeft := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 40) (tbV8 41) (tbV8 18)
    (termBelow_consL (tbV8 40) (tbV8 2)) (tbV8 20) (tbV8 4) (termBelow_succ (tbV8 5))
    (memL_head (tbV8 40) (tbV8 2)) hokAnd hp1L
  have hp1R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
      (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 25) (tbV8 2))
        (subL_cons_right (tbV8 25) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW hp1))
  have hp0R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 27)
    (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
      (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2)))
      (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5)
      (subL_swap (tbV8 25) (tbV8 17) (tbV8 2)) (hW hPrem))
  have hRight := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
    (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 20) (tbV8 28) (tbV8 4) (termBelow_succ (tbV8 5))
    (hW hcnfμ) hnormμ' (hW hpos) (hW hokC) (hW hnegC) (hW hrkC) (hW hle1) hleβ0 hp1R hp0R
  have hCut := valid_cut O.toBuchholzOracle (tbV8 1) (tbV8 40) (tbV8 25)
    (termBelow_tagT 8 (termBelow_pair3T (tbV8 40) (tbV8 41) (tbV8 18)))
    (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
    (tbV8 2) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 20) (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 4) (termBelow_succ (tbV8 5))
    hcnfNew hnormNew hokC1 hneg1 hrkC1 hLt1 hLt2 hLeft hRight
  have hLtFin := ltO_congr (termBelow_consO (tbV8 15) (tbV8 42)) (termBelow_consO (tbV8 15) (tbV8 12))
    (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 3) (eqRefl _) (eqSymm (hW eα))
    (ltO_cons_intro_tail (tbV8 15) (tbV8 42) (tbV8 12) hrμ hLtβ)
  exact stepRes_intro O.toBuchholzOracle (tbV8 1)
    (termBelow_tagT 5 (termBelow_pair3T (tbV8 40)
      (termBelow_tagT 8 (termBelow_pair3T (tbV8 40) (tbV8 41) (tbV8 18)))
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))))
    (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5))
    hCut hLtFin hLeS (stepBoundP_succ_of_normLeP (tbV8 1) (tbV8 15) (tbV8 5) (hW hnormμ))

/-- Principal `pRed` reduction when `d2` is `GOr2` on `nC = orF A B`. -/
private theorem es_red_or2_princ (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 32 Δ)
    (eα : Prov Δ (.eq (.var 3) (consO (.var 15) (.var 12))))
    (hcnfμ : Prov Δ (IsCNF (.var 15))) (hnormμ : Prov Δ (NormLeP (.var 1) (.var 15) (.var 5)))
    (hpos : Prov Δ (IsPosF (.var 16))) (hokC : Prov Δ (FormOk nilL (.var 16)))
    (hnegC : Prov Δ (NegF (.var 16) (.var 17))) (hrkC : Prov Δ (RankLe (.var 16) (.var 4)))
    (hle1 : Prov Δ (LeO (.var 20) (omegaPowO (.var 15)))) (hle2 : Prov Δ (LeO (.var 12) (omegaPowO (.var 15))))
    (hp1 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 18) (consL (.var 16) (.var 2)) (.var 20) (.var 4) (.var 5)))
    (hAdd1 : Prov Δ (AddOneLt (.var 28) (.var 12)))
    (hPrem : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 27) (consL (.var 26) (consL (.var 17) (.var 2))) (.var 28) (.var 4) (.var 5)))
    (hEq : Prov Δ (.eq (orF (.var 25) (.var 26)) (.var 17))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 32 (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  have hNegOr := negF_congr (tbV8 16) (tbV8 17) (tbV8 16) (termBelow_orF (tbV8 25) (tbV8 26)) (eqRefl _) (eqSymm hEq) hnegC
  have hInv := isPosF_neg_or_inv (tbV8 16) (tbV8 25) (tbV8 26) hokC hpos hNegOr
  refine exE2_low fb0 fb1 40 41 hInv (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))
    (ctxFreeBelow_mono (N := 40) (by omega) hCtx) (allFreeBelow_mono (by omega) hQ)
    (allFreeBelow_ex fun z hz => by
      simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
      rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
      · exact Or.inr (by omega)
      · exact Or.inl rfl
      · exact absurd rfl hz.2
      · rcases (pairT_vars (.var fb0) (.var 25) z).mp (hornDerivable_freeVars negFBody_valid _ z h1) with h | h <;> simp [Term.vars] at h
        · subst h; exact Or.inl rfl
        · subst h; exact Or.inr (by omega)
      · rcases (pairT_vars (.var fb1) (.var 26) z).mp (hornDerivable_freeVars negFBody_valid _ z h2) with h | h <;> simp [Term.vars] at h
        · subst h; exact absurd rfl hz.2
        · subst h; exact Or.inr (by omega)) ?_
  simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
  have hCtx42 : CtxFreeBelow 42 _ := ctxFreeBelow_cons
    (allFreeBelow_and (allFreeBelow_eq (tbV 42 16 (by omega)) (termBelow_andF (tbV 42 40 (by omega)) (tbV 42 41 (by omega))))
      (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (tbV 42 40 (by omega)) (tbV 42 25 (by omega))))
        (allFreeBelow_horn negFBody_valid (termBelow_pairT (tbV 42 41 (by omega)) (tbV 42 26 (by omega))))))
    (ctxFreeBelow_mono (by omega) hCtx)
  refine exE1_low fb0 42 (weakHead hAdd1) (by omega) ⟨by omega, by omega⟩
    (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _)) hCtx42 (allFreeBelow_mono (by omega) hQ)
    (fun z hz => by rcases addOneLt_freeVars (.var 28) (.var 12) z hz with h | h <;> simp [Term.vars] at h <;> omega) fun _ => ?_
  simp (disch := omega) only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)),
    consO_subst, Term.subst, ↓reduceIte, if_neg]
  refine withHead2 fun hA hInv2 hW => ?_
  have hAddO := andEL hA; have hLtβ := andER hA
  have hCnfNorm := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 27)
    (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hPrem)
  have hcnfβ0 := andEL hCnfNorm; have hnormβ0 := andER hCnfNorm
  have hrβ0 := isCNF_to_raw (tbV8 28) hcnfβ0
  have hrμ := isCNF_to_raw (tbV8 15) (hW hcnfμ)
  have hcnfβ0' := addO_isCNF (tbV8 28) (termBelow_oneO 800) (tbV8 42) hcnfβ0 isCNF_one hAddO
  have hnormβ0' := normLeP_addOne (tbV8 1) (tbV8 28) (tbV8 42) (tbV8 5) hrβ0 hnormβ0 hAddO
  have hleβ0' : Prov _ (LeO (.var 42) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 42) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hLtβ (hW hle2))
  have hcnfNew := isCNF_cons_of_le_omegaPow (tbV8 15) (tbV8 42) (hW hcnfμ) hcnfβ0' hleβ0'
  have hLeS := hW (leOfLt (ltSuccSelf (.var 5)))
  have hnormμ' := normLeP_mono_s (tbV8 1) (tbV8 15) (tbV8 5) (termBelow_succ (tbV8 5)) hrμ hLeS (hW hnormμ)
  have hnormNew := normLeP_consO_of_le (tbV8 1) (tbV8 15) (tbV8 42) (termBelow_succ (tbV8 5))
    hrμ (isCNF_to_raw (tbV8 42) hcnfβ0') hleβ0' hnormμ' hnormβ0'
  have hLtβ0β0' := ltO_addOneO (tbV8 28) (tbV8 42) hrβ0 hAddO
  have hLt0β0' := ltO_of_leO_of_ltO (termBelow_zeroO 800) (tbV8 28) (tbV8 42) (zeroO_leO (tbV8 28) hrβ0) hLtβ0β0'
  have hLt1 := ltO_of_leO_of_ltO (tbV8 20) (termBelow_omegaPowO (tbV8 15)) (termBelow_consO (tbV8 15) (tbV8 42))
    (hW hle1) (ltO_cons_intro_tail (tbV8 15) (termBelow_zeroO 800) (tbV8 42) hrμ hLt0β0')
  have hLt2 := ltO_cons_intro_tail (tbV8 15) (tbV8 28) (tbV8 42) hrμ hLtβ0β0'
  have hleβ0 : Prov _ (LeO (.var 28) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 28) (tbV8 42) (termBelow_omegaPowO (tbV8 15)) hLtβ0β0' hleβ0')
  have eC : Prov _ (.eq (.var 16) (andF (.var 40) (.var 41))) := andEL hInv2
  have hneg2 : Prov _ (NegF (.var 41) (.var 26)) := andER (andER hInv2)
  have hokAnd := formOk_congr (termBelow_zero 800) (tbV8 16) (termBelow_zero 800) (termBelow_andF (tbV8 40) (tbV8 41)) (eqRefl _) eC (hW hokC)
  have hokC2 := andER (formOk_nil_bin_inv 6 (Or.inl rfl) (tbV8 40) (tbV8 41) hokAnd)
  have hrkC2 := andER (rankLe_and_to_lt (tbV8 40) (tbV8 41) (tbV8 4) hokAnd
    (rankLe_congr (tbV8 16) (tbV8 4) (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 4) eC (eqRefl _) (hW hrkC)))
  have hp1L := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (termBelow_consL (tbV8 41) (tbV8 2)))
    (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18)
      (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2))
      (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (termBelow_consL (tbV8 41) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2) (termBelow_consL (tbV8 41) (tbV8 2))
        (subL_cons_right (tbV8 41) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2))))
      (valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (tbV8 1) (tbV8 18) (termBelow_consL (termBelow_andF (tbV8 40) (tbV8 41)) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (eqRefl _) (eqRefl _) (cons_congr eC (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (hW hp1)))
  have hLeft := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 40) (tbV8 41) (tbV8 18)
    (termBelow_consL (tbV8 41) (tbV8 2)) (tbV8 20) (tbV8 4) (termBelow_succ (tbV8 5))
    (memL_head (tbV8 41) (tbV8 2)) hokAnd hp1L
  have hp1R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
      (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 26) (tbV8 2))
        (subL_cons_right (tbV8 26) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW hp1))
  have hp0R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 27)
    (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
      (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2)))
      (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5)
      (subL_swap (tbV8 26) (tbV8 17) (tbV8 2)) (hW hPrem))
  have hRight := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
    (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 20) (tbV8 28) (tbV8 4) (termBelow_succ (tbV8 5))
    (hW hcnfμ) hnormμ' (hW hpos) (hW hokC) (hW hnegC) (hW hrkC) (hW hle1) hleβ0 hp1R hp0R
  have hCut := valid_cut O.toBuchholzOracle (tbV8 1) (tbV8 41) (tbV8 26)
    (termBelow_tagT 9 (termBelow_pair3T (tbV8 40) (tbV8 41) (tbV8 18)))
    (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
    (tbV8 2) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 20) (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 4) (termBelow_succ (tbV8 5))
    hcnfNew hnormNew hokC2 hneg2 hrkC2 hLt1 hLt2 hLeft hRight
  have hLtFin := ltO_congr (termBelow_consO (tbV8 15) (tbV8 42)) (termBelow_consO (tbV8 15) (tbV8 12))
    (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 3) (eqRefl _) (eqSymm (hW eα))
    (ltO_cons_intro_tail (tbV8 15) (tbV8 42) (tbV8 12) hrμ hLtβ)
  exact stepRes_intro O.toBuchholzOracle (tbV8 1)
    (termBelow_tagT 5 (termBelow_pair3T (tbV8 41)
      (termBelow_tagT 9 (termBelow_pair3T (tbV8 40) (tbV8 41) (tbV8 18)))
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))))
    (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5))
    hCut hLtFin hLeS (stepBoundP_succ_of_normLeP (tbV8 1) (tbV8 15) (tbV8 5) (hW hnormμ))

/-- Principal `pRed` reduction when `d2` is `GEx` on `nC = exF x A`. -/
private theorem es_red_ex_princ (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 32 Δ)
    (eα : Prov Δ (.eq (.var 3) (consO (.var 15) (.var 12))))
    (hcnfμ : Prov Δ (IsCNF (.var 15))) (hnormμ : Prov Δ (NormLeP (.var 1) (.var 15) (.var 5)))
    (hpos : Prov Δ (IsPosF (.var 16))) (hokC : Prov Δ (FormOk nilL (.var 16)))
    (hnegC : Prov Δ (NegF (.var 16) (.var 17))) (hrkC : Prov Δ (RankLe (.var 16) (.var 4)))
    (hle1 : Prov Δ (LeO (.var 20) (omegaPowO (.var 15)))) (hle2 : Prov Δ (LeO (.var 12) (omegaPowO (.var 15))))
    (hp1 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 18) (consL (.var 16) (.var 2)) (.var 20) (.var 4) (.var 5)))
    (hwb : Prov Δ (WithinBoundP (.var 1) (.var 5) (.var 27)))
    (hinstA : Prov Δ (InstF (.var 25) (.var 27) (.var 26) (.var 30)))
    (hAdd1 : Prov Δ (AddOneLt (.var 29) (.var 12)))
    (hPrem : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 28) (consL (.var 30) (consL (.var 17) (.var 2))) (.var 29) (.var 4) (.var 5)))
    (hEq : Prov Δ (.eq (exF (.var 25) (.var 26)) (.var 17))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 32 (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  have hNegEx := negF_congr (tbV8 16) (tbV8 17) (tbV8 16) (termBelow_exF (tbV8 25) (tbV8 26)) (eqRefl _) (eqSymm hEq) hnegC
  have hInv := isPosF_neg_ex_inv (tbV8 16) (tbV8 25) (tbV8 26) hokC hpos hNegEx
  refine exE1_low fb0 40 hInv (by omega) ⟨by omega, by omega⟩
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _))
    (ctxFreeBelow_mono (N := 40) (by omega) hCtx) (allFreeBelow_mono (by omega) hQ)
    (allFreeBelow_ex fun z hz => by
      simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
      rcases hz with (rfl | rfl | rfl) | h1
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl rfl
      · rcases (pairT_vars (.var fb0) (.var 26) z).mp (hornDerivable_freeVars negFBody_valid _ z h1) with h | h <;> simp [Term.vars] at h
        · subst h; exact Or.inl rfl
        · subst h; exact Or.inr (by omega)) fun hCtx41 => ?_
  simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
    negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx41 ⊢
  refine withHead fun hInvH => ?_
  have hokAll := formOk_congr (termBelow_zero 800) (tbV8 16) (termBelow_zero 800) (termBelow_allF (tbV8 25) (tbV8 40)) (eqRefl _) (andEL hInvH) (weakHead hokC)
  have hokC0 := formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 25) (tbV8 40) hokAll
  refine exE1_low fb2 41 (instF_total (termBelow_consL (tbV8 25) (termBelow_zero 800)) (tbV8 40) (tbV8 25) (tbV8 27) hokC0)
    (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx41 (allFreeBelow_mono (by omega) hQ)
    (allFreeBelow_ex fun z hz => by
      rcases (pair4T_vars (.var 25) (.var 27) (.var 40) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz) with h | h | h | h <;> simp [Term.vars] at h
      · subst h; exact Or.inr (by omega)
      · subst h; exact Or.inr (by omega)
      · subst h; exact Or.inr (by omega)
      · subst h; exact Or.inl rfl) fun hCtx42 => ?_
  simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx42 ⊢
  refine exE1_low fb0 42 (weakHead (weakHead hAdd1)) (by omega) ⟨by omega, by omega⟩
    (allBoundIn_and (addO_boundIn _ _ _) (cmpO_boundIn _ _ _)) hCtx42 (allFreeBelow_mono (by omega) hQ)
    (fun z hz => by rcases addOneLt_freeVars (.var 29) (.var 12) z hz with h | h <;> simp [Term.vars] at h <;> omega) fun _ => ?_
  simp (disch := omega) only [form_subst_and, addO_subst (x := fb0) (Or.inl (by omega)), cmpO_subst (x := fb0) (Or.inl (by omega)),
    consO_subst, Term.subst, ↓reduceIte, if_neg]
  refine withHead3 fun hA hinstC0 hInv3 hW => ?_
  have hAddO := andEL hA; have hLtβ := andER hA
  have eC : Prov _ (.eq (.var 16) (allF (.var 25) (.var 40))) := andEL hInv3
  have hneg0 : Prov _ (NegF (.var 40) (.var 26)) := andER hInv3
  have hokAll2 := formOk_congr (termBelow_zero 800) (tbV8 16) (termBelow_zero 800) (termBelow_allF (tbV8 25) (tbV8 40)) (eqRefl _) eC (hW hokC)
  have hokC0n := instF_formOk (termBelow_consL (tbV8 25) (termBelow_zero 800)) (tbV8 40) (tbV8 25) (tbV8 27) (termBelow_zero 800) (tbV8 41)
    (formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 25) (tbV8 40) hokAll2)
    (subL_refl (termBelow_consL (tbV8 25) (termBelow_zero 800))) hinstC0
  have hnegC0n := instF_negF (tbV8 40) (tbV8 26) (tbV8 25) (tbV8 27) (tbV8 41) (tbV8 30) hneg0 hinstC0 (hW hinstA)
  have hrkC0n := rankLe_all_inst_to_lt (tbV8 25) (tbV8 40) (tbV8 27) (tbV8 41) (tbV8 4) hokAll2 hinstC0
    (rankLe_congr (tbV8 16) (tbV8 4) (termBelow_allF (tbV8 25) (tbV8 40)) (tbV8 4) eC (eqRefl _) (hW hrkC))
  have hCnfNorm := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 28)
    (termBelow_consL (tbV8 30) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5) (hW hPrem)
  have hcnfβ0 := andEL hCnfNorm; have hnormβ0 := andER hCnfNorm
  have hrβ0 := isCNF_to_raw (tbV8 29) hcnfβ0
  have hrμ := isCNF_to_raw (tbV8 15) (hW hcnfμ)
  have hcnfβ0' := addO_isCNF (tbV8 29) (termBelow_oneO 800) (tbV8 42) hcnfβ0 isCNF_one hAddO
  have hnormβ0' := normLeP_addOne (tbV8 1) (tbV8 29) (tbV8 42) (tbV8 5) hrβ0 hnormβ0 hAddO
  have hleβ0' : Prov _ (LeO (.var 42) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 42) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hLtβ (hW hle2))
  have hcnfNew := isCNF_cons_of_le_omegaPow (tbV8 15) (tbV8 42) (hW hcnfμ) hcnfβ0' hleβ0'
  have hLeS := hW (leOfLt (ltSuccSelf (.var 5)))
  have hnormμ' := normLeP_mono_s (tbV8 1) (tbV8 15) (tbV8 5) (termBelow_succ (tbV8 5)) hrμ hLeS (hW hnormμ)
  have hnormNew := normLeP_consO_of_le (tbV8 1) (tbV8 15) (tbV8 42) (termBelow_succ (tbV8 5))
    hrμ (isCNF_to_raw (tbV8 42) hcnfβ0') hleβ0' hnormμ' hnormβ0'
  have hLtβ0β0' := ltO_addOneO (tbV8 29) (tbV8 42) hrβ0 hAddO
  have hLt0β0' := ltO_of_leO_of_ltO (termBelow_zeroO 800) (tbV8 29) (tbV8 42) (zeroO_leO (tbV8 29) hrβ0) hLtβ0β0'
  have hLt1 := ltO_of_leO_of_ltO (tbV8 20) (termBelow_omegaPowO (tbV8 15)) (termBelow_consO (tbV8 15) (tbV8 42))
    (hW hle1) (ltO_cons_intro_tail (tbV8 15) (termBelow_zeroO 800) (tbV8 42) hrμ hLt0β0')
  have hLt2 := ltO_cons_intro_tail (tbV8 15) (tbV8 29) (tbV8 42) hrμ hLtβ0β0'
  have hleβ0 : Prov _ (LeO (.var 29) (omegaPowO (.var 15))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 29) (tbV8 42) (termBelow_omegaPowO (tbV8 15)) hLtβ0β0' hleβ0')
  have hp1L := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (termBelow_allF (tbV8 25) (tbV8 40)) (termBelow_consL (tbV8 41) (tbV8 2)))
    (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18)
      (termBelow_consL (termBelow_allF (tbV8 25) (tbV8 40)) (tbV8 2))
      (termBelow_consL (termBelow_allF (tbV8 25) (tbV8 40)) (termBelow_consL (tbV8 41) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (termBelow_allF (tbV8 25) (tbV8 40)) (tbV8 2) (termBelow_consL (tbV8 41) (tbV8 2))
        (subL_cons_right (tbV8 41) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2))))
      (valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (tbV8 1) (tbV8 18) (termBelow_consL (termBelow_allF (tbV8 25) (tbV8 40)) (tbV8 2)) (tbV8 20) (tbV8 4) (tbV8 5)
        (eqRefl _) (eqRefl _) (cons_congr eC (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (hW hp1)))
  have hLeft := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 40) (tbV8 27) (tbV8 18) (tbV8 41)
    (termBelow_consL (tbV8 41) (tbV8 2)) (tbV8 20) (tbV8 4) (termBelow_succ (tbV8 5))
    (withinBoundP_mono_s (tbV8 1) (tbV8 5) (termBelow_succ (tbV8 5)) (tbV8 27) hLeS (hW hwb))
    hinstC0 (memL_head (tbV8 41) (tbV8 2)) hokAll2 hp1L
  have hp1R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18)
    (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
      (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
      (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 30) (tbV8 2))
        (subL_cons_right (tbV8 30) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW hp1))
  have hp0R := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 28)
    (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5)) hLeS
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
      (termBelow_consL (tbV8 30) (termBelow_consL (tbV8 17) (tbV8 2)))
      (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
      (subL_swap (tbV8 30) (tbV8 17) (tbV8 2)) (hW hPrem))
  have hRight := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 28)
    (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 20) (tbV8 29) (tbV8 4) (termBelow_succ (tbV8 5))
    (hW hcnfμ) hnormμ' (hW hpos) (hW hokC) (hW hnegC) (hW hrkC) (hW hle1) hleβ0 hp1R hp0R
  have hCut := valid_cut O.toBuchholzOracle (tbV8 1) (tbV8 41) (tbV8 30)
    (termBelow_tagT 10 (termBelow_pair4T (tbV8 25) (tbV8 40) (tbV8 27) (tbV8 18)))
    (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 28)))
    (tbV8 2) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 20) (termBelow_consO (tbV8 15) (tbV8 29)) (tbV8 4) (termBelow_succ (tbV8 5))
    hcnfNew hnormNew hokC0n hnegC0n hrkC0n hLt1 hLt2 hLeft hRight
  have hLtFin := ltO_congr (termBelow_consO (tbV8 15) (tbV8 42)) (termBelow_consO (tbV8 15) (tbV8 12))
    (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 3) (eqRefl _) (eqSymm (hW eα))
    (ltO_cons_intro_tail (tbV8 15) (tbV8 42) (tbV8 12) hrμ hLtβ)
  exact stepRes_intro O.toBuchholzOracle (tbV8 1)
    (termBelow_tagT 5 (termBelow_pair3T (tbV8 41)
      (termBelow_tagT 10 (termBelow_pair4T (tbV8 25) (tbV8 40) (tbV8 27) (tbV8 18)))
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 28)))))
    (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 42)) (tbV8 4) (tbV8 5) (termBelow_succ (tbV8 5))
    hCut hLtFin hLeS (stepBoundP_succ_of_normLeP (tbV8 1) (tbV8 15) (tbV8 5) (hW hnormμ))

/-- Branch 11 (`pRed`): evaluate right premise `d2` on `nC :: Γ`. -/
private theorem es_red (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 21 Δ)
    (hRec : Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (consL (.var 17) (.var 2)) (.var 12) (.var 4) (.var 5)))
    (eα : Prov Δ (.eq (.var 3) (consO (.var 15) (.var 12))))
    (hcnfμ : Prov Δ (IsCNF (.var 15))) (hnormμ : Prov Δ (NormLeP (.var 1) (.var 15) (.var 5)))
    (hpos : Prov Δ (IsPosF (.var 16))) (hokC : Prov Δ (FormOk nilL (.var 16)))
    (hnegC : Prov Δ (NegF (.var 16) (.var 17))) (hrkC : Prov Δ (RankLe (.var 16) (.var 4)))
    (hle1 : Prov Δ (LeO (.var 20) (omegaPowO (.var 15)))) (hle2 : Prov Δ (LeO (.var 12) (omegaPowO (.var 15))))
    (hp1 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 18) (consL (.var 16) (.var 2)) (.var 20) (.var 4) (.var 5)))
    (hp2 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 19) (consL (.var 17) (.var 2)) (.var 12) (.var 4) (.var 5))) :
    Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 21 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepOrGround O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  have hCnfNorm2 := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 19) (termBelow_consL (tbV8 17) (tbV8 2))
    (tbV8 12) (tbV8 4) (tbV8 5) hp2
  have hcnfβ := andEL hCnfNorm2; have hnormβ := andER hCnfNorm2
  have hrμ := isCNF_to_raw (tbV8 15) hcnfμ; have hrβ := isCNF_to_raw (tbV8 12) hcnfβ
  have hcnfα := isCNF_congr (termBelow_consO (tbV8 15) (tbV8 12)) (tbV8 3) (eqSymm eα)
    (isCNF_cons_of_le_omegaPow (tbV8 15) (tbV8 12) hcnfμ hcnfβ hle2)
  have hnormα := normLeP_congr (tbV8 1) (termBelow_consO (tbV8 15) (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
    (eqRefl _) (eqSymm eα) (eqRefl _) (normLeP_consO_of_le (tbV8 1) (tbV8 15) (tbV8 12) (tbV8 5) hrμ hrβ hle2 hnormμ hnormβ)
  have hNotPosNC := isPosF_neg_ne_pos (tbV8 16) (tbV8 17) hokC hpos hnegC
  refine orE hRec ?_ ?_
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_stepRes O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (tbV 21 17 (by omega)) (tbV 21 2 (by omega)))
        (tbV 21 12 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine stepRes_elim O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (tbV 21 17 (by omega)) (tbV 21 2 (by omega)))
      (tbV 21 12 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead ?_
    intro Δ' _ l hv2' hltβ hle hsb
    have hleβ' : Prov Δ' (LeO (.var 26) (omegaPowO (.var 15))) :=
      orIL (ltO_of_ltO_of_leO (tbV8 26) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hltβ (l (weakHead hle2)))
    have hp1' := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
      (tbV8 20) (tbV8 4) (tbV8 5) (tbV8 27) hle (l (weakHead hp1))
    have hW := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 25)
      (tbV8 2) (tbV8 20) (tbV8 26) (tbV8 4) (tbV8 27)
      (l (weakHead hcnfμ)) (normLeP_mono_s (tbV8 1) (tbV8 15) (tbV8 5) (tbV8 27) (l (weakHead hrμ)) hle (l (weakHead hnormμ)))
      (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC)) (l (weakHead hle1)) hleβ' hp1' hv2'
    have hLt := ltO_congr (termBelow_consO (tbV8 15) (tbV8 26)) (termBelow_consO (tbV8 15) (tbV8 12))
      (termBelow_consO (tbV8 15) (tbV8 26)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
      (ltO_cons_intro_tail (tbV8 15) (tbV8 26) (tbV8 12) (l (weakHead hrμ)) hltβ)
    exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1)
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 25)))
      (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 26)) (tbV8 4) (tbV8 5) (tbV8 27) hW hLt hle hsb)
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_isGround O.toBuchholzOracle (tbV 21 1 (by omega))
        (termBelow_consL (tbV 21 17 (by omega)) (tbV 21 2 (by omega)))
        (tbV 21 12 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))) hCtx
    refine isGround_cases O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega))
      (termBelow_consL (tbV 21 17 (by omega)) (tbV 21 2 (by omega)))
      (tbV 21 12 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega)) hC1 hQ assumeHead
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- GTrue
      intro Δ' _ l _ _ hm
      have hmG := orE (memL_cons_inv (termBelow_trueF 800) (tbV8 17) (tbV8 2) hm)
        (botE (negE (weakHead (l (weakHead hNotPosNC))) (isPosF_congr (termBelow_trueF 800) (tbV8 17) assumeHead isPosF_true)))
        assumeHead
      exact orIR (isGround_true O.toBuchholzOracle (l (weakHead hcnfα)) (l (weakHead hnormα)) hmG)
    · -- GOr1: principal (`= nC`) vs side (`∈ Γ`)
      intro Δ' hC' l _ _ hm hok hadd hv
      refine orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (tbV8 17) (tbV8 2) hm) ?_ ?_
      · have hC2 : CtxFreeBelow 32 _ := ctxFreeBelow_mono (by omega)
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_orF (tbV 31 25 (by omega)) (tbV 31 26 (by omega))) (tbV 31 17 (by omega))) hC')
        exact orIL (es_red_or1_princ O hC2 (weakHead (l (weakHead eα))) (weakHead (l (weakHead hcnfμ)))
          (weakHead (l (weakHead hnormμ))) (weakHead (l (weakHead hpos))) (weakHead (l (weakHead hokC)))
          (weakHead (l (weakHead hnegC))) (weakHead (l (weakHead hrkC))) (weakHead (l (weakHead hle1)))
          (weakHead (l (weakHead hle2))) (weakHead (l (weakHead hp1))) (weakHead hadd) (weakHead hv) assumeHead)
      · refine withHead1 fun hmG hW => ?_
        have hlt0 := addOneLt_lt (tbV8 28) (tbV8 12)
          (isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hv)))
          (hW (l (weakHead hrβ))) (hW hadd)
        have hle0 : Prov _ (LeO (.var 28) (omegaPowO (.var 15))) :=
          orIL (ltO_of_ltO_of_leO (tbV8 28) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt0 (hW (l (weakHead hle2))))
        have hp1A := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
          (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
          (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 25) (tbV8 2))
            (subL_cons_right (tbV8 25) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW (l (weakHead hp1)))
        have hvA := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2)))
          (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5)
          (subL_swap (tbV8 25) (tbV8 17) (tbV8 2)) (hW hv)
        have hRedW := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
          (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 20) (tbV8 28) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfμ))) (hW (l (weakHead hnormμ))) (hW (l (weakHead hpos)))
          (hW (l (weakHead hokC))) (hW (l (weakHead hnegC))) (hW (l (weakHead hrkC)))
          (hW (l (weakHead hle1))) hle0 hp1A hvA
        have hAddC := addOneLt_congr (termBelow_consO (tbV8 15) (tbV8 28)) (termBelow_consO (tbV8 15) (tbV8 12))
          (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 3) (eqRefl _) (eqSymm (hW (l (weakHead eα))))
          (addOneLt_consO (tbV8 15) (tbV8 28) (tbV8 12) (hW (l (weakHead hrμ)))
            (isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hv)))
            (hW (l (weakHead hrβ))) (hW (l (weakHead hle2))) (hW hadd))
        exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
          (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
          (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfα))) (hW (l (weakHead hnormα))) hmG (hW hok) hAddC hRedW)
    · -- GOr2: principal (`= nC`) vs side (`∈ Γ`)
      intro Δ' hC' l _ _ hm hok hadd hv
      refine orE (memL_cons_inv (termBelow_orF (tbV8 25) (tbV8 26)) (tbV8 17) (tbV8 2) hm) ?_ ?_
      · have hC2 : CtxFreeBelow 32 _ := ctxFreeBelow_mono (by omega)
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_orF (tbV 31 25 (by omega)) (tbV 31 26 (by omega))) (tbV 31 17 (by omega))) hC')
        exact orIL (es_red_or2_princ O hC2 (weakHead (l (weakHead eα))) (weakHead (l (weakHead hcnfμ)))
          (weakHead (l (weakHead hnormμ))) (weakHead (l (weakHead hpos))) (weakHead (l (weakHead hokC)))
          (weakHead (l (weakHead hnegC))) (weakHead (l (weakHead hrkC))) (weakHead (l (weakHead hle1)))
          (weakHead (l (weakHead hle2))) (weakHead (l (weakHead hp1))) (weakHead hadd) (weakHead hv) assumeHead)
      · refine withHead1 fun hmG hW => ?_
        have hlt0 := addOneLt_lt (tbV8 28) (tbV8 12)
          (isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hv)))
          (hW (l (weakHead hrβ))) (hW hadd)
        have hle0 : Prov _ (LeO (.var 28) (omegaPowO (.var 15))) :=
          orIL (ltO_of_ltO_of_leO (tbV8 28) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt0 (hW (l (weakHead hle2))))
        have hp1B := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
          (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
          (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 26) (tbV8 2))
            (subL_cons_right (tbV8 26) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW (l (weakHead hp1)))
        have hvB := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
          (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2)))
          (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5)
          (subL_swap (tbV8 26) (tbV8 17) (tbV8 2)) (hW hv)
        have hRedW := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
          (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 20) (tbV8 28) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfμ))) (hW (l (weakHead hnormμ))) (hW (l (weakHead hpos)))
          (hW (l (weakHead hokC))) (hW (l (weakHead hnegC))) (hW (l (weakHead hrkC)))
          (hW (l (weakHead hle1))) hle0 hp1B hvB
        have hAddC := addOneLt_congr (termBelow_consO (tbV8 15) (tbV8 28)) (termBelow_consO (tbV8 15) (tbV8 12))
          (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 3) (eqRefl _) (eqSymm (hW (l (weakHead eα))))
          (addOneLt_consO (tbV8 15) (tbV8 28) (tbV8 12) (hW (l (weakHead hrμ)))
            (isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 28) (tbV8 4) (tbV8 5) (hW hv)))
            (hW (l (weakHead hrβ))) (hW (l (weakHead hle2))) (hW hadd))
        exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
          (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
          (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 28)) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfα))) (hW (l (weakHead hnormα))) hmG (hW hok) hAddC hRedW)
    · -- GAnd (cannot be nC since andF is positive!)
      intro Δ' _ l _ _ hm hok hlt1 hlt2 hpa hpb
      have hmG := orE (memL_cons_inv (termBelow_andF (tbV8 25) (tbV8 26)) (tbV8 17) (tbV8 2) hm)
        (botE (negE (weakHead (l (weakHead hNotPosNC))) (isPosF_congr (termBelow_andF (tbV8 25) (tbV8 26)) (tbV8 17) assumeHead (isPosF_and (tbV8 25) (tbV8 26)))))
        assumeHead
      have hle_a : Prov Δ' (LeO (.var 29) (omegaPowO (.var 15))) :=
        orIL (ltO_of_ltO_of_leO (tbV8 29) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt1 (l (weakHead hle2)))
      have hle_b : Prov Δ' (LeO (.var 30) (omegaPowO (.var 15))) :=
        orIL (ltO_of_ltO_of_leO (tbV8 30) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt2 (l (weakHead hle2)))
      have hp1A := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
        (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
        (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 25) (tbV8 2))
          (subL_cons_right (tbV8 25) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (l (weakHead hp1))
      have hp1B := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
        (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
        (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 26) (tbV8 2))
          (subL_cons_right (tbV8 26) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (l (weakHead hp1))
      have hv1' := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2)))
        (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
        (subL_swap (tbV8 25) (tbV8 17) (tbV8 2)) hpa
      have hv2' := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2)))
        (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 30) (tbV8 4) (tbV8 5)
        (subL_swap (tbV8 26) (tbV8 17) (tbV8 2)) hpb
      have hW1 := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 20) (tbV8 29) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfμ)) (l (weakHead hnormμ)) (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC)) (l (weakHead hle1)) hle_a hp1A hv1'
      have hW2 := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 28)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 20) (tbV8 30) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfμ)) (l (weakHead hnormμ)) (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC)) (l (weakHead hle1)) hle_b hp1B hv2'
      have hLtC1 := ltO_congr (termBelow_consO (tbV8 15) (tbV8 29)) (termBelow_consO (tbV8 15) (tbV8 12))
        (termBelow_consO (tbV8 15) (tbV8 29)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
        (ltO_cons_intro_tail (tbV8 15) (tbV8 29) (tbV8 12) (l (weakHead hrμ)) hlt1)
      have hLtC2 := ltO_congr (termBelow_consO (tbV8 15) (tbV8 30)) (termBelow_consO (tbV8 15) (tbV8 12))
        (termBelow_consO (tbV8 15) (tbV8 30)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
        (ltO_cons_intro_tail (tbV8 15) (tbV8 30) (tbV8 12) (l (weakHead hrμ)) hlt2)
      exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
        (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 28)))
        (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 29)) (termBelow_consO (tbV8 15) (tbV8 30)) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfα)) (l (weakHead hnormα)) hmG hok hLtC1 hLtC2 hW1 hW2)
    · -- GEx: principal (`= nC`) vs side (`∈ Γ`)
      intro Δ' hC' l _ _ hm hok hwb hinst hadd hv
      refine orE (memL_cons_inv (termBelow_exF (tbV8 25) (tbV8 26)) (tbV8 17) (tbV8 2) hm) ?_ ?_
      · have hC2 : CtxFreeBelow 32 _ := ctxFreeBelow_mono (by omega)
          (ctxFreeBelow_cons (allFreeBelow_eq (termBelow_exF (tbV 31 25 (by omega)) (tbV 31 26 (by omega))) (tbV 31 17 (by omega))) hC')
        exact orIL (es_red_ex_princ O hC2 (weakHead (l (weakHead eα))) (weakHead (l (weakHead hcnfμ)))
          (weakHead (l (weakHead hnormμ))) (weakHead (l (weakHead hpos))) (weakHead (l (weakHead hokC)))
          (weakHead (l (weakHead hnegC))) (weakHead (l (weakHead hrkC))) (weakHead (l (weakHead hle1)))
          (weakHead (l (weakHead hle2))) (weakHead (l (weakHead hp1))) (weakHead hwb) (weakHead hinst) (weakHead hadd) (weakHead hv) assumeHead)
      · refine withHead1 fun hmG hW => ?_
        have hlt0 := addOneLt_lt (tbV8 29) (tbV8 12)
          (isCNF_to_raw (tbV8 29) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 30) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5) (hW hv)))
          (hW (l (weakHead hrβ))) (hW hadd)
        have hle0 : Prov _ (LeO (.var 29) (omegaPowO (.var 15))) :=
          orIL (ltO_of_ltO_of_leO (tbV8 29) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt0 (hW (l (weakHead hle2))))
        have hp1An := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
          (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
          (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 30) (tbV8 2))
            (subL_cons_right (tbV8 30) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (hW (l (weakHead hp1)))
        have hvAn := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
          (termBelow_consL (tbV8 30) (termBelow_consL (tbV8 17) (tbV8 2)))
          (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 30) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
          (subL_swap (tbV8 30) (tbV8 17) (tbV8 2)) (hW hv)
        have hRedW := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 28)
          (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 20) (tbV8 29) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfμ))) (hW (l (weakHead hnormμ))) (hW (l (weakHead hpos)))
          (hW (l (weakHead hokC))) (hW (l (weakHead hnegC))) (hW (l (weakHead hrkC)))
          (hW (l (weakHead hle1))) hle0 hp1An hvAn
        have hAddC := addOneLt_congr (termBelow_consO (tbV8 15) (tbV8 29)) (termBelow_consO (tbV8 15) (tbV8 12))
          (termBelow_consO (tbV8 15) (tbV8 29)) (tbV8 3) (eqRefl _) (eqSymm (hW (l (weakHead eα))))
          (addOneLt_consO (tbV8 15) (tbV8 29) (tbV8 12) (hW (l (weakHead hrμ)))
            (isCNF_to_raw (tbV8 29) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 30) (termBelow_consL (tbV8 17) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5) (hW hv)))
            (hW (l (weakHead hrβ))) (hW (l (weakHead hle2))) (hW hadd))
        exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (tbV8 27)
          (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 28)))
          (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 29)) (tbV8 30) (tbV8 4) (tbV8 5)
          (hW (l (weakHead hcnfα))) (hW (l (weakHead hnormα))) hmG (hW hok) (hW hwb) (hW hinst) hAddC hRedW)
    · -- GCut
      intro Δ' _ l _ _ hok hneg hrk hlt1 hlt2 hpa hpb
      have hle_a : Prov Δ' (LeO (.var 29) (omegaPowO (.var 15))) :=
        orIL (ltO_of_ltO_of_leO (tbV8 29) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt1 (l (weakHead hle2)))
      have hle_b : Prov Δ' (LeO (.var 30) (omegaPowO (.var 15))) :=
        orIL (ltO_of_ltO_of_leO (tbV8 30) (tbV8 12) (termBelow_omegaPowO (tbV8 15)) hlt2 (l (weakHead hle2)))
      have hp1A := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
        (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
        (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 25) (tbV8 2))
          (subL_cons_right (tbV8 25) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (l (weakHead hp1))
      have hp1B := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 18) (termBelow_consL (tbV8 16) (tbV8 2))
        (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 20) (tbV8 4) (tbV8 5)
        (subL_cons_mono (tbV8 16) (tbV8 2) (termBelow_consL (tbV8 26) (tbV8 2))
          (subL_cons_right (tbV8 26) (tbV8 2) (tbV8 2) (subL_refl (tbV8 2)))) (l (weakHead hp1))
      have hv1' := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 27)
        (termBelow_consL (tbV8 25) (termBelow_consL (tbV8 17) (tbV8 2)))
        (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 25) (tbV8 2))) (tbV8 29) (tbV8 4) (tbV8 5)
        (subL_swap (tbV8 25) (tbV8 17) (tbV8 2)) hpa
      have hv2' := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 28)
        (termBelow_consL (tbV8 26) (termBelow_consL (tbV8 17) (tbV8 2)))
        (termBelow_consL (tbV8 17) (termBelow_consL (tbV8 26) (tbV8 2))) (tbV8 30) (tbV8 4) (tbV8 5)
        (subL_swap (tbV8 26) (tbV8 17) (tbV8 2)) hpb
      have hW1 := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 27)
        (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 20) (tbV8 29) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfμ)) (l (weakHead hnormμ)) (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC)) (l (weakHead hle1)) hle_a hp1A hv1'
      have hW2 := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 28)
        (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 20) (tbV8 30) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfμ)) (l (weakHead hnormμ)) (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC)) (l (weakHead hle1)) hle_b hp1B hv2'
      have hLtC1 := ltO_congr (termBelow_consO (tbV8 15) (tbV8 29)) (termBelow_consO (tbV8 15) (tbV8 12))
        (termBelow_consO (tbV8 15) (tbV8 29)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
        (ltO_cons_intro_tail (tbV8 15) (tbV8 29) (tbV8 12) (l (weakHead hrμ)) hlt1)
      have hLtC2 := ltO_congr (termBelow_consO (tbV8 15) (tbV8 30)) (termBelow_consO (tbV8 15) (tbV8 12))
        (termBelow_consO (tbV8 15) (tbV8 30)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
        (ltO_cons_intro_tail (tbV8 15) (tbV8 30) (tbV8 12) (l (weakHead hrμ)) hlt2)
      exact orIR (isGround_cut O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26)
        (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 27)))
        (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 28)))
        (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 15) (tbV8 29)) (termBelow_consO (tbV8 15) (tbV8 30)) (tbV8 4) (tbV8 5)
        (l (weakHead hcnfα)) (l (weakHead hnormα)) hok hneg hrk hLtC1 hLtC2 hW1 hW2)
    · -- GAll (cannot be nC since allF is positive!)
      intro Δ' _ l hv hm hia
      have hmG := orE (memL_cons_inv (termBelow_allF (tbV8 26) (tbV8 27)) (tbV8 17) (tbV8 2) hm)
        (botE (negE (weakHead (l (weakHead hNotPosNC))) (isPosF_congr (termBelow_allF (tbV8 26) (tbV8 27)) (tbV8 17) assumeHead (isPosF_all (tbV8 26) (tbV8 27)))))
        assumeHead
      have hW := valid_congr O.toBuchholzOracle (tbV8 1) (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 25)))
        (tbV8 2) (termBelow_consO (tbV8 15) (tbV8 12)) (tbV8 4) (tbV8 5)
        (tbV8 1) (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 25)))
        (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (eqRefl _)
        (valid_red O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18) (tbV8 25)
          (tbV8 2) (tbV8 20) (tbV8 12) (tbV8 4) (tbV8 5)
          (l (weakHead hcnfμ)) (l (weakHead hnormμ)) (l (weakHead hpos)) (l (weakHead hokC)) (l (weakHead hnegC)) (l (weakHead hrkC))
          (l (weakHead hle1)) (l (weakHead hle2)) (l (weakHead hp1)) hv)
      exact orIR (isGround_all O.toBuchholzOracle (tbV8 1)
        (termBelow_tagT 11 (termBelow_pair4T (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 25)))
        (tbV8 26) (tbV8 27) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hW hmG
        (isAll_red (tbV8 15) (tbV8 16) (tbV8 18) (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) hia))

/-- `GCut` case of `pElim`: turns a cut of rank `< r + 1` into a `pRed` at `consO μ (ω^α_i) < ω^α0`. -/
private theorem es_elim_cut (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 31 Δ)
    (eα : Prov Δ (.eq (.var 3) (omegaPowO (.var 12))))
    (hnorm0 : Prov Δ (NormLeP (.var 1) (.var 12) (.var 5)))
    (hokC : Prov Δ (FormOk nilL (.var 25))) (hnegC : Prov Δ (NegF (.var 25) (.var 26)))
    (hrkC : Prov Δ (RankLt (.var 25) (.succ (.var 4))))
    (hlt1 : Prov Δ (LtO (.var 29) (.var 12))) (hlt2 : Prov Δ (LtO (.var 30) (.var 12)))
    (hp1 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 27) (consL (.var 25) (.var 2)) (.var 29) (.succ (.var 4)) (.var 5)))
    (hp2 : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 28) (consL (.var 26) (.var 2)) (.var 30) (.succ (.var 4)) (.var 5))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 31 (StepRes O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  have hCN1 := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (termBelow_succ (tbV8 4)) (tbV8 5) hp1
  have hCN2 := valid_isCNF_normLeP O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (termBelow_succ (tbV8 4)) (tbV8 5) hp2
  have hMaxEx := maxO_total (tbV8 29) (tbV8 30) (isCNF_to_raw (tbV8 29) (andEL hCN1)) (isCNF_to_raw (tbV8 30) (andEL hCN2))
  refine exE1_low hv0 35 hMaxEx (by omega) ⟨by omega, by omega⟩ (maxO_boundIn _ _ _)
    (ctxFreeBelow_mono (N := 35) (by omega) hCtx) (allFreeBelow_mono (by omega) hQ)
    (allFreeBelow_ex fun z hz => by
      by_cases h800 : z = hv0
      · exact Or.inl h800
      · exact Or.inr (Nat.lt_of_not_ge fun hge => maxO_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) hz)) fun _ => ?_
  simp (disch := omega) only [maxO_subst (x := hv0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
  refine withHead1 fun hMax hW => ?_
  have hcnfμ := maxO_isCNF (tbV8 29) (tbV8 30) (tbV8 35) hMax (hW (andEL hCN1)) (hW (andEL hCN2))
  have hnormμ := maxO_normLeP (tbV8 1) (tbV8 29) (tbV8 30) (tbV8 35) (tbV8 5) hMax (hW (andER hCN1)) (hW (andER hCN2))
  have hltμ := maxO_lt (tbV8 29) (tbV8 30) (tbV8 35) (tbV8 12) hMax (hW hlt1) (hW hlt2)
  have hle1 := omegaPowO_le_omegaPowO (tbV8 29) (tbV8 35) (maxO_le_left (tbV8 29) (tbV8 30) (tbV8 35) hMax)
  have hle2 := omegaPowO_le_omegaPowO (tbV8 30) (tbV8 35) (maxO_le_right (tbV8 29) (tbV8 30) (tbV8 35) hMax)
  have he1 := valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5) (hW hp1)
  have he2 := valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5) (hW hp2)
  have hrkLeC := rankLt_succ_to_le (hW hrkC)
  have hSB := stepBoundP_refl_of_normLeP (tbV8 1) (tbV8 12) (tbV8 5) (hW hnorm0)
  refine orE (isPosF_or_neg (tbV8 25) (tbV8 26) (hW hokC) (hW hnegC)) ?_ ?_
  · refine withHead1 fun hPos hW2 => ?_
    have hRed := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 35) (tbV8 25) (tbV8 26)
      (termBelow_tagT 12 (tbV8 27)) (termBelow_tagT 12 (tbV8 28)) (tbV8 2)
      (termBelow_omegaPowO (tbV8 29)) (termBelow_omegaPowO (tbV8 30)) (tbV8 4) (tbV8 5)
      (hW2 hcnfμ) (hW2 hnormμ) hPos (hW2 (hW hokC)) (hW2 (hW hnegC))
      (hW2 hrkLeC) (hW2 hle1) (hW2 hle2) (hW2 he1) (hW2 he2)
    have hLt := ltO_congr (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 30))) (termBelow_omegaPowO (tbV8 12))
      (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 30))) (tbV8 3) (eqRefl _) (eqSymm (hW2 (hW eα)))
      (ltO_cons_intro_head (tbV8 35) (termBelow_omegaPowO (tbV8 30)) (tbV8 12) (termBelow_zeroO 800) (hW2 hltμ))
    exact stepRes_intro O.toBuchholzOracle (tbV8 1)
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 35) (tbV8 25) (termBelow_tagT 12 (tbV8 27)) (termBelow_tagT 12 (tbV8 28))))
      (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 30))) (tbV8 4) (tbV8 5) (tbV8 5)
      hRed hLt (leRefl _) (hW2 hSB)
  · refine withHead1 fun hPos hW2 => ?_
    have hokNC := negF_formOk (termBelow_zero 800) (tbV8 25) (tbV8 26) (hW2 (hW hokC)) (hW2 (hW hnegC))
    have hnegNC := negF_symm (tbV8 25) (tbV8 26) (hW2 (hW hnegC))
    have hrkLeNC := rankLe_negF (tbV8 25) (tbV8 26) (tbV8 4) (hW2 (hW hnegC)) (hW2 hrkLeC)
    have hRed := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 35) (tbV8 26) (tbV8 25)
      (termBelow_tagT 12 (tbV8 28)) (termBelow_tagT 12 (tbV8 27)) (tbV8 2)
      (termBelow_omegaPowO (tbV8 30)) (termBelow_omegaPowO (tbV8 29)) (tbV8 4) (tbV8 5)
      (hW2 hcnfμ) (hW2 hnormμ) hPos hokNC hnegNC hrkLeNC
      (hW2 hle2) (hW2 hle1) (hW2 he2) (hW2 he1)
    have hLt := ltO_congr (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 29))) (termBelow_omegaPowO (tbV8 12))
      (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 29))) (tbV8 3) (eqRefl _) (eqSymm (hW2 (hW eα)))
      (ltO_cons_intro_head (tbV8 35) (termBelow_omegaPowO (tbV8 29)) (tbV8 12) (termBelow_zeroO 800) (hW2 hltμ))
    exact stepRes_intro O.toBuchholzOracle (tbV8 1)
      (termBelow_tagT 11 (termBelow_pair4T (tbV8 35) (tbV8 26) (termBelow_tagT 12 (tbV8 28)) (termBelow_tagT 12 (tbV8 27))))
      (tbV8 2) (tbV8 3) (termBelow_consO (tbV8 35) (termBelow_omegaPowO (tbV8 29))) (tbV8 4) (tbV8 5) (tbV8 5)
      hRed hLt (leRefl _) (hW2 hSB)

/-- Branch 12 (`pElim`): evaluate premise `d` at `α0`, rank `r + 1`. -/
private theorem es_elim (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 21 Δ)
    (hRec : Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 12) (.succ (.var 4)) (.var 5)))
    (eα : Prov Δ (.eq (.var 3) (omegaPowO (.var 12)))) :
    Prov Δ (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := by
  have hQ : AllFreeBelow 21 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
    allFreeBelow_stepOrGround O.toBuchholzOracle (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
      (tbV 21 3 (by omega)) (tbV 21 4 (by omega)) (tbV 21 5 (by omega))
  refine orE hRec ?_ ?_
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_stepRes O.toBuchholzOracle (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
        (tbV 21 12 (by omega)) (termBelow_succ (tbV 21 4 (by omega))) (tbV 21 5 (by omega))) hCtx
    refine stepRes_elim O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
      (tbV 21 12 (by omega)) (termBelow_succ (tbV 21 4 (by omega))) (tbV 21 5 (by omega)) hC1 hQ assumeHead ?_
    intro Δ' _ l hv' hlt0 hle hsb
    have hW := valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 2) (tbV8 26) (tbV8 4) (tbV8 27) hv'
    have hLt := ltO_congr (termBelow_omegaPowO (tbV8 26)) (termBelow_omegaPowO (tbV8 12))
      (termBelow_omegaPowO (tbV8 26)) (tbV8 3) (eqRefl _) (eqSymm (l (weakHead eα)))
      (omegaPowO_lt_omegaPowO (tbV8 26) (tbV8 12) hlt0)
    exact orIL (stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 12 (tbV8 25))
      (tbV8 2) (tbV8 3) (termBelow_omegaPowO (tbV8 26)) (tbV8 4) (tbV8 5) (tbV8 27) hW hLt hle hsb)
  · have hC1 : CtxFreeBelow 21 _ := ctxFreeBelow_cons
      (allFreeBelow_isGround O.toBuchholzOracle (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
        (tbV 21 12 (by omega)) (termBelow_succ (tbV 21 4 (by omega))) (tbV 21 5 (by omega))) hCtx
    refine isGround_cases O.toBuchholzOracle 25 (by omega) (by omega) (tbV 21 1 (by omega)) (tbV 21 2 (by omega))
      (tbV 21 12 (by omega)) (termBelow_succ (tbV 21 4 (by omega))) (tbV 21 5 (by omega)) hC1 hQ assumeHead
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- GTrue
      intro Δ' _ l hcnf0 hnorm0 hm
      have hcnfα := isCNF_congr (termBelow_omegaPowO (tbV8 12)) (tbV8 3) (eqSymm (l (weakHead eα))) (isCNF_omegaPow (tbV8 12) hcnf0)
      have hnormα := normLeP_congr (tbV8 1) (termBelow_omegaPowO (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
        (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (normLeP_omegaPow (tbV8 1) (tbV8 12) (tbV8 5) hnorm0)
      exact orIR (isGround_true O.toBuchholzOracle hcnfα hnormα hm)
    · -- GOr1
      intro Δ' _ l hcnf0 hnorm0 hm hok hadd hv
      have hcnfα := isCNF_congr (termBelow_omegaPowO (tbV8 12)) (tbV8 3) (eqSymm (l (weakHead eα))) (isCNF_omegaPow (tbV8 12) hcnf0)
      have hnormα := normLeP_congr (tbV8 1) (termBelow_omegaPowO (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
        (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (normLeP_omegaPow (tbV8 1) (tbV8 12) (tbV8 5) hnorm0)
      have hr28 := isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 28) (termBelow_succ (tbV8 4)) (tbV8 5) hv)
      have hAddW := addOneLt_congr (termBelow_omegaPowO (tbV8 28)) (termBelow_omegaPowO (tbV8 12)) (termBelow_omegaPowO (tbV8 28)) (tbV8 3)
        (eqRefl _) (eqSymm (l (weakHead eα)))
        (addOneLt_omegaPow (tbV8 28) (tbV8 12) hr28 (addOneLt_lt (tbV8 28) (tbV8 12) hr28 (isCNF_to_raw (tbV8 12) hcnf0) hadd))
      exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (termBelow_tagT 12 (tbV8 27))
        (tbV8 2) (tbV8 3) (termBelow_omegaPowO (tbV8 28)) (tbV8 4) (tbV8 5) hcnfα hnormα hm hok hAddW
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5) hv))
    · -- GOr2
      intro Δ' _ l hcnf0 hnorm0 hm hok hadd hv
      have hcnfα := isCNF_congr (termBelow_omegaPowO (tbV8 12)) (tbV8 3) (eqSymm (l (weakHead eα))) (isCNF_omegaPow (tbV8 12) hcnf0)
      have hnormα := normLeP_congr (tbV8 1) (termBelow_omegaPowO (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
        (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (normLeP_omegaPow (tbV8 1) (tbV8 12) (tbV8 5) hnorm0)
      have hr28 := isCNF_to_raw (tbV8 28) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 28) (termBelow_succ (tbV8 4)) (tbV8 5) hv)
      have hAddW := addOneLt_congr (termBelow_omegaPowO (tbV8 28)) (termBelow_omegaPowO (tbV8 12)) (termBelow_omegaPowO (tbV8 28)) (tbV8 3)
        (eqRefl _) (eqSymm (l (weakHead eα)))
        (addOneLt_omegaPow (tbV8 28) (tbV8 12) hr28 (addOneLt_lt (tbV8 28) (tbV8 12) hr28 (isCNF_to_raw (tbV8 12) hcnf0) hadd))
      exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (termBelow_tagT 12 (tbV8 27))
        (tbV8 2) (tbV8 3) (termBelow_omegaPowO (tbV8 28)) (tbV8 4) (tbV8 5) hcnfα hnormα hm hok hAddW
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 28) (tbV8 4) (tbV8 5) hv))
    · -- GAnd
      intro Δ' _ l hcnf0 hnorm0 hm hok hlt1 hlt2 hp1 hp2
      have hcnfα := isCNF_congr (termBelow_omegaPowO (tbV8 12)) (tbV8 3) (eqSymm (l (weakHead eα))) (isCNF_omegaPow (tbV8 12) hcnf0)
      have hnormα := normLeP_congr (tbV8 1) (termBelow_omegaPowO (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
        (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (normLeP_omegaPow (tbV8 1) (tbV8 12) (tbV8 5) hnorm0)
      have hLt1 := ltO_congr (termBelow_omegaPowO (tbV8 29)) (termBelow_omegaPowO (tbV8 12)) (termBelow_omegaPowO (tbV8 29)) (tbV8 3)
        (eqRefl _) (eqSymm (l (weakHead eα))) (omegaPowO_lt_omegaPowO (tbV8 29) (tbV8 12) hlt1)
      have hLt2 := ltO_congr (termBelow_omegaPowO (tbV8 30)) (termBelow_omegaPowO (tbV8 12)) (termBelow_omegaPowO (tbV8 30)) (tbV8 3)
        (eqRefl _) (eqSymm (l (weakHead eα))) (omegaPowO_lt_omegaPowO (tbV8 30) (tbV8 12) hlt2)
      exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (termBelow_tagT 12 (tbV8 27)) (termBelow_tagT 12 (tbV8 28))
        (tbV8 2) (tbV8 3) (termBelow_omegaPowO (tbV8 29)) (termBelow_omegaPowO (tbV8 30)) (tbV8 4) (tbV8 5) hcnfα hnormα hm hok hLt1 hLt2
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 27) (termBelow_consL (tbV8 25) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5) hp1)
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 26) (tbV8 2)) (tbV8 30) (tbV8 4) (tbV8 5) hp2))
    · -- GEx
      intro Δ' _ l hcnf0 hnorm0 hm hok hwb hinst hadd hv
      have hcnfα := isCNF_congr (termBelow_omegaPowO (tbV8 12)) (tbV8 3) (eqSymm (l (weakHead eα))) (isCNF_omegaPow (tbV8 12) hcnf0)
      have hnormα := normLeP_congr (tbV8 1) (termBelow_omegaPowO (tbV8 12)) (tbV8 5) (tbV8 1) (tbV8 3) (tbV8 5)
        (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (normLeP_omegaPow (tbV8 1) (tbV8 12) (tbV8 5) hnorm0)
      have hr29 := isCNF_to_raw (tbV8 29) (valid_isCNF O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 29) (termBelow_succ (tbV8 4)) (tbV8 5) hv)
      have hAddW := addOneLt_congr (termBelow_omegaPowO (tbV8 29)) (termBelow_omegaPowO (tbV8 12)) (termBelow_omegaPowO (tbV8 29)) (tbV8 3)
        (eqRefl _) (eqSymm (l (weakHead eα)))
        (addOneLt_omegaPow (tbV8 29) (tbV8 12) hr29 (addOneLt_lt (tbV8 29) (tbV8 12) hr29 (isCNF_to_raw (tbV8 12) hcnf0) hadd))
      exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 26) (tbV8 27) (termBelow_tagT 12 (tbV8 28))
        (tbV8 2) (tbV8 3) (termBelow_omegaPowO (tbV8 29)) (tbV8 30) (tbV8 4) (tbV8 5) hcnfα hnormα hm hok hwb hinst hAddW
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 28) (termBelow_consL (tbV8 30) (tbV8 2)) (tbV8 29) (tbV8 4) (tbV8 5) hv))
    · -- GCut → StepRes via `es_elim_cut`!
      intro Δ' hC' l _ hnorm0 hokC hnegC hrkC hlt1 hlt2 hp1 hp2
      exact orIL (es_elim_cut O hC' (l (weakHead eα)) hnorm0 hokC hnegC hrkC hlt1 hlt2 hp1 hp2)
    · -- GAll
      intro Δ' _ l hv hm hia
      have hW := valid_congr O.toBuchholzOracle (tbV8 1) (termBelow_tagT 12 (tbV8 25)) (tbV8 2) (termBelow_omegaPowO (tbV8 12)) (tbV8 4) (tbV8 5)
        (tbV8 1) (termBelow_tagT 12 (tbV8 25)) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
        (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (l (weakHead eα))) (eqRefl _) (eqRefl _)
        (valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 25) (tbV8 2) (tbV8 12) (tbV8 4) (tbV8 5) hv)
      exact orIR (isGround_all O.toBuchholzOracle (tbV8 1) (termBelow_tagT 12 (tbV8 25))
        (tbV8 26) (tbV8 27) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hW hm
        (isAll_elim (tbV8 25) (termBelow_allF (tbV8 26) (tbV8 27)) hia))

/-! ## 3. Master Evaluation Theorem (`eval_step_closed`, `eval_step`, `evalRoot_empty_zero_rep`) -/

theorem eval_step_closed (O : BuchholzStepOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
      (esBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))))))) := by
  let F : Form := .all 700 (.all 701 (.all 702 (.all 703 (.all 704
    (esBody O.toBuchholzOracle (.var 0) (.var 700) (.var 701) (.var 702) (.var 703) (.var 704))))))
  have hBF : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _))))))
  have hF1 : AllFreeBelow 1 F := by
    intro z hz
    simp only [F, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨hb, h704⟩, h703⟩, h702⟩, h701⟩, h700⟩
    simp only [esBody, StepOrGround, Form.or, Form.freeVars, List.mem_append] at hb
    rcases hb with hv | (hsr | hgr)
    · rcases (validTuple_vars (.var 700) (.var 0) (.var 701) (.var 702) (.var 703) (.var 704) z).mp
        (hornDerivable_freeVars (validBody_valid O.toBuchholzOracle) _ z hv) with h | h | h | h | h | h <;>
        (simp [Term.vars] at h; omega)
    · rcases stepRes_freeVars O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) z hsr with h | h | h | h | h <;>
        (simp [Term.vars] at h; omega)
    · have hLt705 := allFreeBelow_isGround O.toBuchholzOracle (N := 705) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) z hgr
      have hNotLo : z < 700 → z ∉ (IsGround O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)).freeVars := by
        intro hlt hm
        have hSub : (IsGround O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)).subst z (.var 706) =
            IsGround O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) := by
          rw [isGround_subst O.toBuchholzOracle (z := z) (Or.inl (by omega))]
          simp (disch := omega) only [Term.subst, if_neg]
        have hm' : z ∈ ((IsGround O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)).subst z (.var 706)).freeVars := by
          rwa [hSub]
        rcases form_freeVars_subst_sub (IsGround O.toBuchholzOracle (.var 700) (.var 701) (.var 702) (.var 703) (.var 704)) z (.var 706) hm' with ⟨_, hne⟩ | hv
        · exact hne rfl
        · simp [Term.vars] at hv; omega
      by_cases hlt : z < 700
      · exact False.elim (hNotLo hlt hgr)
      · omega
  have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
  have hSubES : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 u,
      (esBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5).subst z u =
        esBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) :=
    fun hz _ _ _ _ _ _ _ => esBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow : AllFreeBelow 1 (.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))) := allFreeBelow_IH1 hF1
    have hFr : ∀ v, 1 ≤ v → FreshInCtx v [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))] :=
      fun v hv => freshInCtx_cons (allFreeBelow_not_mem hIHLow hv) (freshInCtx_nil _)
    have hLow : Prov [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
        (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
          (esBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))))))) := by
      refine allI 1 (hFr 1 (by omega)) (allI 2 (hFr 2 (by omega)) (allI 3 (hFr 3 (by omega))
        (allI 4 (hFr 4 (by omega)) (allI 5 (hFr 5 (by omega)) (impI ?_)))))
      let Δ0 : List Form := [Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 2) (.var 3) (.var 4) (.var 5),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
      have hCtx6 : CtxFreeBelow 6 Δ0 :=
        ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O.toBuchholzOracle)
          (termBelow_validTuple (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
            (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_mono (by omega) hIHLow) (ctxFreeBelow_nil 6))
      have hQ6 : AllFreeBelow 6 (StepOrGround O.toBuchholzOracle (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) :=
        allFreeBelow_stepOrGround O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_var (by omega))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      have hUseIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
          TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
          (∀ {f}, Prov Δ0 f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
          Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 5)) →
          Prov Δ' (StepOrGround O.toBuchholzOracle (.var 1) Γ' α' r' (.var 5)) :=
        fun {Δ' h' Γ' α' r'} hh' hG' hα' hr' l hlt hv' => by
          have hInst := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (l (weakHead assumeHead)) hh' hlt
          simp (disch := omega) only [F, hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at hInst
          have e0 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _))))))
            (termBelow_var (by omega))) hInst
          simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e0
          have e1 := allE 701 Γ' _ (safe_of_boundIn_below (lo := 702) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _)))))
            (termBelow_mono (by omega) hG')) e0
          simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e1
          have e2 := allE 702 α' _ (safe_of_boundIn_below (lo := 703) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _))))
            (termBelow_mono (by omega) hα')) e1
          simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG'] at e2
          have e3 := allE 703 r' _ (safe_of_boundIn_below (lo := 704) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _)))
            (termBelow_mono (by omega) hr')) e2
          simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα'] at e3
          have e4 := allE 704 (.var 5) _ (safe_of_boundIn_below (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _) (tbV8 5)) e3
          simp (disch := omega) only [hSubES, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα', tb_sub_700 hr'] at e4
          exact impE e4 hv'
      refine valid_cases O.toBuchholzOracle (Δ := Δ0) 10 (by omega) (by omega)
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx6 hQ6 assumeHead
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · -- 0. pTrue
        intro _ _ _ _ hcnf hnorm hm
        exact orIR (isGround_true O.toBuchholzOracle hcnf hnorm hm)
      · -- 1. pOr1
        intro _ _ _ _ hcnf hnorm hm hok hadd hv
        exact orIR (isGround_or1 O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17)
          (tbV8 2) (tbV8 3) (tbV8 18) (tbV8 4) (tbV8 5) hcnf hnorm hm hok hadd hv)
      · -- 2. pOr2
        intro _ _ _ _ hcnf hnorm hm hok hadd hv
        exact orIR (isGround_or2 O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17)
          (tbV8 2) (tbV8 3) (tbV8 18) (tbV8 4) (tbV8 5) hcnf hnorm hm hok hadd hv)
      · -- 3. pAnd
        intro _ _ _ _ hcnf hnorm hm hok hlt1 hlt2 hp1 hp2
        exact orIR (isGround_and O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18)
          (tbV8 2) (tbV8 3) (tbV8 19) (tbV8 20) (tbV8 4) (tbV8 5) hcnf hnorm hm hok hlt1 hlt2 hp1 hp2)
      · -- 4. pEx
        intro _ _ _ _ hcnf hnorm hm hok hwb hinst hadd hv
        exact orIR (isGround_ex O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18)
          (tbV8 2) (tbV8 3) (tbV8 19) (tbV8 20) (tbV8 4) (tbV8 5) hcnf hnorm hm hok hwb hinst hadd hv)
      · -- 5. pCut
        intro _ _ _ _ hcnf hnorm hok hneg hrk hlt1 hlt2 hp1 hp2
        exact orIR (isGround_cut O.toBuchholzOracle (tbV8 1) (tbV8 15) (tbV8 16) (tbV8 17) (tbV8 18)
          (tbV8 2) (tbV8 3) (tbV8 19) (tbV8 20) (tbV8 4) (tbV8 5) hcnf hnorm hok hneg hrk hlt1 hlt2 hp1 hp2)
      · -- 6. pAllLeaf
        intro _ _ l eh _ _ hm _ _
        have hvLeaf := valid_congr O.toBuchholzOracle (tbV8 1) (tbV8 0) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
          (tbV8 1) (termBelow_tagT 6 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 17))) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5)
          (eqRefl _) eh (eqRefl _) (eqRefl _) (eqRefl _) (eqRefl _) (l assumeHead)
        exact orIR (isGround_all O.toBuchholzOracle (tbV8 1) (termBelow_tagT 6 (termBelow_pair3T (tbV8 15) (tbV8 16) (tbV8 17)))
          (tbV8 15) (tbV8 16) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hvLeaf hm (isAll_allLeaf (tbV8 15) (tbV8 16) (tbV8 17)))
      · -- 7. pLazy
        intro _ _ _ _ hcnf hnorm hleaf
        exact orIL (O.lazyLeaf_step (tbV8 1) (tbV8 15) (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) hcnf hnorm hleaf)
      · -- 8. pInvAndL
        intro _ hC l eh hm hok hv
        have hRec := hUseIH (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 2)) (tbV7 3) (tbV7 4) l
          (ltRwR (.var 17) (eqSymm eh) (pInvAndL_lt (.var 15) (.var 16) (.var 17))) hv
        exact es_invAndL O hC hRec hm hok
      · -- 9. pInvAndR
        intro _ hC l eh hm hok hv
        have hRec := hUseIH (tbV7 17) (termBelow_consL (termBelow_andF (tbV7 15) (tbV7 16)) (tbV7 2)) (tbV7 3) (tbV7 4) l
          (ltRwR (.var 17) (eqSymm eh) (pInvAndR_lt (.var 15) (.var 16) (.var 17))) hv
        exact es_invAndR O hC hRec hm hok
      · -- 10. pAppAll
        intro _ hC l eh hwb hinst hm hok hv
        have hRec := hUseIH (tbV7 18) (termBelow_consL (termBelow_allF (tbV7 15) (tbV7 16)) (tbV7 2)) (tbV7 3) (tbV7 4) l
          (ltRwR (.var 18) (eqSymm eh) (pAppAll_lt (.var 15) (.var 16) (.var 17) (.var 18))) hv
        exact es_appAll O hC hRec hwb hinst hm hok
      · -- 11. pRed
        intro _ hC l eh eα hcnfμ hnormμ hpos hokC hnegC hrkC hle1 hle2 hp1 hp2
        have hRec := hUseIH (tbV7 19) (termBelow_consL (tbV7 17) (tbV7 2)) (tbV7 12) (tbV7 4) l
          (ltRwR (.var 19) (eqSymm eh) (pRed_lt2 (.var 15) (.var 16) (.var 18) (.var 19))) hp2
        exact es_red O hC hRec eα hcnfμ hnormμ hpos hokC hnegC hrkC hle1 hle2 hp1 hp2
      · -- 12. pElim
        intro _ hC l eh eα hv
        have hRec := hUseIH (tbV7 15) (tbV7 2) (tbV7 12) (termBelow_succ (tbV7 4)) l
          (ltRwR (.var 15) (eqSymm eh) (pElim_lt (.var 15))) hv
        exact es_elim O hC hRec eα
    have hSafeMid : ∀ {k w : Nat} {f : Form}, 700 ≤ w → w < 800 → (∀ z ∈ boundVars f, z < 6 ∨ 800 ≤ z) → SafeSubst k (.var w) f :=
      fun {_ w _} hw1 hw2 hbf => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; rcases hbf z hz with h | h <;> omega
    have hBAll : ∀ {x : Nat} {f : Form}, x < 6 → (∀ z ∈ boundVars f, z < 6 ∨ 800 ≤ z) → (∀ z ∈ boundVars (.all x f), z < 6 ∨ 800 ≤ z) :=
      fun hx hf z hz => by rcases List.mem_cons.mp hz with rfl | hm; exact Or.inl hx; exact hf z hm
    have hBES : ∀ a0 a1 a2 a3 a4 a5, ∀ z ∈ boundVars (esBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5), z < 6 ∨ 800 ≤ z :=
      fun _ _ _ _ _ _ z hz => Or.inr (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ z hz).1
    refine allI 700 (hFr 700 (by omega)) (allI 701 (hFr 701 (by omega)) (allI 702 (hFr 702 (by omega))
      (allI 703 (hFr 703 (by omega)) (allI 704 (hFr 704 (by omega)) ?_))))
    have s1 := allE 1 (.var 700) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBES _ _ _ _ _ _)))))) hLow
    simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at s1
    have s2 := allE 2 (.var 701) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBES _ _ _ _ _ _))))) s1
    simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at s2
    have s3 := allE 3 (.var 702) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBES _ _ _ _ _ _)))) s2
    simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at s3
    have s4 := allE 4 (.var 703) _ (hSafeMid (by omega) (by omega) (hBAll (by omega) (hBES _ _ _ _ _ _))) s3
    simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at s4
    have s5 := allE 5 (.var 704) _ (safe_of_boundIn_below (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _) (tbV8 704)) s4
    simp (disch := omega) only [hSubES, Term.subst, ↓reduceIte, if_neg] at s5
    exact s5
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _)
    (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) ?_)))))
  have r0 := allE_self 0 _ (ofDerives (Γ := []) hMain)
  have r1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _))))))
    (termBelow_var (by omega))) r0
  simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at r1
  have r2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _)))))
    (termBelow_var (by omega))) r1
  simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at r2
  have r3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _))))
    (termBelow_var (by omega))) r2
  simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at r3
  have r4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _)))
    (termBelow_var (by omega))) r3
  simp (disch := omega) only [hAllNe, hSubES, Term.subst, ↓reduceIte, if_neg] at r4
  have r5 := allE 704 (.var 5) _ (safe_of_boundIn_below (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _) (tbV8 5)) r4
  simp (disch := omega) only [hSubES, Term.subst, ↓reduceIte, if_neg] at r5
  exact r5

theorem eval_step (O : BuchholzStepOracle) {Δ : List Form} {h p Γ α r s : Term}
    (hh : TermBelow 800 h) (hp : TermBelow 800 p) (hG : TermBelow 800 Γ)
    (ha : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O.toBuchholzOracle p h Γ α r s)) :
    Prov Δ (StepOrGround O.toBuchholzOracle p Γ α r s) := by
  have hi := inst012345 (Γ := Δ) (eval_step_closed O) (esBody_boundIn O.toBuchholzOracle _ _ _ _ _ _) hh hp hG ha hr hs
  have hSubLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 u,
      (esBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5).subst z u =
        esBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) :=
    fun hz _ _ _ _ _ _ _ => esBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _
  have hSubHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 a3 a4 a5 u,
      (esBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5).subst z u =
        esBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) :=
    fun hz _ _ _ _ _ _ _ => esBody_subst O.toBuchholzOracle (Or.inr hz) _ _ _ _ _ _ _
  simp (disch := omega) only [hSubLo, hSubHi, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hh, tb_sub_800 hp, tb_sub_800 hG, tb_sub_800 ha, tb_sub_800 hr] at hi
  exact impE hi hv

/-- At the empty sequent `nilL` and cut rank `0`, `IsGround` is contradictory, so every valid
    root proof code performs an unconditional ordinal-decreasing step (`StepRes`). -/
theorem evalRoot_empty_zero_rep_closed (O : BuchholzStepOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (Valid O.toBuchholzOracle (.var 0) (.var 1) nilL (.var 2) .zero (.var 3))
        (StepRes O.toBuchholzOracle (.var 0) nilL (.var 2) .zero (.var 3))))))) := by
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI ?_))))
  refine withHead fun hV => ?_
  have hEv := eval_step O (tbV8 1) (tbV8 0) (termBelow_zero 800) (tbV8 2) (termBelow_zero 800) (tbV8 3) hV
  refine orE hEv assumeHead ?_
  have hCtx4 : CtxFreeBelow 4 _ := ctxFreeBelow_cons
    (allFreeBelow_isGround O.toBuchholzOracle (tbV 4 0 (by omega)) (termBelow_zero 4)
      (tbV 4 2 (by omega)) (termBelow_zero 4) (tbV 4 3 (by omega)))
    (ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O.toBuchholzOracle)
      (termBelow_validTuple (tbV 4 0 (by omega)) (tbV 4 1 (by omega)) (termBelow_zero 4)
        (tbV 4 2 (by omega)) (termBelow_zero 4) (tbV 4 3 (by omega)))) (ctxFreeBelow_nil 4))
  have hQ4 : AllFreeBelow 4 (StepRes O.toBuchholzOracle (.var 0) nilL (.var 2) .zero (.var 3)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (tbV 4 0 (by omega)) (termBelow_zero 4)
      (tbV 4 2 (by omega)) (termBelow_zero 4) (tbV 4 3 (by omega))
  refine isGround_cases O.toBuchholzOracle 10 (by omega) (by omega) (tbV 4 0 (by omega)) (termBelow_zero 4)
    (tbV 4 2 (by omega)) (termBelow_zero 4) (tbV 4 3 (by omega)) hCtx4 hQ4 assumeHead
    (fun _ _ _ _ hm => botE (negE (memL_not_nil (termBelow_trueF 800)) hm))
    (fun _ _ _ _ hm _ _ _ => botE (negE (memL_not_nil (termBelow_orF (tbV8 10) (tbV8 11))) hm))
    (fun _ _ _ _ hm _ _ _ => botE (negE (memL_not_nil (termBelow_orF (tbV8 10) (tbV8 11))) hm))
    (fun _ _ _ _ hm _ _ _ _ _ => botE (negE (memL_not_nil (termBelow_andF (tbV8 10) (tbV8 11))) hm))
    (fun _ _ _ _ hm _ _ _ _ _ => botE (negE (memL_not_nil (termBelow_exF (tbV8 10) (tbV8 11))) hm))
    (fun _ _ _ _ _ _ hrk _ _ _ _ => botE (rankLt_zero_false (tbV8 10) hrk))
    (fun _ _ _ hm _ => botE (negE (memL_not_nil (termBelow_allF (tbV8 11) (tbV8 12))) hm))

theorem evalRoot_empty_zero_rep (O : BuchholzStepOracle) {Δ : List Form} {p h α s : Term}
    (hp : TermBelow 800 p) (hh : TermBelow 800 h) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O.toBuchholzOracle p h nilL α .zero s)) :
    Prov Δ (StepRes O.toBuchholzOracle p nilL α .zero s) := by
  have hi := inst0123 (Γ := Δ) (evalRoot_empty_zero_rep_closed O)
    (allBoundIn_imp (valid_boundIn O.toBuchholzOracle _ _ _ _ _ _) (stepRes_boundIn O.toBuchholzOracle _ _ _ _ _)) hp hh ha hs
  have hSRLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 u,
      (StepRes O.toBuchholzOracle a0 a1 a2 a3 a4).subst z u =
        StepRes O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) :=
    fun hz _ _ _ _ _ _ => stepRes_subst O.toBuchholzOracle (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _ _ _
  have hSRHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 a3 a4 u,
      (StepRes O.toBuchholzOracle a0 a1 a2 a3 a4).subst z u =
        StepRes O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) :=
    fun hz _ _ _ _ _ _ => stepRes_subst O.toBuchholzOracle (by omega) (by omega) (by omega) (Or.inr hz) _ _ _ _ _ _
  simp (disch := omega) only [Form.subst, vsub_lo O.toBuchholzOracle, vsub_hi O.toBuchholzOracle, hSRLo, hSRHi,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 ha] at hi
  exact impE hi hv

end PAKit.Buchholz

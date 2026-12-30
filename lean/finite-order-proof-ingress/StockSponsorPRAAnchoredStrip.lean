import StockSponsorPRAAnchoredCellsLaws
import StockSponsorPRAPendingLineTables
import StockSponsorPRAAnchoredArithNext
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored.Run
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawPlug (plugPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]
private theorem eqIf_ne_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (eqIf a b .zero (inc .zero)) v = if eval a v = eval b v then Z else O := by
  by_cases h : eval a v = eval b v
  · rw [eqIfSame _ _ _ _ _ h, ite_eq_left h, Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ h, ite_eq_right h, incE, Equations.zero]; rfl

local macro "peel_tag" : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)]
    | rw [ite_eq_right (lit_ne (by decide))])

section Machine
variable (B : CodeBackend)

theorem strip_sound (w C : M) (hok : cellOkM B w C = O) :
    let h := stripHeadM w
    let z := stripZigM w
    let tw := cellTyM B w C
    let th := cellTyM B h C
    cellOkM B h C = O ∧
    fieldM h 0 ≠ lit 14 ∧ fieldM h 0 ≠ lit 15 ∧
    cellPriceM B h = cellPriceM B w ∧
    (tw = sPosM (fieldM tw 1) →
      th = sPosM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1)) ∧
    (tw = sNegM (fieldM tw 1) →
      th = sNegM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1)) := by
  let pC : PR 2 := PR.proj 1
  let pw : PR 2 := PR.proj 0
  let ph : PR 2 := one Aperture.Code.first (one stripPR pw)
  let pz : PR 2 := one Aperture.Code.second (one stripPR pw)
  let ptw : PR 2 := two (cellTyPR B) pw pC
  let pth : PR 2 := two (cellTyPR B) ph pC
  let isP := fun s : PR 2 => pEq s (pNode1 17 (field s 1))
  let isN := fun s : PR 2 => pEq s (pNode1 18 (field s 1))
  let zOk : PR 2 := pEq (two (zigEndPR rootBetaPR) pz (field pth 1)) (pair (inc .zero) (field ptw 1))
  let condP : PR 2 := chooseZero (isP ptw) (inc .zero) (pAnd (isP pth) zOk)
  let condN : PR 2 := chooseZero (isN ptw) (inc .zero) (pAnd (isN pth) zOk)
  let ne14 : PR 2 := eqIf (field ph 0) (constN 14) .zero (inc .zero)
  let ne15 : PR 2 := eqIf (field ph 0) (constN 15) .zero (inc .zero)
  let body : PR 2 := pAnd (two (cellOkPR B) ph pC)
    (pAnd ne14 (pAnd ne15 (pAnd (pEq (one (cellPricePR B) ph) (one (cellPricePR B) pw))
      (pAnd condP condN))))
  let q : PR 2 := chooseZero (eqIf (two (cellOkPR B) pw pC) (inc .zero) (inc .zero) .zero) .zero
    (eqIf body (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x C = Z ↔
      (cellOkM B x C = O →
        let h := stripHeadM x
        let z := stripZigM x
        let tw := cellTyM B x C
        let th := cellTyM B h C
        cellOkM B h C = O ∧
        fieldM h 0 ≠ lit 14 ∧ fieldM h 0 ≠ lit 15 ∧
        cellPriceM B h = cellPriceM B x ∧
        (tw = sPosM (fieldM tw 1) →
          th = sPosM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1)) ∧
        (tw = sNegM (fieldM tw 1) →
          th = sNegM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1))) := by
    intro x
    let P : Prop :=
      let h := stripHeadM x
      let z := stripZigM x
      let tw := cellTyM B x C
      let th := cellTyM B h C
      cellOkM B h C = O ∧
      fieldM h 0 ≠ lit 14 ∧ fieldM h 0 ≠ lit 15 ∧
      cellPriceM B h = cellPriceM B x ∧
      (tw = sPosM (fieldM tw 1) →
        th = sPosM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1)) ∧
      (tw = sNegM (fieldM tw 1) →
        th = sNegM (fieldM th 1) ∧ zigOk rootBetaPR z (fieldM th 1) (fieldM tw 1))
    have hbody : at2 body x C = O ↔ P := by
      unfold at2 body ne14 ne15 condP condN zOk isP isN ptw pth ph pz pw pC
      have hp0 : push x (push C Fin.elim0) 0 = x := rfl
      have hp1 : push x (push C Fin.elim0) 1 = C := rfl
      simp only [pAndE, pEqE, eqIf_ne_eval, chooseIte, pNode1E, twoE, oneE, pairE, fieldE, incE,
        constN, const_model, Equations.proj, Equations.zero, hp0, hp1, fE, gE, zigEndM_exact]
      have hne : ∀ (a b : M), ((if a = b then (Z : M) else O) = O) ↔ a ≠ b := fun a b => by
        by_cases h : a = b
        · rw [ite_eq_left h]; exact ⟨fun e => False.elim (zeroNeOne e), fun hn => False.elim (hn h)⟩
        · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩
      have himp : ∀ (Q R : Prop) [Decidable Q] [Decidable R],
          ((if (if Q then (O : M) else Z) = Z then (S Z : M)
            else if R then O else Z) = O) ↔ (Q → R) := by
        intro Q R _ _
        by_cases hQ : Q
        · simp only [ite_eq_left hQ, ite_eq_right oneNeZero, ite_one_iff]
          exact ⟨fun h _ => h, fun h => h hQ⟩
        · simp only [ite_eq_right hQ, ite_true]
          exact ⟨fun _ h => False.elim (hQ h), fun _ => rfl⟩
      simp only [ite_one_iff, hne]
      have hP1 : ((if (if cellTyM B x C = sPosM (fieldM (cellTyM B x C) 1) then (O : M) else Z) = Z then (S Z : M)
          else if cellTyM B (stripHeadM x) C = sPosM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)
          then O else Z) = O) ↔
          (cellTyM B x C = sPosM (fieldM (cellTyM B x C) 1) →
            cellTyM B (stripHeadM x) C = sPosM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)) :=
        himp _ _
      have hP2 : ((if (if cellTyM B x C = sNegM (fieldM (cellTyM B x C) 1) then (O : M) else Z) = Z then (S Z : M)
          else if cellTyM B (stripHeadM x) C = sNegM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)
          then O else Z) = O) ↔
          (cellTyM B x C = sNegM (fieldM (cellTyM B x C) 1) →
            cellTyM B (stripHeadM x) C = sNegM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)) :=
        himp _ _
      change (cellOkM B (stripHeadM x) C = O ∧
        fieldM (stripHeadM x) 0 ≠ lit 14 ∧
        fieldM (stripHeadM x) 0 ≠ lit 15 ∧
        cellPriceM B (stripHeadM x) = cellPriceM B x ∧
        (if (if cellTyM B x C = sPosM (fieldM (cellTyM B x C) 1) then (O : M) else Z) = Z then (S Z : M)
          else if cellTyM B (stripHeadM x) C = sPosM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)
          then O else Z) = O ∧
        (if (if cellTyM B x C = sNegM (fieldM (cellTyM B x C) 1) then (O : M) else Z) = Z then (S Z : M)
          else if cellTyM B (stripHeadM x) C = sNegM (fieldM (cellTyM B (stripHeadM x) C) 1) ∧
            zigOk rootBetaPR (stripZigM x) (fieldM (cellTyM B (stripHeadM x) C) 1) (fieldM (cellTyM B x C) 1)
          then O else Z) = O) ↔ P
      rw [hP1, hP2]
    unfold at2 q
    have hp0 : push x (push C Fin.elim0) 0 = x := rfl
    have hp1 : push x (push C Fin.elim0) 1 = C := rfl
    rw [chooseIte]
    by_cases h1 : cellOkM B x C = O
    · have he1 : eval (eqIf (two (cellOkPR B) pw pC) (inc .zero) (inc .zero) .zero)
          (push x (push C Fin.elim0)) = O := by
        rw [eqIfSame _ _ _ _ _ (by unfold pw pC; rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
          incE, Equations.zero]; rfl
      rw [he1, ite_eq_right oneNeZero]
      by_cases hP : P
      · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact hbody.mpr hP), Equations.zero]
        exact ⟨fun _ _ => hP, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact fun e => hP (hbody.mp e)),
          incE, Equations.zero]
        exact ⟨fun e => False.elim (oneNeZero e), fun g => False.elim (hP (g h1))⟩
    · have he1 : eval (eqIf (two (cellOkPR B) pw pC) (inc .zero) (inc .zero) .zero)
          (push x (push C Fin.elim0)) = Z := by
        rw [eqIfDiff _ _ _ _ _ (by unfold pw pC; rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
          Equations.zero]
      rw [he1, ite_eq_left rfl, Equations.zero]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q C (fun x ih => by
    rw [hq]
    intro hx
    have hu := stripPR_unfold x
    by_cases h14 : fieldM x 0 = lit 14
    · rw [ite_eq_left h14] at hu
      have hnz : x ≠ Z := nz_of_field0_ne_zero (by rw [h14, ← lit_zero]; exact lit_ne (by decide))
      have hlt3 : fieldM x 3 <ₚ x := fieldM_lt_any hnz 3
      have hc := cellCheck_unfold B x C
      dsimp only at hc
      have hc14 : Aperture.PRA.F (at2 (checkInfoPR B) x C) =
          pairN (if cellOkM B (fieldM x 3) C = O ∧
            (if (if cellTyM B (fieldM x 3) C = sPosM (fieldM (cellTyM B (fieldM x 3) C) 1) then (O : M) else Z) = O ∧
              (if zigEndM rootBetaPR (fieldM x 2) (fieldM (cellTyM B (fieldM x 3) C) 1) =
                  pairN O (fieldM x 1) then (O : M) else Z) = O then (O : M) else Z) = O then O else Z)
            (sPosM (fieldM x 1)) := by
        rw [hc, h14]; peel_tag
      have hok3 : cellOkM B (fieldM x 3) C = O := by
        have : cellOkM B x C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
          unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
        rw [this, hc14, fstPair] at hx
        exact (ite_one_iff.mp hx).1
      have hty_inner : cellTyM B (fieldM x 3) C = sPosM (fieldM (cellTyM B (fieldM x 3) C) 1) ∧
          zigOk rootBetaPR (fieldM x 2) (fieldM (cellTyM B (fieldM x 3) C) 1) (fieldM x 1) := by
        have : cellOkM B x C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
          unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
        rw [this, hc14, fstPair] at hx
        obtain ⟨_, rest⟩ := ite_one_iff.mp hx
        obtain ⟨a, b⟩ := ite_one_iff.mp rest
        exact ⟨ite_one_iff.mp a, ite_one_iff.mp b⟩
      have htyx : cellTyM B x C = sPosM (fieldM x 1) := by
        have : cellTyM B x C = G (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
          unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]
        rw [this, hc14, sndPair]
      have hprx : cellPriceM B x = cellPriceM B (fieldM x 3) := by
        rw [cellPriceM_unfold, h14]; peel_tag
      have ih3 := (hq (fieldM x 3)).mp (ih (fieldM x 3) hlt3) hok3
      obtain ⟨r1, r2, r3, r4, r5, _⟩ := ih3
      have hhd : stripHeadM x = stripHeadM (fieldM x 3) := by rw [stripHeadM, hu, fstPair]
      have hzg : stripZigM x = app (stripZigM (fieldM x 3)) (fieldM x 2) := by rw [stripZigM, hu, sndPair]
      rw [hhd, hzg, hprx]
      refine ⟨r1, r2, r3, r4, ?_, ?_⟩
      · intro _
        obtain ⟨hp1, hp2⟩ := r5 hty_inner.1
        refine ⟨hp1, ?_⟩
        rw [htyx, sPosM, fieldM_node1_1]
        exact zigOk_append hp2 hty_inner.2
      · intro hneg
        rw [htyx] at hneg
        have := congrArg (fun u => fieldM u 0) hneg
        rw [sPosM, sNegM, fieldM_node1_0, fieldM_node1_0] at this
        exact False.elim (lit_ne (by decide) this)
    · by_cases h15 : fieldM x 0 = lit 15
      · rw [ite_eq_right h14, ite_eq_left h15] at hu
        have hnz : x ≠ Z := nz_of_field0_ne_zero (by rw [h15, ← lit_zero]; exact lit_ne (by decide))
        have hlt3 : fieldM x 3 <ₚ x := fieldM_lt_any hnz 3
        have hc := cellCheck_unfold B x C
        dsimp only at hc
        have hc15 : Aperture.PRA.F (at2 (checkInfoPR B) x C) =
            pairN (if cellOkM B (fieldM x 3) C = O ∧
              (if (if cellTyM B (fieldM x 3) C = sNegM (fieldM (cellTyM B (fieldM x 3) C) 1) then (O : M) else Z) = O ∧
                (if zigEndM rootBetaPR (fieldM x 2) (fieldM (cellTyM B (fieldM x 3) C) 1) =
                    pairN O (fieldM x 1) then (O : M) else Z) = O then (O : M) else Z) = O then O else Z)
              (sNegM (fieldM x 1)) := by
          rw [hc, h15]; peel_tag
        have hok3 : cellOkM B (fieldM x 3) C = O := by
          have : cellOkM B x C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
            unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
          rw [this, hc15, fstPair] at hx
          exact (ite_one_iff.mp hx).1
        have hty_inner : cellTyM B (fieldM x 3) C = sNegM (fieldM (cellTyM B (fieldM x 3) C) 1) ∧
            zigOk rootBetaPR (fieldM x 2) (fieldM (cellTyM B (fieldM x 3) C) 1) (fieldM x 1) := by
          have : cellOkM B x C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
            unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
          rw [this, hc15, fstPair] at hx
          obtain ⟨_, rest⟩ := ite_one_iff.mp hx
          obtain ⟨a, b⟩ := ite_one_iff.mp rest
          exact ⟨ite_one_iff.mp a, ite_one_iff.mp b⟩
        have htyx : cellTyM B x C = sNegM (fieldM x 1) := by
          have : cellTyM B x C = G (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := by
            unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]
          rw [this, hc15, sndPair]
        have hprx : cellPriceM B x = cellPriceM B (fieldM x 3) := by
          rw [cellPriceM_unfold, h15]; peel_tag
        have ih3 := (hq (fieldM x 3)).mp (ih (fieldM x 3) hlt3) hok3
        obtain ⟨r1, r2, r3, r4, _, r6⟩ := ih3
        have hhd : stripHeadM x = stripHeadM (fieldM x 3) := by rw [stripHeadM, hu, fstPair]
        have hzg : stripZigM x = app (stripZigM (fieldM x 3)) (fieldM x 2) := by rw [stripZigM, hu, sndPair]
        rw [hhd, hzg, hprx]
        refine ⟨r1, r2, r3, r4, ?_, ?_⟩
        · intro hpos
          rw [htyx] at hpos
          have := congrArg (fun u => fieldM u 0) hpos
          rw [sNegM, sPosM, fieldM_node1_0, fieldM_node1_0] at this
          exact False.elim (lit_ne (by decide) this)
        · intro _
          obtain ⟨hn1, hn2⟩ := r6 hty_inner.1
          refine ⟨hn1, ?_⟩
          rw [htyx, sNegM, fieldM_node1_1]
          exact zigOk_append hn2 hty_inner.2
      · rw [ite_eq_right h14, ite_eq_right h15] at hu
        have hhd : stripHeadM x = x := by rw [stripHeadM, hu, fstPair]
        have hzg : stripZigM x = Z := by rw [stripZigM, hu, sndPair]
        rw [hhd, hzg]
        exact ⟨hx, h14, h15, rfl,
          fun hp => ⟨hp, zigOk_nil rootBetaPR _⟩,
          fun hn => ⟨hn, zigOk_nil rootBetaPR _⟩⟩) w
  exact (hq w).mp hall hok

/-! ### Exact constructor check lemmas for `Cell`, `Kont`, `Line`, and `kontDebtM` -/

private theorem cellOk_eq (w C : M) :
    cellOkM B w C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) w C)) := by
  unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]

private theorem cellTy_eq (w C : M) :
    cellTyM B w C = G (Aperture.PRA.F (at2 (checkInfoPR B) w C)) := by
  unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]

private theorem kontOk_eq (w C : M) :
    kontOkM B w C = Aperture.PRA.F (G (G (at2 (checkInfoPR B) w C))) := by
  unfold kontOkM kontOkPR at2; rw [oneE, oneE, oneE, fE, gE, gE]

private theorem kontTy_eq (w C : M) :
    kontTyM B w C = G (G (G (at2 (checkInfoPR B) w C))) := by
  unfold kontTyM kontTyPR at2; rw [oneE, oneE, oneE, gE, gE, gE]

theorem cellCheck_clos (a F c g C : M)
    (hc : at2 B.codeOk c (consN (sNegM a) F) = O) (hg : envOkM B g C = O) (hty : envTyM B g C = F) :
    cellOkM B (cClosM (consN (sNegM a) F) c g) C = O ∧
    cellTyM B (cClosM (consN (sNegM a) F) c g) C = sPosM a := by
  have hu := cellCheck_unfold B (cClosM (consN (sNegM a) F) c g) C
  rw [cellOk_eq, cellTy_eq, hu, cClosM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; rw [fstPair, sndPair, headCons, tailCons]
  have hnz : (if consN (sNegM a) F = Z then (Z : M) else O) = O :=
    ite_eq_right (Equations.nz _)
  have hfn : fieldM (sNegM a) 1 = a := fieldM_node1_1 18 a
  simp only [hfn, hnz, ite_one_iff, hc, hg, hty, and_self]

theorem cellCheck_pair (u v a b C : M)
    (hu : cellOkM B u C = O) (hv : cellOkM B v C = O)
    (htu : cellTyM B u C = sPosM a) (htv : cellTyM B v C = sPosM b) :
    cellOkM B (cPairM u v) C = O ∧ cellTyM B (cPairM u v) C = sPosM (eConjM a b) := by
  have hc := cellCheck_unfold B (cPairM u v) C
  rw [cellOk_eq, cellTy_eq, hc, cPairM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; rw [fstPair, sndPair, htu, htv]
  simp only [sPosM, fieldM_node1_1, ite_one_iff, hu, hv, and_self]

theorem cellCheck_split (a b F c g C : M)
    (hc : at2 B.codeOk c (consN (sPosM a) (consN (sPosM b) F)) = O)
    (hg : envOkM B g C = O) (hty : envTyM B g C = F) :
    cellOkM B (cSplitM (consN (sPosM a) (consN (sPosM b) F)) c g) C = O ∧
    cellTyM B (cSplitM (consN (sPosM a) (consN (sPosM b) F)) c g) C = sNegM (eConjM a b) := by
  have hu := cellCheck_unfold B (cSplitM (consN (sPosM a) (consN (sPosM b) F)) c g) C
  rw [cellOk_eq, cellTy_eq, hu, cSplitM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; rw [fstPair, sndPair, headCons, tailCons, headCons, tailCons]
  have hnz1 : (if consN (sPosM a) (consN (sPosM b) F) = Z then (Z : M) else O) = O :=
    ite_eq_right (Equations.nz _)
  have hnz2 : (if consN (sPosM b) F = Z then (Z : M) else O) = O :=
    ite_eq_right (Equations.nz _)
  have ha : fieldM (sPosM a) 1 = a := fieldM_node1_1 17 a
  have hb : fieldM (sPosM b) 1 = b := fieldM_node1_1 17 b
  simp only [ha, hb, hnz1, hnz2, ite_one_iff, hc, hg, hty, and_self]

theorem cellCheck_family (s n a F c g C : M)
    (hfr : at2 B.freshOk (pairN s n) (pairN a F) = O)
    (hc : at2 B.codeOk c (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O)
    (hg : envOkM B g C = O) (hty : envTyM B g C = F) :
    cellOkM B (cFamilyM s n a F c g) C = O ∧
    cellTyM B (cFamilyM s n a F c g) C = sPosM (eAllM s a) := by
  have hu := cellCheck_unfold B (cFamilyM s n a F c g) C
  rw [cellOk_eq, cellTy_eq, hu, cFamilyM, fieldM_node6_0, fieldM_node6_1, fieldM_node6_2,
    fieldM_node6_3, fieldM_node6_4, fieldM_node6_5, fieldM_node6_6]
  peel_tag; rw [fstPair, sndPair]
  simp only [ite_one_iff, hfr, hc, hg, hty, and_self]

theorem cellCheck_deny (q a C : M) (hq : cellOkM B q C = O) (ht : cellTyM B q C = sNegM a) :
    cellOkM B (cDenyM q) C = O ∧ cellTyM B (cDenyM q) C = sPosM (eNegM a) := by
  have hu := cellCheck_unfold B (cDenyM q) C
  rw [cellOk_eq, cellTy_eq, hu, cDenyM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sNegM, fieldM_node1_1, ite_one_iff, hq, and_self]

theorem cellCheck_affirm (p a C : M) (hp : cellOkM B p C = O) (ht : cellTyM B p C = sPosM a) :
    cellOkM B (cAffirmM p) C = O ∧ cellTyM B (cAffirmM p) C = sNegM (eNegM a) := by
  have hu := cellCheck_unfold B (cAffirmM p) C
  rw [cellOk_eq, cellTy_eq, hu, cAffirmM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sPosM, fieldM_node1_1, ite_one_iff, hp, and_self]

theorem cellCheck_negOut (p a C : M) (hp : cellOkM B p C = O) (ht : cellTyM B p C = sPosM (eNegM a)) :
    cellOkM B (cNegOutM p) C = O ∧ cellTyM B (cNegOutM p) C = sNegM a := by
  have hu := cellCheck_unfold B (cNegOutM p) C
  rw [cellOk_eq, cellTy_eq, hu, cNegOutM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sPosM, eNegM, fieldM_node1_1, ite_one_iff, hp, and_self]

theorem cellCheck_posOut (q a C : M) (hq : cellOkM B q C = O) (ht : cellTyM B q C = sNegM (eNegM a)) :
    cellOkM B (cPosOutM q) C = O ∧ cellTyM B (cPosOutM q) C = sPosM a := by
  have hu := cellCheck_unfold B (cPosOutM q) C
  rw [cellOk_eq, cellTy_eq, hu, cPosOutM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sNegM, eNegM, fieldM_node1_1, ite_one_iff, hq, and_self]

theorem cellCheck_specOut (s a t p C : M)
    (hp : cellOkM B p C = O) (ht : cellTyM B p C = sPosM (eAllM s a)) (htm : at2 B.termOk s t = O) :
    cellOkM B (cSpecOutM t p) C = O ∧
    cellTyM B (cSpecOutM t p) C = sPosM (at2 plugPR (pairN a Z) t) := by
  have hu := cellCheck_unfold B (cSpecOutM t p) C
  rw [cellOk_eq, cellTy_eq, hu, cSpecOutM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sPosM, fieldM_node1_1, eAllM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hp, htm, and_self]

theorem cellCheck_request (s a t q C : M)
    (htm : at2 B.termOk s t = O) (hq : cellOkM B q C = O)
    (ht : cellTyM B q C = sNegM (at2 plugPR (pairN a Z) t)) :
    cellOkM B (cRequestM s a t q) C = O ∧ cellTyM B (cRequestM s a t q) C = sNegM (eAllM s a) := by
  have hu := cellCheck_unfold B (cRequestM s a t q) C
  rw [cellOk_eq, cellTy_eq, hu, cRequestM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2,
    fieldM_node4_3, fieldM_node4_4]
  peel_tag; rw [fstPair, sndPair]
  simp only [ite_one_iff, htm, hq, ht, and_self]

theorem cellCheck_line (d C : M) (hd : lineCheckM d C = O) :
    cellOkM B (cLineM d) C = O ∧
    cellTyM B (cLineM d) C = sPosM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) := by
  have hu := cellCheck_unfold B (cLineM d) C
  rw [cellOk_eq, cellTy_eq, hu, cLineM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair]
  exact ⟨hd, rfl⟩

theorem cellCheck_takeLine (j C : M) (hj : kontOkM B j C = O) :
    cellOkM B (cTakeLineM j) C = O ∧
    cellTyM B (cTakeLineM j) C = sNegM (eEqM (Aperture.PRA.F (kontTyM B j C)) (G (kontTyM B j C))) := by
  have hu := cellCheck_unfold B (cTakeLineM j) C
  rw [cellOk_eq, cellTy_eq, hu, cTakeLineM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair]
  exact ⟨hj, rfl⟩

theorem cellCheck_stop (C : M) :
    cellOkM B cStopM C = O ∧ cellTyM B cStopM C = sNegM eBotM := by
  have hu := cellCheck_unfold B cStopM C
  rw [cellOk_eq, cellTy_eq, hu, cStopM, fieldM_node0_0]
  peel_tag; rw [fstPair, sndPair]
  exact ⟨rfl, rfl⟩

theorem cellCheck_castP (a b z p C : M)
    (hp : cellOkM B p C = O) (ht : cellTyM B p C = sPosM a) (hz : zigOk rootBetaPR z a b) :
    cellOkM B (cCastPM b z p) C = O ∧ cellTyM B (cCastPM b z p) C = sPosM b := by
  have hu := cellCheck_unfold B (cCastPM b z p) C
  rw [cellOk_eq, cellTy_eq, hu, cCastPM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; rw [fstPair, sndPair, ht]
  have hz' : zigEndM rootBetaPR z a = pairN O b := hz
  simp only [sPosM, fieldM_node1_1, ite_one_iff, hp, hz', and_self]

theorem cellCheck_castN (a b z q C : M)
    (hq : cellOkM B q C = O) (ht : cellTyM B q C = sNegM a) (hz : zigOk rootBetaPR z a b) :
    cellOkM B (cCastNM b z q) C = O ∧ cellTyM B (cCastNM b z q) C = sNegM b := by
  have hu := cellCheck_unfold B (cCastNM b z q) C
  rw [cellOk_eq, cellTy_eq, hu, cCastNM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; rw [fstPair, sndPair, ht]
  have hz' : zigEndM rootBetaPR z a = pairN O b := hz
  simp only [sNegM, fieldM_node1_1, ite_one_iff, hq, hz', and_self]

/-! ### `Kont` constructor check lemmas -/

theorem kontCheck_use (q x y C : M)
    (hq : cellOkM B q C = O) (ht : cellTyM B q C = sNegM (eEqM x y)) :
    kontOkM B (kUseM q) C = O ∧ kontTyM B (kUseM q) C = pairN x y := by
  have hu := kontCheck_unfold B (show kUseM q ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kUseM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, ht]
  simp only [sNegM, fieldM_node1_1, eEqM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hq, and_self]

theorem kontCheck_refute (x C : M) :
    kontOkM B (kRefuteM x) C = O ∧ kontTyM B (kRefuteM x) C = pairN (eSuccM x) eZeroM := by
  have hu := kontCheck_unfold B (show kRefuteM x ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kRefuteM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair]
  exact ⟨rfl, rfl⟩

theorem kontCheck_sym (t x y C : M) (ht : kontOkM B t C = O) (hty : kontTyM B t C = pairN x y) :
    kontOkM B (kSymM t) C = O ∧ kontTyM B (kSymM t) C = pairN y x := by
  have hu := kontCheck_unfold B (show kSymM t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kSymM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, hty, fstPair, sndPair]
  exact ⟨ht, rfl⟩

theorem kontCheck_succ (t x y C : M)
    (ht : kontOkM B t C = O) (hty : kontTyM B t C = pairN (eSuccM x) (eSuccM y)) :
    kontOkM B (kSuccM t) C = O ∧ kontTyM B (kSuccM t) C = pairN x y := by
  have hu := kontCheck_unfold B (show kSuccM t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kSuccM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, hty, fstPair, sndPair]
  simp only [eSuccM, fieldM_node1_1, ite_one_iff, ht, and_self]

theorem kontCheck_inj (t x y C : M) (ht : kontOkM B t C = O) (hty : kontTyM B t C = pairN x y) :
    kontOkM B (kInjM t) C = O ∧ kontTyM B (kInjM t) C = pairN (eSuccM x) (eSuccM y) := by
  have hu := kontCheck_unfold B (show kInjM t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kInjM, fieldM_node1_0, fieldM_node1_1]
  peel_tag; rw [fstPair, sndPair, hty, fstPair, sndPair]
  exact ⟨ht, rfl⟩

theorem kontCheck_transL (d F g t x y z C : M)
    (hd : at2 checkPR d F = O) (hed : lineEndsM d = pairN y z)
    (hg : envOkM B g C = O) (hgt : envTyM B g C = F)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN x z) :
    kontOkM B (kTransLM d F g t) C = O ∧ kontTyM B (kTransLM d F g t) C = pairN x y := by
  have hu := kontCheck_unfold B (show kTransLM d F g t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kTransLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2,
    fieldM_node4_3, fieldM_node4_4]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [ite_one_iff, hd, hg, hgt, ht, and_self]

theorem kontCheck_transR (d t x y z C : M)
    (hd : lineCheckM d C = O) (hed : lineEndsM d = pairN x y)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN x z) :
    kontOkM B (kTransRM d t) C = O ∧ kontTyM B (kTransRM d t) C = pairN y z := by
  have hu := kontCheck_unfold B (show kTransRM d t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kTransRM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [ite_one_iff, hd, ht, and_self]

theorem kontCheck_addL (d F g t a1 b1 a2 b2 C : M)
    (hd : at2 checkPR d F = O) (hed : lineEndsM d = pairN a2 b2)
    (hg : envOkM B g C = O) (hgt : envTyM B g C = F)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN (eAddM a1 a2) (eAddM b1 b2)) :
    kontOkM B (kAddLM d F g t) C = O ∧ kontTyM B (kAddLM d F g t) C = pairN a1 b1 := by
  have hu := kontCheck_unfold B (show kAddLM d F g t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kAddLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2,
    fieldM_node4_3, fieldM_node4_4]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [eAddM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hd, hg, hgt, ht, and_self]

theorem kontCheck_addR (d t a1 b1 a2 b2 C : M)
    (hd : lineCheckM d C = O) (hed : lineEndsM d = pairN a1 b1)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN (eAddM a1 a2) (eAddM b1 b2)) :
    kontOkM B (kAddRM d t) C = O ∧ kontTyM B (kAddRM d t) C = pairN a2 b2 := by
  have hu := kontCheck_unfold B (show kAddRM d t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kAddRM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [eAddM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hd, ht, and_self]

theorem kontCheck_mulL (d F g t a1 b1 a2 b2 C : M)
    (hd : at2 checkPR d F = O) (hed : lineEndsM d = pairN a2 b2)
    (hg : envOkM B g C = O) (hgt : envTyM B g C = F)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN (eMulM a1 a2) (eMulM b1 b2)) :
    kontOkM B (kMulLM d F g t) C = O ∧ kontTyM B (kMulLM d F g t) C = pairN a1 b1 := by
  have hu := kontCheck_unfold B (show kMulLM d F g t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kMulLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2,
    fieldM_node4_3, fieldM_node4_4]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [eMulM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hd, hg, hgt, ht, and_self]

theorem kontCheck_mulR (d t a1 b1 a2 b2 C : M)
    (hd : lineCheckM d C = O) (hed : lineEndsM d = pairN a1 b1)
    (ht : kontOkM B t C = O) (htt : kontTyM B t C = pairN (eMulM a1 a2) (eMulM b1 b2)) :
    kontOkM B (kMulRM d t) C = O ∧ kontTyM B (kMulRM d t) C = pairN a2 b2 := by
  have hu := kontCheck_unfold B (show kMulRM d t ≠ Z from Equations.nz _) C
  rw [kontOk_eq, kontTy_eq, hu, kMulRM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; rw [fstPair, sndPair, hed, htt, fstPair, sndPair, fstPair, sndPair]
  simp only [eMulM, fieldM_node2_1, fieldM_node2_2, ite_one_iff, hd, ht, and_self]

end Machine

end StockSponsor.PRA.Anchored.Run

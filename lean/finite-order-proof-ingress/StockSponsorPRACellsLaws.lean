import StockSponsorPRACells

/-!
**Search terms** · arbitrary PRA model | cellPriceM unfolding | envPriceM |
kontPriceM | kontDebtM | cellOkM | envOkM | kontOkM | seatsCellsM |
ambient badRoof monotonicity | checkInfo_cons_C | recursive line equations

Proves in every PRA model `[Ops M] [Model M]`:
1. Recursive unfolding equations (free of `tablePR`/`tableAt`) for `lineSlotsM`,
   `lineDebtM`, `lineEndsM`, and `lineCheckM`.
2. Recursive unfolding and constructor equations for `cellPriceM`, `envPriceM`,
   `kontPriceM`, and `kontDebtM`, plus `envPriceM_eq_mapM`, `valAtM_envPriceM`,
   `envPriceM_selectRowsM`, and `envPriceM_seatsCells`.
3. Recursive unfolding and constructor equations for `cellOkM`/`cellTyM`,
   `envOkM`/`envTyM`, and `kontOkM`/`kontTyM`, plus `envOkM_len`, `envOkM_valAtM`,
   `envOkM_selectRowsM`, `envOkM_seatsCells`, and ambient bad-roof monotonicity
   `checkInfo_cons_C` (since `lift = id`, prices and debts are unchanged).
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (three tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawBad (rawBadPR)
open StockIndexedUnifiedPRRawPlug (plugPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### Elementary `consN` and `chooseZero` helpers -/

theorem lt_cons_head (a b : M) : a <ₚ consN a b := by
  have h := fieldM_lt_any (w := consN a b) (Equations.nz _) 0
  rwa [fieldM_cons_zero] at h

theorem lt_cons_tail (a b : M) : b <ₚ consN a b := leSucc (sndSmall a b)

theorem lit_eq_iff (a b : Nat) : ((lit a : M) = lit b) ↔ a = b :=
  ⟨fun h => Classical.byContradiction (fun ne => lit_ne ne h), fun h => h ▸ rfl⟩

theorem pendingLinesPR_eval (g q xs : M) : at3 pendingLinesPR g q xs = pendingLinesM g q xs := by
  unfold at3 pendingLinesPR pendingLinesM
  rw [oneE, twoE, pairE, Equations.proj, Equations.proj, Equations.proj, gE]; rfl

theorem head_lt_of_nz {w : M} (h : w ≠ Z) : Aperture.PRA.head w <ₚ w := by
  have hs := lt_cons_head (Aperture.PRA.head w) (tail w)
  rwa [cons_eta w h] at hs

theorem tail_lt_of_nz {w : M} (h : w ≠ Z) : tail w <ₚ w := by
  have hs := lt_cons_tail (Aperture.PRA.head w) (tail w)
  rwa [cons_eta w h] at hs

theorem nz_of_field0_ne_zero {w : M} (h : fieldM w 0 ≠ Z) : w ≠ Z :=
  fun ez => h (by rw [ez, fieldM_Z])

theorem chooseIte {k : Nat} (c z nz : PR k) (a : Fin k → M) :
    eval (chooseZero c z nz) a = if eval c a = Z then eval z a else eval nz a := by
  rw [chooseE]
  by_cases h : eval c a = Z
  · rw [h, condZ, ite_eq_left rfl]
  · rw [condNZ h, ite_eq_right h]

/-! ### `seatsCellsPR` -/

def seatsCellsPR : PR 1 := mapPR (pNode1 0 (.proj 0))
def seatsCellsM (C : M) : M := mapM (pNode1 0 (.proj 0)) C

theorem seatsCellsM_Z : seatsCellsM (Z : M) = Z := mapM_Z _

theorem seatsCellsM_cons (m C : M) :
    seatsCellsM (consN m C) = consN (cNeutralM m) (seatsCellsM C) := by
  rw [seatsCellsM, mapM_cons]; unfold at1; rw [pNode1E, Equations.proj]; rfl

/-! ### Recursive equations (table-free) for `lineSlotsM`, `lineDebtM`, `lineEndsM`, `lineCheckM` -/

theorem lineSlotsM_rec (d F : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    lineSlotsM d F =
      if t = lit 0 then consN (firstSlotM (sPosM (eEqM f1 f2)) F) Z
      else if t = lit 2 then lineSlotsM f1 F
      else if t = lit 3 then app (lineSlotsM f1 F) (lineSlotsM f2 F)
      else if t = lit 4 then lineSlotsM f1 F
      else if t = lit 5 then app (lineSlotsM f1 F) (lineSlotsM f2 F)
      else if t = lit 6 then app (lineSlotsM f1 F) (lineSlotsM f2 F)
      else if t = lit 7 then lineSlotsM f3 F
      else Z := by
  intro t f1 f2 f3
  rw [lineSlotsM_unfold]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableAtM lineSlotsStepPR F (fieldM_lt_any hnz 1),
      priorM_tableAtM lineSlotsStepPR F (fieldM_lt_any hnz 2),
      priorM_tableAtM lineSlotsStepPR F (fieldM_lt_any hnz 3)]
    rfl

theorem lineDebtM_rec (d : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    lineDebtM d =
      if t = lit 2 then lit 2 ⊕ₚ lineDebtM f1
      else if t = lit 3 then lit 3 ⊕ₚ (lineDebtM f1 ⊕ₚ lineDebtM f2)
      else if t = lit 4 then lit 2 ⊕ₚ lineDebtM f1
      else if t = lit 5 then lit 3 ⊕ₚ (lineDebtM f1 ⊕ₚ lineDebtM f2)
      else if t = lit 6 then lit 3 ⊕ₚ (lineDebtM f1 ⊕ₚ lineDebtM f2)
      else if t = lit 7 then lit 2 ⊕ₚ lineDebtM f3
      else O := by
  intro t f1 f2 f3
  rw [lineDebtM_unfold]
  by_cases hnz : d = Z
  · have ht0 : fieldM d 0 = lit 0 := by rw [hnz, fieldM_Z, lit_zero]
    have hne : ∀ n : Nat, n ≠ 0 → fieldM d 0 ≠ lit n := fun n hn e =>
      hn (lit_eq_iff n 0 |>.mp (e.symm.trans ht0))
    simp only [t, ite_eq_right (hne 2 (by decide)), ite_eq_right (hne 3 (by decide)),
      ite_eq_right (hne 4 (by decide)), ite_eq_right (hne 5 (by decide)),
      ite_eq_right (hne 6 (by decide)), ite_eq_right (hne 7 (by decide))]
  · rw [priorM_tableM lineDebtStepPR (fieldM_lt_any hnz 1),
      priorM_tableM lineDebtStepPR (fieldM_lt_any hnz 2),
      priorM_tableM lineDebtStepPR (fieldM_lt_any hnz 3)]
    rfl

theorem lineEndsM_rec (d : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let e1 := lineEndsM f1
    let e2 := lineEndsM f2
    lineEndsM d =
      if t = lit 0 then pairN f1 f2
      else if t = lit 1 then pairN f1 f1
      else if t = lit 2 then pairN (G e1) (Aperture.PRA.F e1)
      else if t = lit 3 then pairN (Aperture.PRA.F e1) (G e2)
      else if t = lit 4 then pairN (eSuccM (Aperture.PRA.F e1)) (eSuccM (G e1))
      else if t = lit 5 then
        pairN (eAddM (Aperture.PRA.F e1) (Aperture.PRA.F e2)) (eAddM (G e1) (G e2))
      else if t = lit 6 then
        pairN (eMulM (Aperture.PRA.F e1) (Aperture.PRA.F e2)) (eMulM (G e1) (G e2))
      else if t = lit 7 then pairN f1 f2
      else if t = lit 8 then pairN (eAddM f1 eZeroM) f1
      else if t = lit 9 then pairN (eAddM f1 (eSuccM f2)) (eSuccM (eAddM f1 f2))
      else if t = lit 10 then pairN (eMulM f1 eZeroM) eZeroM
      else if t = lit 11 then pairN (eMulM f1 (eSuccM f2)) (eAddM (eMulM f1 f2) f1)
      else Z := by
  intro t f1 f2 e1 e2
  rw [lineEnds_unfold]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableM lineEndsStep (fieldM_lt_any hnz 1),
      priorM_tableM lineEndsStep (fieldM_lt_any hnz 2)]
    rfl

theorem lineCheckM_rec (d C : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    lineCheckM d C =
      if t = lit 0 then memM (sPosM (eEqM f1 f2)) C
      else if t = lit 1 then O
      else if t = lit 2 then lineCheckM f1 C
      else if t = lit 3 then
        if lineCheckM f1 C = O ∧
            (if lineCheckM f2 C = O ∧
              (if G (lineEndsM f1) = Aperture.PRA.F (lineEndsM f2) then (O : M) else Z) = O
            then (O : M) else Z) = O
        then O else Z
      else if t = lit 4 then lineCheckM f1 C
      else if t = lit 5 then
        if lineCheckM f1 C = O ∧ lineCheckM f2 C = O then O else Z
      else if t = lit 6 then
        if lineCheckM f1 C = O ∧ lineCheckM f2 C = O then O else Z
      else if t = lit 7 then
        if lineCheckM f3 C = O ∧
            (if lineEndsM f3 = pairN (eSuccM f1) (eSuccM f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 8 then O
      else if t = lit 9 then O
      else if t = lit 10 then O
      else if t = lit 11 then O
      else Z := by
  intro t f1 f2 f3
  rw [lineCheck_unfold]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : d ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableAtM lineCheckStep C (fieldM_lt_any hnz 1),
      priorM_tableAtM lineCheckStep C (fieldM_lt_any hnz 2),
      priorM_tableAtM lineCheckStep C (fieldM_lt_any hnz 3)]
    rfl

/-! ### `priceInfoPR` (`cellPriceM`, `envPriceM`, `kontPriceM`) and `kontDebtM` unfolding -/

section Machine
variable (B : CodeBackend)

private theorem priceInfo_step_eval (w : M) :
    at1 (priceInfoPR B) w = at2 (priceInfoStepPR B) w (at1 (tablePR (priceInfoStepPR B)) w) := by
  rw [priceInfoPR, appendPR_eq]

private theorem cellPrice_of_info (w : M) : cellPriceM B w = Aperture.PRA.F (at1 (priceInfoPR B) w) := by
  unfold cellPriceM cellPricePR at1; rw [oneE, fE]

private theorem envPrice_of_info (w : M) :
    envPriceM B w = Aperture.PRA.F (G (at1 (priceInfoPR B) w)) := by
  unfold envPriceM envPricePR at1; rw [oneE, oneE, fE, gE]

private theorem kontPrice_of_info (w : M) :
    kontPriceM B w = G (G (at1 (priceInfoPR B) w)) := by
  unfold kontPriceM kontPricePR at1; rw [oneE, oneE, gE, gE]

theorem cellPriceM_unfold (w : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1; let f2 := fieldM w 2; let f3 := fieldM w 3
    let f4 := fieldM w 4; let f5 := fieldM w 5; let f6 := fieldM w 6
    cellPriceM B w =
      if t = lit 0 then deskM f1
      else if t = lit 1 then valFnM (at1 B.codePlan f2) (envPriceM B f3)
      else if t = lit 2 then outVM (valPairM (cellPriceM B f1) (cellPriceM B f2))
      else if t = lit 3 then valFnM (planSplitM (at1 B.codePlan f2)) (envPriceM B f3)
      else if t = lit 4 then outVM (valFnM (at1 B.codePlan f5) (envPriceM B f6))
      else if t = lit 5 then outVM (cellPriceM B f1)
      else if t = lit 6 then firstVM (cellPriceM B f1)
      else if t = lit 7 then negOutVM (cellPriceM B f1)
      else if t = lit 8 then posOutVM (cellPriceM B f1)
      else if t = lit 9 then selectVM (cellPriceM B f2)
      else if t = lit 10 then requestVM (cellPriceM B f4)
      else if t = lit 11 then outVM valUnitM
      else if t = lit 12 then kontPriceM B f1
      else if t = lit 13 then stopVM
      else if t = lit 14 then cellPriceM B f3
      else if t = lit 15 then cellPriceM B f3
      else Z := by
  intro t f1 f2 f3 f4 f5 f6
  rw [cellPrice_of_info, priceInfo_step_eval]
  let tb := at1 (tablePR (priceInfoStepPR B)) w
  change Aperture.PRA.F (at2 (priceInfoStepPR B) w tb) = _
  unfold at2 priceInfoStepPR
  have hp0 : push w (push tb Fin.elim0) 0 = w := rfl
  have hp1 : push w (push tb Fin.elim0) 1 = tb := rfl
  rw [pairE, fstPair]
  simp only [pMatchIte, pNode2E, pNode1E, push_model, oneE, priorE, fieldE,
    Equations.proj, Equations.zero, hp0, hp1, fE, gE]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : w ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    have hr : ∀ i : Nat, valAtM (w ⊖ₚ S (fieldM w i)) tb = at1 (priceInfoPR B) (fieldM w i) :=
      fun i => priorM_tableM (priceInfoStepPR B) (fieldM_lt_any hnz i)
    rw [hr 1, hr 2, hr 3, hr 4, hr 6]
    simp only [← cellPrice_of_info, ← envPrice_of_info, ← kontPrice_of_info]
    -- Reduce the fixed Bill combinator PR expressions
    have hs : eval (sendPR (k := 2)) (push w (push tb Fin.elim0)) = sendM := by
      unfold sendPR sendM; simp only [pNode2E, pNode1E, incE, Equations.zero]; rfl
    have ht : eval (takePR (k := 2)) (push w (push tb Fin.elim0)) = takeM := by
      unfold takePR takeM; simp only [pNode2E, pNode1E, incE, Equations.zero]; rfl
    have hdo : eval (denyOutPR (k := 2)) (push w (push tb Fin.elim0)) = denyOutM := by
      unfold denyOutPR denyOutM sendPR takePR; simp only [pNode2E, pNode1E, incE, Equations.zero]; rfl
    have hao : eval (affirmOutPR (k := 2)) (push w (push tb Fin.elim0)) = affirmOutM := by
      unfold affirmOutPR affirmOutM sendPR; simp only [pNode2E, pNode1E, incE, Equations.zero]; rfl
    have hsb : eval (selectBodyPR (k := 2)) (push w (push tb Fin.elim0)) = selectBodyM := by
      unfold selectBodyPR selectBodyM sendPR; simp only [pNode2E, pNode1E, incE, Equations.zero]; rfl
    have hst : eval (stopVPR (k := 2)) (push w (push tb Fin.elim0)) = stopVM := by
      unfold stopVPR stopVM; simp only [pNode2E, pNode0E, push_model, Equations.zero]; rfl
    rw [hs, ht, hdo, hao, hsb, hst]
    rfl

theorem cellPriceM_neutral (m : M) : cellPriceM B (cNeutralM m) = deskM m := by
  rw [cellPriceM_unfold, cNeutralM, fieldM_node1_0, fieldM_node1_1]; simp only [lit_eq_iff]; rfl

theorem cellPriceM_clos (F c g : M) :
    cellPriceM B (cClosM F c g) = valFnM (at1 B.codePlan c) (envPriceM B g) := by
  rw [cellPriceM_unfold, cClosM, fieldM_node3_0, fieldM_node3_2, fieldM_node3_3]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_pair (u v : M) :
    cellPriceM B (cPairM u v) = outVM (valPairM (cellPriceM B u) (cellPriceM B v)) := by
  rw [cellPriceM_unfold, cPairM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_split (F c g : M) :
    cellPriceM B (cSplitM F c g) = valFnM (planSplitM (at1 B.codePlan c)) (envPriceM B g) := by
  rw [cellPriceM_unfold, cSplitM, fieldM_node3_0, fieldM_node3_2, fieldM_node3_3]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_family (s n a F c g : M) :
    cellPriceM B (cFamilyM s n a F c g) = outVM (valFnM (at1 B.codePlan c) (envPriceM B g)) := by
  rw [cellPriceM_unfold, cFamilyM, fieldM_node6_0, fieldM_node6_5, fieldM_node6_6]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_deny (q : M) : cellPriceM B (cDenyM q) = outVM (cellPriceM B q) := by
  rw [cellPriceM_unfold, cDenyM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_affirm (p : M) : cellPriceM B (cAffirmM p) = firstVM (cellPriceM B p) := by
  rw [cellPriceM_unfold, cAffirmM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_negOut (p : M) : cellPriceM B (cNegOutM p) = negOutVM (cellPriceM B p) := by
  rw [cellPriceM_unfold, cNegOutM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_posOut (q : M) : cellPriceM B (cPosOutM q) = posOutVM (cellPriceM B q) := by
  rw [cellPriceM_unfold, cPosOutM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_specOut (t p : M) : cellPriceM B (cSpecOutM t p) = selectVM (cellPriceM B p) := by
  rw [cellPriceM_unfold, cSpecOutM, fieldM_node2_0, fieldM_node2_2]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_request (s a t q : M) :
    cellPriceM B (cRequestM s a t q) = requestVM (cellPriceM B q) := by
  rw [cellPriceM_unfold, cRequestM, fieldM_node4_0, fieldM_node4_4]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_line (d : M) : cellPriceM B (cLineM d) = outVM valUnitM := by
  rw [cellPriceM_unfold, cLineM, fieldM_node1_0]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_takeLine (j : M) : cellPriceM B (cTakeLineM j) = kontPriceM B j := by
  rw [cellPriceM_unfold, cTakeLineM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_stop : cellPriceM B (cStopM : M) = stopVM := by
  rw [cellPriceM_unfold, cStopM, fieldM_node0_0]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_castP (b z p : M) : cellPriceM B (cCastPM b z p) = cellPriceM B p := by
  rw [cellPriceM_unfold, cCastPM, fieldM_node3_0, fieldM_node3_3]
  simp only [lit_eq_iff]; rfl

theorem cellPriceM_castN (b z q : M) : cellPriceM B (cCastNM b z q) = cellPriceM B q := by
  rw [cellPriceM_unfold, cCastNM, fieldM_node3_0, fieldM_node3_3]
  simp only [lit_eq_iff]; rfl

theorem envPriceM_Z : envPriceM B (Z : M) = Z := by
  rw [envPrice_of_info, priceInfo_step_eval]
  let tb := at1 (tablePR (priceInfoStepPR B)) (Z : M)
  change Aperture.PRA.F (G (at2 (priceInfoStepPR B) Z tb)) = Z
  unfold at2 priceInfoStepPR
  have hp0 : push (Z : M) (push tb Fin.elim0) 0 = Z := rfl
  rw [pairE, sndPair, pairE, fstPair, chooseE, Equations.proj, hp0, condZ, Equations.zero]

theorem envPriceM_cons (u g : M) :
    envPriceM B (consN u g) = consN (cellPriceM B u) (envPriceM B g) := by
  rw [envPrice_of_info, priceInfo_step_eval]
  let tb := at1 (tablePR (priceInfoStepPR B)) (consN u g)
  change Aperture.PRA.F (G (at2 (priceInfoStepPR B) (consN u g) tb)) = _
  unfold at2 priceInfoStepPR
  have hp0 : push (consN u g) (push tb Fin.elim0) 0 = consN u g := rfl
  have hp1 : push (consN u g) (push tb Fin.elim0) 1 = tb := rfl
  rw [pairE, sndPair, pairE, fstPair, chooseE, Equations.proj, hp0]
  change Aperture.PRA.cond (S (pairN u g)) _ _ = _
  rw [condS]
  simp only [push_model, oneE, priorE, headE, tailE, Equations.proj, hp0, hp1,
    headCons, tailCons, fE, gE]
  rw [priorM_tableM (priceInfoStepPR B) (lt_cons_head u g),
    priorM_tableM (priceInfoStepPR B) (lt_cons_tail u g)]
  rw [cellPrice_of_info, envPrice_of_info]; rfl

theorem envPriceM_eq_mapM (g : M) : envPriceM B g = mapM (cellPricePR B) g := by
  let f1 : PR 2 := one (envPricePR B) (.proj 0)
  let f2 : PR 2 := one (mapPR (cellPricePR B)) (.proj 0)
  have h1 : ∀ x : M, at2 f1 x Z = envPriceM B x := fun x => by
    unfold at2 f1; rw [oneE, Equations.proj]; rfl
  have h2 : ∀ x : M, at2 f2 x Z = mapM (cellPricePR B) x := fun x => by
    unfold at2 f2; rw [oneE, Equations.proj]; rfl
  have res := list_induction_eq f1 f2 Z
    (by rw [h1, h2, envPriceM_Z, mapM_Z])
    (fun a w ih => by rw [h1, h2] at ih ⊢; rw [envPriceM_cons, mapM_cons, ih]; rfl) g
  rwa [h1, h2] at res

theorem valAtM_envPriceM {g i : M} (hlt : i <ₚ at1 lenPR g) :
    valAtM i (envPriceM B g) = cellPriceM B (valAtM i g) := by
  rw [envPriceM_eq_mapM, valAtM_mapM (cellPricePR B) hlt]; rfl

theorem envPriceM_selectRowsM (is g : M)
    (hbounds : ∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR g) :
    envPriceM B (selectRowsM is g) = selectRowsM is (envPriceM B g) := by
  rw [envPriceM_eq_mapM, envPriceM_eq_mapM, mapM_selectRowsM (cellPricePR B) is g hbounds]

theorem envPriceM_seatsCells (C : M) : envPriceM B (seatsCellsM C) = seatsM C := by
  let f1 : PR 2 := one (envPricePR B) (one seatsCellsPR (.proj 0))
  let f2 : PR 2 := one seatsPR (.proj 0)
  have h1 : ∀ x : M, at2 f1 x Z = envPriceM B (seatsCellsM x) := fun x => by
    unfold at2 f1; rw [oneE, oneE, Equations.proj]; rfl
  have h2 : ∀ x : M, at2 f2 x Z = seatsM x := fun x => by
    unfold at2 f2; rw [oneE, Equations.proj]; rfl
  have res := list_induction_eq f1 f2 Z
    (by rw [h1, h2, seatsCellsM_Z, envPriceM_Z, seatsM, mapM_Z])
    (fun m xs ih => by
      rw [h1, h2] at ih ⊢
      rw [seatsCellsM_cons, envPriceM_cons, cellPriceM_neutral, seatsM, mapM_cons, ih]; rfl) C
  rwa [h1, h2] at res

theorem kontPriceM_unfold {w : M} (hnz : w ≠ Z) :
    let t := fieldM w 0
    let f1 := fieldM w 1; let f2 := fieldM w 2; let f3 := fieldM w 3; let f4 := fieldM w 4
    kontPriceM B w =
      if t = lit 0 then useLineVM (cellPriceM B f1)
      else if t = lit 1 then stopVM
      else if t = lit 2 then kontPriceM B f1
      else if t = lit 3 then kontPriceM B f1
      else if t = lit 4 then kontPriceM B f1
      else if t = lit 5 then pendingLinesM (envPriceM B f3) (kontPriceM B f4) (lineSlotsM f1 f2)
      else if t = lit 6 then kontPriceM B f2
      else if t = lit 7 then pendingLinesM (envPriceM B f3) (kontPriceM B f4) (lineSlotsM f1 f2)
      else if t = lit 8 then kontPriceM B f2
      else if t = lit 9 then pendingLinesM (envPriceM B f3) (kontPriceM B f4) (lineSlotsM f1 f2)
      else if t = lit 10 then kontPriceM B f2
      else Z := by
  intro t f1 f2 f3 f4
  rw [kontPrice_of_info, priceInfo_step_eval]
  let tb := at1 (tablePR (priceInfoStepPR B)) w
  change G (G (at2 (priceInfoStepPR B) w tb)) = _
  unfold at2 priceInfoStepPR
  have hp0 : push w (push tb Fin.elim0) 0 = w := rfl
  have hp1 : push w (push tb Fin.elim0) 1 = tb := rfl
  rw [pairE, sndPair, pairE, sndPair]
  simp only [pMatchIte, pNode2E, push_model, oneE, twoE, threeE, priorE, fieldE,
    Equations.proj, Equations.zero, hp0, hp1, fE, gE]
  have hr : ∀ i : Nat, valAtM (w ⊖ₚ S (fieldM w i)) tb = at1 (priceInfoPR B) (fieldM w i) :=
    fun i => priorM_tableM (priceInfoStepPR B) (fieldM_lt_any hnz i)
  rw [hr 1, hr 2, hr 3, hr 4]
  simp only [← cellPrice_of_info, ← envPrice_of_info, ← kontPrice_of_info]
  have hul : eval (useLinePR (k := 2)) (push w (push tb Fin.elim0)) = useLineM := by
    unfold useLinePR useLineM sendPR; simp only [pNode2E, pNode1E, pNode0E, incE, Equations.zero]; rfl
  have hst : eval (stopVPR (k := 2)) (push w (push tb Fin.elim0)) = stopVM := by
    unfold stopVPR stopVM; simp only [pNode2E, pNode0E, push_model, Equations.zero]; rfl
  rw [hul, hst]
  simp only [pendingLinesPR_eval]
  rfl

theorem kontPriceM_use (q : M) : kontPriceM B (kUseM q) = useLineVM (cellPriceM B q) := by
  rw [kontPriceM_unfold B (show kUseM q ≠ Z from Equations.nz _), kUseM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_refute (x : M) : kontPriceM B (kRefuteM x) = stopVM := by
  rw [kontPriceM_unfold B (show kRefuteM x ≠ Z from Equations.nz _), kRefuteM, fieldM_node1_0]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_sym (t : M) : kontPriceM B (kSymM t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kSymM t ≠ Z from Equations.nz _), kSymM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_succ (t : M) : kontPriceM B (kSuccM t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kSuccM t ≠ Z from Equations.nz _), kSuccM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_inj (t : M) : kontPriceM B (kInjM t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kInjM t ≠ Z from Equations.nz _), kInjM, fieldM_node1_0, fieldM_node1_1]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_transL (d F g t : M) :
    kontPriceM B (kTransLM d F g t) = pendingLinesM (envPriceM B g) (kontPriceM B t) (lineSlotsM d F) := by
  rw [kontPriceM_unfold B (show kTransLM d F g t ≠ Z from Equations.nz _),
    kTransLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_transR (d t : M) : kontPriceM B (kTransRM d t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kTransRM d t ≠ Z from Equations.nz _), kTransRM, fieldM_node2_0, fieldM_node2_2]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_addL (d F g t : M) :
    kontPriceM B (kAddLM d F g t) = pendingLinesM (envPriceM B g) (kontPriceM B t) (lineSlotsM d F) := by
  rw [kontPriceM_unfold B (show kAddLM d F g t ≠ Z from Equations.nz _),
    kAddLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_addR (d t : M) : kontPriceM B (kAddRM d t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kAddRM d t ≠ Z from Equations.nz _), kAddRM, fieldM_node2_0, fieldM_node2_2]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_mulL (d F g t : M) :
    kontPriceM B (kMulLM d F g t) = pendingLinesM (envPriceM B g) (kontPriceM B t) (lineSlotsM d F) := by
  rw [kontPriceM_unfold B (show kMulLM d F g t ≠ Z from Equations.nz _),
    kMulLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  simp only [lit_eq_iff]; rfl

theorem kontPriceM_mulR (d t : M) : kontPriceM B (kMulRM d t) = kontPriceM B t := by
  rw [kontPriceM_unfold B (show kMulRM d t ≠ Z from Equations.nz _), kMulRM, fieldM_node2_0, fieldM_node2_2]
  simp only [lit_eq_iff]; rfl

theorem kontDebtM_unfold (w : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1; let f2 := fieldM w 2; let f4 := fieldM w 4
    kontDebtM w =
      if t = lit 0 then O
      else if t = lit 1 then O
      else if t = lit 2 then S (kontDebtM f1)
      else if t = lit 3 then S (kontDebtM f1)
      else if t = lit 4 then S (kontDebtM f1)
      else if t = lit 5 then lit 2 ⊕ₚ (lineDebtM f1 ⊕ₚ kontDebtM f4)
      else if t = lit 6 then S (kontDebtM f2)
      else if t = lit 7 then lit 2 ⊕ₚ (lineDebtM f1 ⊕ₚ kontDebtM f4)
      else if t = lit 8 then S (kontDebtM f2)
      else if t = lit 9 then lit 2 ⊕ₚ (lineDebtM f1 ⊕ₚ kontDebtM f4)
      else if t = lit 10 then S (kontDebtM f2)
      else Z := by
  intro t f1 f2 f4
  rw [kontDebtM, kontDebtPR, appendPR_eq]
  let tb := at1 (tablePR kontDebtStepPR) w
  change at2 kontDebtStepPR w tb = _
  unfold at2 kontDebtStepPR
  have hp0 : push w (push tb Fin.elim0) 0 = w := rfl
  have hp1 : push w (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, addE, constN, const_model, oneE, priorE, fieldE, incE,
    Equations.proj, Equations.zero, hp0, hp1]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : w ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    rw [priorM_tableM kontDebtStepPR (fieldM_lt_any hnz 1),
      priorM_tableM kontDebtStepPR (fieldM_lt_any hnz 2),
      priorM_tableM kontDebtStepPR (fieldM_lt_any hnz 4)]
    rfl

/-! ### `checkInfoPR` (`cellOkM`/`cellTyM`, `envOkM`/`envTyM`, `kontOkM`/`kontTyM`) unfolding -/

private theorem checkInfo_step_eval (w C : M) :
    at2 (checkInfoPR B) w C = at3 (checkInfoStepPR B) w (at2 (tableAt (checkInfoStepPR B)) w C) C := by
  rw [checkInfoPR, appendAt_eq]

private theorem cellOk_of_info (w C : M) :
    cellOkM B w C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) w C)) := by
  unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]

private theorem cellTy_of_info (w C : M) :
    cellTyM B w C = G (Aperture.PRA.F (at2 (checkInfoPR B) w C)) := by
  unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]

private theorem envOk_of_info (w C : M) :
    envOkM B w C = Aperture.PRA.F (Aperture.PRA.F (G (at2 (checkInfoPR B) w C))) := by
  unfold envOkM envOkPR at2; rw [oneE, oneE, oneE, fE, fE, gE]

private theorem envTy_of_info (w C : M) :
    envTyM B w C = G (Aperture.PRA.F (G (at2 (checkInfoPR B) w C))) := by
  unfold envTyM envTyPR at2; rw [oneE, oneE, oneE, gE, fE, gE]

private theorem kontOk_of_info (w C : M) :
    kontOkM B w C = Aperture.PRA.F (G (G (at2 (checkInfoPR B) w C))) := by
  unfold kontOkM kontOkPR at2; rw [oneE, oneE, oneE, fE, gE, gE]

private theorem kontTy_of_info (w C : M) :
    kontTyM B w C = G (G (G (at2 (checkInfoPR B) w C))) := by
  unfold kontTyM kontTyPR at2; rw [oneE, oneE, oneE, gE, gE, gE]

theorem envInfo_Z (C : M) : envOkM B Z C = O ∧ envTyM B Z C = Z := by
  have hev : Aperture.PRA.F (G (at2 (checkInfoPR B) Z C)) = pairN O Z := by
    rw [checkInfo_step_eval]
    let tb := at2 (tableAt (checkInfoStepPR B)) Z C
    change Aperture.PRA.F (G (at3 (checkInfoStepPR B) Z tb C)) = _
    unfold at3 checkInfoStepPR
    have hp0 : push (Z : M) (push tb (push C Fin.elim0)) 0 = Z := rfl
    rw [pairE, sndPair, pairE, fstPair, chooseE, Equations.proj, hp0, condZ,
      pairE, incE, Equations.zero]; rfl
  rw [envOk_of_info, envTy_of_info, hev, fstPair, sndPair]; exact ⟨rfl, rfl⟩

theorem envOkM_Z (C : M) : envOkM B Z C = O := (envInfo_Z B C).1
theorem envTyM_Z (C : M) : envTyM B Z C = Z := (envInfo_Z B C).2

theorem envInfo_cons (u g C : M) :
    envOkM B (consN u g) C = (if cellOkM B u C = O ∧ envOkM B g C = O then O else Z) ∧
    envTyM B (consN u g) C = consN (cellTyM B u C) (envTyM B g C) := by
  have hev : Aperture.PRA.F (G (at2 (checkInfoPR B) (consN u g) C)) =
      pairN (if cellOkM B u C = O ∧ envOkM B g C = O then O else Z)
        (consN (cellTyM B u C) (envTyM B g C)) := by
    rw [checkInfo_step_eval]
    let tb := at2 (tableAt (checkInfoStepPR B)) (consN u g) C
    change Aperture.PRA.F (G (at3 (checkInfoStepPR B) (consN u g) tb C)) = _
    unfold at3 checkInfoStepPR
    have hp0 : push (consN u g) (push tb (push C Fin.elim0)) 0 = consN u g := rfl
    have hp1 : push (consN u g) (push tb (push C Fin.elim0)) 1 = tb := rfl
    rw [pairE, sndPair, pairE, fstPair, chooseE, Equations.proj, hp0]
    change Aperture.PRA.cond (S (pairN u g)) _ _ = _
    rw [condS]
    simp only [pairE, pAndE, push_model, oneE, priorE, headE, tailE, Equations.proj,
      hp0, hp1, headCons, tailCons, fE, gE]
    rw [priorM_tableAtM (checkInfoStepPR B) C (lt_cons_head u g),
      priorM_tableAtM (checkInfoStepPR B) C (lt_cons_tail u g)]
    rw [cellOk_of_info, cellTy_of_info, envOk_of_info, envTy_of_info]; rfl
  rw [envOk_of_info, envTy_of_info, hev, fstPair, sndPair]; exact ⟨rfl, rfl⟩

theorem envOkM_cons (u g C : M) :
    envOkM B (consN u g) C = O ↔ cellOkM B u C = O ∧ envOkM B g C = O := by
  rw [(envInfo_cons B u g C).1, ite_one_iff]

theorem envTyM_cons (u g C : M) :
    envTyM B (consN u g) C = consN (cellTyM B u C) (envTyM B g C) :=
  (envInfo_cons B u g C).2

theorem envOkM_len (g C : M) : at1 lenPR (envTyM B g C) = at1 lenPR g := by
  let f1 : PR 2 := one lenPR (two (envTyPR B) (.proj 0) (.proj 1))
  let f2 : PR 2 := one lenPR (.proj 0)
  have h1 : ∀ x : M, at2 f1 x C = at1 lenPR (envTyM B x C) := fun x => by
    unfold at2 f1; rw [oneE, twoE, Equations.proj, Equations.proj]; rfl
  have h2 : ∀ x : M, at2 f2 x C = at1 lenPR x := fun x => by
    unfold at2 f2; rw [oneE, Equations.proj]; rfl
  have res := list_induction_eq f1 f2 C
    (by rw [h1, h2, envTyM_Z, lenPR_Z])
    (fun a w ih => by
      rw [h1, h2] at ih ⊢
      rw [envTyM_cons, lenPR_cons, lenPR_cons, ih]) g
  rwa [h1, h2] at res

theorem envOkM_valAtM {g C i : M} (hok : envOkM B g C = O) (hlt : i <ₚ at1 lenPR g) :
    cellOkM B (valAtM i g) C = O ∧ cellTyM B (valAtM i g) C = valAtM i (envTyM B g C) := by
  have hstep : ∀ k : M, k ≤ₚ at1 lenPR g →
      envOkM B (run tailPR k g) C = O ∧
      envTyM B (run tailPR k g) C = run tailPR k (envTyM B g C) := by
    refine Model.induction (fun k => k ≤ₚ at1 lenPR g →
      envOkM B (run tailPR k g) C = O ∧
      envTyM B (run tailPR k g) C = run tailPR k (envTyM B g C))
      (by unfold LEq envOkM envTyM run; pra_matrix) ?_ ?_
    · intro _; rw [runZ, runZ]; exact ⟨hok, rfl⟩
    · intro k ih hSk
      have hk : k ≤ₚ at1 lenPR g := leTrans (leStep k) hSk
      obtain ⟨hk_ok, hk_ty⟩ := ih hk
      have hnz : run tailPR k g ≠ Z := run_tail_ne_zero hSk
      rw [runS, runS, tail_model, tail_model, ← hk_ty]
      conv => lhs; rw [← cons_eta (run tailPR k g) hnz, tailCons]
      rw [← cons_eta (run tailPR k g) hnz] at hk_ok
      obtain ⟨_, ht_ok⟩ := (envOkM_cons B _ _ C).mp hk_ok
      refine ⟨ht_ok, ?_⟩
      conv => rhs; rw [← cons_eta (run tailPR k g) hnz, envTyM_cons, tailCons]
  obtain ⟨hi_ok, hi_ty⟩ := hstep i (leTrans (leStep i) hlt)
  have hnz : run tailPR i g ≠ Z := run_tail_ne_zero hlt
  rw [← cons_eta (run tailPR i g) hnz] at hi_ok
  obtain ⟨hh_ok, _⟩ := (envOkM_cons B _ _ C).mp hi_ok
  refine ⟨hh_ok, ?_⟩
  rw [valAtM, valAtM, ← hi_ty]
  conv => rhs; rw [← cons_eta (run tailPR i g) hnz, envTyM_cons, headCons]

theorem envOkM_selectRowsM {is g C : M} (hok : envOkM B g C = O)
    (hbounds : ∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR g) :
    envOkM B (selectRowsM is g) C = O ∧
    envTyM B (selectRowsM is g) C = selectRowsM is (envTyM B g C) := by
  let L := at1 lenPR is
  have hwalk : ∀ j : M, j ≤ₚ L →
      let suf := run tailPR (L ⊖ₚ j) is
      envOkM B (selectRowsM suf g) C = O ∧
      envTyM B (selectRowsM suf g) C = selectRowsM suf (envTyM B g C) := by
    refine Model.induction (fun j => j ≤ₚ L →
      envOkM B (selectRowsM (run tailPR (L ⊖ₚ j) is) g) C = O ∧
      envTyM B (selectRowsM (run tailPR (L ⊖ₚ j) is) g) C =
        selectRowsM (run tailPR (L ⊖ₚ j) is) (envTyM B g C))
      (by unfold LEq envOkM envTyM selectRowsM run; pra_matrix) ?_ ?_
    · intro _; rw [subZ, run_tail_len, selectRowsM_Z, selectRowsM_Z]
      exact ⟨envOkM_Z B C, envTyM_Z B C⟩
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]
        conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k is ≠ Z := run_tail_ne_zero hSk_le
      obtain ⟨ih_ok, ih_ty⟩ := ih hj
      rw [hSk, runS, tail_model] at ih_ok ih_ty
      have hv := envOkM_valAtM B hok (hbounds k hSk_le)
      change cellOkM B (valAtM (Aperture.PRA.head (run tailPR k is)) g) C = O ∧
        cellTyM B (valAtM (Aperture.PRA.head (run tailPR k is)) g) C =
          valAtM (Aperture.PRA.head (run tailPR k is)) (envTyM B g C) at hv
      constructor
      · conv => lhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons]
        exact (envOkM_cons B _ _ C).mpr ⟨hv.1, ih_ok⟩
      · conv => lhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons, envTyM_cons]
        conv => rhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons]
        rw [hv.2, ih_ty]
  have hfin := hwalk L (leR L)
  rwa [subSelf, runZ] at hfin

theorem cellCheck_unfold (w C : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1; let f2 := fieldM w 2; let f3 := fieldM w 3
    let f4 := fieldM w 4; let f5 := fieldM w 5; let f6 := fieldM w 6
    let isP := fun s : M => if s = sPosM (fieldM s 1) then O else Z
    let isN := fun s : M => if s = sNegM (fieldM s 1) then O else Z
    let andM := fun a b : M => if a = O ∧ b = O then O else Z
    let eqM := fun a b : M => if a = b then O else Z
    Aperture.PRA.F (at2 (checkInfoPR B) w C) =
      if t = lit 0 then
        pairN (andM (memM f1 C) (if isP f1 = Z then isN f1 else O)) f1
      else if t = lit 1 then
        pairN (andM (if f1 = Z then Z else O)
          (andM (isN (Aperture.PRA.head f1))
          (andM (at2 B.codeOk f2 f1)
          (andM (envOkM B f3 C) (eqM (envTyM B f3 C) (tail f1))))))
          (sPosM (fieldM (Aperture.PRA.head f1) 1))
      else if t = lit 2 then
        pairN (andM (cellOkM B f1 C) (andM (cellOkM B f2 C)
          (andM (isP (cellTyM B f1 C)) (isP (cellTyM B f2 C)))))
          (sPosM (eConjM (fieldM (cellTyM B f1 C) 1) (fieldM (cellTyM B f2 C) 1)))
      else if t = lit 3 then
        let h1 := Aperture.PRA.head f1
        let h2 := Aperture.PRA.head (tail f1)
        pairN (andM (if f1 = Z then Z else O)
          (andM (if tail f1 = Z then Z else O)
          (andM (isP h1) (andM (isP h2)
          (andM (at2 B.codeOk f2 f1)
          (andM (envOkM B f3 C) (eqM (envTyM B f3 C) (tail (tail f1)))))))))
          (sNegM (eConjM (fieldM h1 1) (fieldM h2 1)))
      else if t = lit 4 then
        let inst := at2 plugPR (pairN f3 Z) (ePM f1 f2)
        pairN (andM (at2 B.freshOk (pairN f1 f2) (pairN f3 f4))
          (andM (at2 B.codeOk f5 (consN (sNegM inst) f4))
          (andM (envOkM B f6 C) (eqM (envTyM B f6 C) f4))))
          (sPosM (eAllM f1 f3))
      else if t = lit 5 then
        pairN (andM (cellOkM B f1 C) (isN (cellTyM B f1 C)))
          (sPosM (eNegM (fieldM (cellTyM B f1 C) 1)))
      else if t = lit 6 then
        pairN (andM (cellOkM B f1 C) (isP (cellTyM B f1 C)))
          (sNegM (eNegM (fieldM (cellTyM B f1 C) 1)))
      else if t = lit 7 then
        let t1 := cellTyM B f1 C
        let b1 := fieldM t1 1
        pairN (andM (cellOkM B f1 C) (andM (isP t1) (eqM b1 (eNegM (fieldM b1 1)))))
          (sNegM (fieldM b1 1))
      else if t = lit 8 then
        let t1 := cellTyM B f1 C
        let b1 := fieldM t1 1
        pairN (andM (cellOkM B f1 C) (andM (isN t1) (eqM b1 (eNegM (fieldM b1 1)))))
          (sPosM (fieldM b1 1))
      else if t = lit 9 then
        let t2 := cellTyM B f2 C
        let b2 := fieldM t2 1
        let s := fieldM b2 1
        let a := fieldM b2 2
        pairN (andM (cellOkM B f2 C) (andM (isP t2)
          (andM (eqM b2 (eAllM s a)) (at2 B.termOk s f1))))
          (sPosM (at2 plugPR (pairN a Z) f1))
      else if t = lit 10 then
        let inst := at2 plugPR (pairN f2 Z) f3
        pairN (andM (at2 B.termOk f1 f3) (andM (cellOkM B f4 C) (eqM (cellTyM B f4 C) (sNegM inst))))
          (sNegM (eAllM f1 f2))
      else if t = lit 11 then
        let e := lineEndsM f1
        pairN (lineCheckM f1 C) (sPosM (eEqM (Aperture.PRA.F e) (G e)))
      else if t = lit 12 then
        let e := kontTyM B f1 C
        pairN (kontOkM B f1 C) (sNegM (eEqM (Aperture.PRA.F e) (G e)))
      else if t = lit 13 then
        pairN O (sNegM eBotM)
      else if t = lit 14 then
        let t3 := cellTyM B f3 C
        pairN (andM (cellOkM B f3 C) (andM (isP t3)
          (eqM (zigEndM rootBetaPR f2 (fieldM t3 1)) (pairN O f1))))
          (sPosM f1)
      else if t = lit 15 then
        let t3 := cellTyM B f3 C
        pairN (andM (cellOkM B f3 C) (andM (isN t3)
          (eqM (zigEndM rootBetaPR f2 (fieldM t3 1)) (pairN O f1))))
          (sNegM f1)
      else pairN Z Z := by
  intro t f1 f2 f3 f4 f5 f6 isP isN andM eqM
  rw [checkInfo_step_eval]
  let tb := at2 (tableAt (checkInfoStepPR B)) w C
  change Aperture.PRA.F (at3 (checkInfoStepPR B) w tb C) = _
  unfold at3 checkInfoStepPR
  have hp0 : push w (push tb (push C Fin.elim0)) 0 = w := rfl
  have hp1 : push w (push tb (push C Fin.elim0)) 1 = tb := rfl
  have hp2 : push w (push tb (push C Fin.elim0)) 2 = C := rfl
  rw [pairE, fstPair]
  simp only [pMatchIte, pairE, pAndE, pEqE, chooseIte, pNode2E, pNode1E, pNode0E, push_model,
    headE, tailE, oneE, twoE, priorE, fieldE, incE, Equations.proj, Equations.zero,
    hp0, hp1, hp2, fE, gE]
  by_cases h0 : t = lit 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hnz : w ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at h0)
    have hr : ∀ i : Nat, valAtM (w ⊖ₚ S (fieldM w i)) tb = at2 (checkInfoPR B) (fieldM w i) C :=
      fun i => priorM_tableAtM (checkInfoStepPR B) C (fieldM_lt_any hnz i)
    rw [hr 1, hr 2, hr 3, hr 4, hr 6]
    simp only [← cellOk_of_info, ← cellTy_of_info, ← envOk_of_info, ← envTy_of_info,
      ← kontOk_of_info, ← kontTy_of_info, zigEndM_exact]
    rfl

theorem cellCheck_neutral (m C : M) :
    (cellOkM B (cNeutralM m) C = O ↔
      memM m C = O ∧ (m = sPosM (fieldM m 1) ∨ m = sNegM (fieldM m 1))) ∧
    cellTyM B (cNeutralM m) C = m := by
  have hu := cellCheck_unfold B (cNeutralM m) C
  dsimp only at hu
  rw [show fieldM (cNeutralM m) 0 = lit 0 from fieldM_node1_0 0 m,
    show fieldM (cNeutralM m) 1 = m from fieldM_node1_1 0 m, ite_eq_left rfl] at hu
  rw [cellOk_of_info, cellTy_of_info, hu, fstPair, sndPair]
  refine ⟨?_, rfl⟩
  rw [ite_one_iff]
  constructor
  · rintro ⟨hm, hor⟩
    refine ⟨hm, ?_⟩
    by_cases hp : m = sPosM (fieldM m 1)
    · exact Or.inl hp
    · simp only [ite_eq_right hp, ite_true] at hor
      exact Or.inr (ite_one_iff.mp hor)
  · rintro ⟨hm, hp | hn⟩
    · refine ⟨hm, ?_⟩
      simp only [ite_eq_left hp, ite_eq_right oneNeZero]
    · refine ⟨hm, ?_⟩
      by_cases hp : m = sPosM (fieldM m 1)
      · simp only [ite_eq_left hp, ite_eq_right oneNeZero]
      · simp only [ite_eq_right hp, ite_eq_left hn, ite_true]

theorem envOkM_seatsCells {C0 C : M}
    (hsub : ∀ m : M, memM m C0 = O →
      memM m C = O ∧ (m = sPosM (fieldM m 1) ∨ m = sNegM (fieldM m 1))) :
    envOkM B (seatsCellsM C0) C = O ∧ envTyM B (seatsCellsM C0) C = C0 := by
  let L := at1 lenPR C0
  have hmem_suf : ∀ (j : M) (m : M), j ≤ₚ L →
      memM m (run tailPR (L ⊖ₚ j) C0) = O → memM m C0 = O := by
    have hstep : ∀ k : M, ∀ m : M, memM m (run tailPR k C0) = O → memM m C0 = O := by
      intro k m
      revert k
      refine Model.induction (fun k => memM m (run tailPR k C0) = O → memM m C0 = O)
        (by unfold memM run; pra_matrix) ?_ ?_
      · intro h; rwa [runZ] at h
      · intro k ih hS
        rw [runS, tail_model] at hS
        apply ih
        by_cases hz : run tailPR k C0 = Z
        · rw [hz, tail_zero, memM_Z] at hS; exact False.elim (zeroNeOne hS)
        · rw [← cons_eta (run tailPR k C0) hz]; exact memM_cons_tail hS
    intro j m _ hm; exact hstep (L ⊖ₚ j) m hm
  have hwalk : ∀ j : M, j ≤ₚ L →
      let suf := run tailPR (L ⊖ₚ j) C0
      envOkM B (seatsCellsM suf) C = O ∧ envTyM B (seatsCellsM suf) C = suf := by
    refine Model.induction (fun j => j ≤ₚ L →
      envOkM B (seatsCellsM (run tailPR (L ⊖ₚ j) C0)) C = O ∧
      envTyM B (seatsCellsM (run tailPR (L ⊖ₚ j) C0)) C = run tailPR (L ⊖ₚ j) C0)
      (by unfold LEq envOkM envTyM seatsCellsM mapM run; pra_matrix) ?_ ?_
    · intro _; rw [subZ, run_tail_len, seatsCellsM_Z]
      exact ⟨envOkM_Z B C, envTyM_Z B C⟩
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]
        conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k C0 ≠ Z := run_tail_ne_zero hSk_le
      obtain ⟨ih_ok, ih_ty⟩ := ih hj
      rw [hSk, runS, tail_model] at ih_ok ih_ty
      have hm_head : memM (Aperture.PRA.head (run tailPR k C0)) C0 = O := by
        apply hmem_suf (S j) _ hSj
        let hd0 := Aperture.PRA.head (run tailPR k C0)
        let tl0 := tail (run tailPR k C0)
        have heq : run tailPR k C0 = consN hd0 tl0 := (cons_eta _ hnz).symm
        change memM hd0 (run tailPR k C0) = O
        rw [heq, memM_cons, ite_eq_left rfl]
      have hneu := cellCheck_neutral B (Aperture.PRA.head (run tailPR k C0)) C
      constructor
      · conv => lhs; rw [← cons_eta (run tailPR k C0) hnz, seatsCellsM_cons]
        exact (envOkM_cons B _ _ C).mpr ⟨hneu.1.mpr (hsub _ hm_head), ih_ok⟩
      · conv => lhs; rw [← cons_eta (run tailPR k C0) hnz, seatsCellsM_cons, envTyM_cons]
        rw [hneu.2, ih_ty, cons_eta (run tailPR k C0) hnz]
  have hfin := hwalk L (leR L)
  rwa [subSelf, runZ] at hfin

theorem kontOkM_Z (C : M) : kontOkM B Z C = Z := by
  rw [kontOk_of_info, checkInfo_step_eval]
  let tb := at2 (tableAt (checkInfoStepPR B)) Z C
  change Aperture.PRA.F (G (G (at3 (checkInfoStepPR B) Z tb C))) = Z
  unfold at3 checkInfoStepPR
  have hp0 : push (Z : M) (push tb (push C Fin.elim0)) 0 = Z := rfl
  have hp1 : push (Z : M) (push tb (push C Fin.elim0)) 1 = tb := rfl
  rw [pairE, sndPair, pairE, sndPair, pMatchIte, Equations.proj, hp0, fieldM_Z, lit_zero,
    ite_eq_left rfl, pairE, fstPair, pAndE]
  have htb : tb = Z := tableAt_Z (checkInfoStepPR B) C
  have hc0 : eval (one Aperture.Code.first (one Aperture.Code.first
      (priorPR (PR.proj 0) (field (PR.proj 0) 1) (PR.proj 1))))
      (push (Z : M) (push tb (push C Fin.elim0))) = Z := by
    simp only [oneE, priorE, fieldE, Equations.proj, fE]
    change Aperture.PRA.F (Aperture.PRA.F (valAtM (Z ⊖ₚ S (fieldM Z 1)) tb)) = Z
    rw [htb, valAtM_nil, fstZ, fstZ]
  rw [hc0, ite_eq_right (fun h => zeroNeOne h.1)]

theorem kontCheck_unfold {w : M} (hnz : w ≠ Z) (C : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1; let f2 := fieldM w 2; let f3 := fieldM w 3; let f4 := fieldM w 4
    let isN := fun s : M => if s = sNegM (fieldM s 1) then O else Z
    let andM := fun a b : M => if a = O ∧ b = O then O else Z
    let eqM := fun a b : M => if a = b then O else Z
    G (G (at2 (checkInfoPR B) w C)) =
      if t = lit 0 then
        let t1 := cellTyM B f1 C
        let b1 := fieldM t1 1
        pairN (andM (cellOkM B f1 C) (andM (isN t1)
          (eqM b1 (eEqM (fieldM b1 1) (fieldM b1 2)))))
          (pairN (fieldM b1 1) (fieldM b1 2))
      else if t = lit 1 then
        pairN O (pairN (eSuccM f1) eZeroM)
      else if t = lit 2 then
        let e := kontTyM B f1 C
        pairN (kontOkM B f1 C) (pairN (G e) (Aperture.PRA.F e))
      else if t = lit 3 then
        let e := kontTyM B f1 C
        let l := Aperture.PRA.F e
        let r := G e
        pairN (andM (kontOkM B f1 C)
          (andM (eqM l (eSuccM (fieldM l 1))) (eqM r (eSuccM (fieldM r 1)))))
          (pairN (fieldM l 1) (fieldM r 1))
      else if t = lit 4 then
        let e := kontTyM B f1 C
        pairN (kontOkM B f1 C) (pairN (eSuccM (Aperture.PRA.F e)) (eSuccM (G e)))
      else if t = lit 5 then
        let ed := lineEndsM f1
        let et := kontTyM B f4 C
        pairN (andM (lineCheckM f1 f2) (andM (envOkM B f3 C) (andM (eqM (envTyM B f3 C) f2)
          (andM (kontOkM B f4 C) (eqM (G ed) (G et))))))
          (pairN (Aperture.PRA.F et) (Aperture.PRA.F ed))
      else if t = lit 6 then
        let ed := lineEndsM f1
        let et := kontTyM B f2 C
        pairN (andM (lineCheckM f1 C) (andM (kontOkM B f2 C)
          (eqM (Aperture.PRA.F ed) (Aperture.PRA.F et))))
          (pairN (G ed) (G et))
      else if t = lit 7 then
        let ed := lineEndsM f1
        let et := kontTyM B f4 C
        let l := Aperture.PRA.F et
        let r := G et
        pairN (andM (lineCheckM f1 f2) (andM (envOkM B f3 C) (andM (eqM (envTyM B f3 C) f2)
          (andM (kontOkM B f4 C) (andM (eqM l (eAddM (fieldM l 1) (fieldM l 2)))
          (andM (eqM r (eAddM (fieldM r 1) (fieldM r 2)))
          (andM (eqM (fieldM l 2) (Aperture.PRA.F ed)) (eqM (fieldM r 2) (G ed)))))))))
          (pairN (fieldM l 1) (fieldM r 1))
      else if t = lit 8 then
        let ed := lineEndsM f1
        let et := kontTyM B f2 C
        let l := Aperture.PRA.F et
        let r := G et
        pairN (andM (lineCheckM f1 C) (andM (kontOkM B f2 C)
          (andM (eqM l (eAddM (fieldM l 1) (fieldM l 2)))
          (andM (eqM r (eAddM (fieldM r 1) (fieldM r 2)))
          (andM (eqM (fieldM l 1) (Aperture.PRA.F ed)) (eqM (fieldM r 1) (G ed)))))))
          (pairN (fieldM l 2) (fieldM r 2))
      else if t = lit 9 then
        let ed := lineEndsM f1
        let et := kontTyM B f4 C
        let l := Aperture.PRA.F et
        let r := G et
        pairN (andM (lineCheckM f1 f2) (andM (envOkM B f3 C) (andM (eqM (envTyM B f3 C) f2)
          (andM (kontOkM B f4 C) (andM (eqM l (eMulM (fieldM l 1) (fieldM l 2)))
          (andM (eqM r (eMulM (fieldM r 1) (fieldM r 2)))
          (andM (eqM (fieldM l 2) (Aperture.PRA.F ed)) (eqM (fieldM r 2) (G ed)))))))))
          (pairN (fieldM l 1) (fieldM r 1))
      else if t = lit 10 then
        let ed := lineEndsM f1
        let et := kontTyM B f2 C
        let l := Aperture.PRA.F et
        let r := G et
        pairN (andM (lineCheckM f1 C) (andM (kontOkM B f2 C)
          (andM (eqM l (eMulM (fieldM l 1) (fieldM l 2)))
          (andM (eqM r (eMulM (fieldM r 1) (fieldM r 2)))
          (andM (eqM (fieldM l 1) (Aperture.PRA.F ed)) (eqM (fieldM r 1) (G ed)))))))
          (pairN (fieldM l 2) (fieldM r 2))
      else pairN Z Z := by
  intro t f1 f2 f3 f4 isN andM eqM
  rw [checkInfo_step_eval]
  let tb := at2 (tableAt (checkInfoStepPR B)) w C
  change G (G (at3 (checkInfoStepPR B) w tb C)) = _
  unfold at3 checkInfoStepPR
  have hp0 : push w (push tb (push C Fin.elim0)) 0 = w := rfl
  have hp1 : push w (push tb (push C Fin.elim0)) 1 = tb := rfl
  have hp2 : push w (push tb (push C Fin.elim0)) 2 = C := rfl
  rw [pairE, sndPair, pairE, sndPair]
  simp only [pMatchIte, pairE, pAndE, pEqE, pNode2E, pNode1E, pNode0E,
    oneE, twoE, priorE, fieldE, incE, Equations.proj, Equations.zero, hp0, hp1, hp2, fE, gE]
  have hr : ∀ i : Nat, valAtM (w ⊖ₚ S (fieldM w i)) tb = at2 (checkInfoPR B) (fieldM w i) C :=
    fun i => priorM_tableAtM (checkInfoStepPR B) C (fieldM_lt_any hnz i)
  rw [hr 1, hr 2, hr 3, hr 4]
  simp only [← cellOk_of_info, ← cellTy_of_info, ← envOk_of_info, ← envTy_of_info,
    ← kontOk_of_info, ← kontTy_of_info]
  rfl

/-! ### Ambient-roof monotonicity `checkInfo_cons_C` -/

private theorem cell_cons_C_step (x r C : M)
    (ih' : ∀ y : M, y <ₚ x →
      (cellOkM B y C = O → cellOkM B y (consN r C) = O ∧ cellTyM B y (consN r C) = cellTyM B y C) ∧
      (envOkM B y C = O → envOkM B y (consN r C) = O ∧ envTyM B y (consN r C) = envTyM B y C) ∧
      (kontOkM B y C = O → kontOkM B y (consN r C) = O ∧ kontTyM B y (consN r C) = kontTyM B y C))
    (hok : cellOkM B x C = O) :
    cellOkM B x (consN r C) = O ∧ cellTyM B x (consN r C) = cellTyM B x C := by
  have u0 := cellCheck_unfold B x C
  have u1 := cellCheck_unfold B x (consN r C)
  dsimp only at u0 u1
  have hk0 : cellOkM B x C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := cellOk_of_info B x C
  have ht0 : cellTyM B x C = G (Aperture.PRA.F (at2 (checkInfoPR B) x C)) := cellTy_of_info B x C
  have hk1 : cellOkM B x (consN r C) = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) x (consN r C))) :=
    cellOk_of_info B x (consN r C)
  have ht1 : cellTyM B x (consN r C) = G (Aperture.PRA.F (at2 (checkInfoPR B) x (consN r C))) :=
    cellTy_of_info B x (consN r C)
  by_cases t0 : fieldM x 0 = lit 0
  · rw [ite_eq_left t0] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨hm, hpn⟩ := ite_one_iff.mp hok
    exact ⟨ite_one_iff.mpr ⟨memM_cons_tail hm, hpn⟩, rfl⟩
  rw [ite_eq_right t0] at u0 u1
  have hnz : x ≠ Z := nz_of_field0_ne_zero (by rwa [lit_zero] at t0)
  have cih : ∀ i : Nat, cellOkM B (fieldM x i) C = O →
      cellOkM B (fieldM x i) (consN r C) = O ∧
      cellTyM B (fieldM x i) (consN r C) = cellTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hnz i)).1
  have eih : ∀ i : Nat, envOkM B (fieldM x i) C = O →
      envOkM B (fieldM x i) (consN r C) = O ∧
      envTyM B (fieldM x i) (consN r C) = envTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hnz i)).2.1
  have kih : ∀ i : Nat, kontOkM B (fieldM x i) C = O →
      kontOkM B (fieldM x i) (consN r C) = O ∧
      kontTyM B (fieldM x i) (consN r C) = kontTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hnz i)).2.2
  by_cases t1 : fieldM x 0 = lit 1
  · rw [ite_eq_left t1] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, hok⟩ := ite_one_iff.mp hok; obtain ⟨a4, a5⟩ := ite_one_iff.mp hok
    obtain ⟨b4, b5⟩ := eih 3 a4
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨a2, ite_one_iff.mpr ⟨a3,
      ite_one_iff.mpr ⟨b4, by rwa [b5]⟩⟩⟩⟩, rfl⟩
  rw [ite_eq_right t1] at u0 u1
  by_cases t2 : fieldM x 0 = lit 2
  · rw [ite_eq_left t2] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, a4⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1; obtain ⟨b2, bt2⟩ := cih 2 a2
    rw [bt1, bt2]
    exact ⟨ite_one_iff.mpr ⟨b1, ite_one_iff.mpr ⟨b2, ite_one_iff.mpr ⟨a3, a4⟩⟩⟩, rfl⟩
  rw [ite_eq_right t2] at u0 u1
  by_cases t3 : fieldM x 0 = lit 3
  · rw [ite_eq_left t3] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, hok⟩ := ite_one_iff.mp hok; obtain ⟨a4, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a5, hok⟩ := ite_one_iff.mp hok; obtain ⟨a6, a7⟩ := ite_one_iff.mp hok
    obtain ⟨b6, bt6⟩ := eih 3 a6
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨a2, ite_one_iff.mpr ⟨a3,
      ite_one_iff.mpr ⟨a4, ite_one_iff.mpr ⟨a5, ite_one_iff.mpr ⟨b6, by rwa [bt6]⟩⟩⟩⟩⟩⟩, rfl⟩
  rw [ite_eq_right t3] at u0 u1
  by_cases t4 : fieldM x 0 = lit 4
  · rw [ite_eq_left t4] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, a4⟩ := ite_one_iff.mp hok
    obtain ⟨b3, bt3⟩ := eih 6 a3
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨a2, ite_one_iff.mpr ⟨b3, by rwa [bt3]⟩⟩⟩, rfl⟩
  rw [ite_eq_right t4] at u0 u1
  by_cases t5 : fieldM x 0 = lit 5
  · rw [ite_eq_left t5] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t5] at u0 u1
  by_cases t6 : fieldM x 0 = lit 6
  · rw [ite_eq_left t6] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t6] at u0 u1
  by_cases t7 : fieldM x 0 = lit 7
  · rw [ite_eq_left t7] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t7] at u0 u1
  by_cases t8 : fieldM x 0 = lit 8
  · rw [ite_eq_left t8] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t8] at u0 u1
  by_cases t9 : fieldM x 0 = lit 9
  · rw [ite_eq_left t9] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 2 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t9] at u0 u1
  by_cases t10 : fieldM x 0 = lit 10
  · rw [ite_eq_left t10] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, a3⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := cih 4 a2
    rw [bt2]; exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨b2, a3⟩⟩, rfl⟩
  rw [ite_eq_right t10] at u0 u1
  by_cases t11 : fieldM x 0 = lit 11
  · rw [ite_eq_left t11] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    exact ⟨lineCheckM_cons_C hok, rfl⟩
  rw [ite_eq_right t11] at u0 u1
  by_cases t12 : fieldM x 0 = lit 12
  · rw [ite_eq_left t12] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨b1, bt1⟩ := kih 1 hok
    rw [bt1]; exact ⟨b1, rfl⟩
  rw [ite_eq_right t12] at u0 u1
  by_cases t13 : fieldM x 0 = lit 13
  · rw [ite_eq_left t13] at u0 u1
    rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right t13] at u0 u1
  by_cases t14 : fieldM x 0 = lit 14
  · rw [ite_eq_left t14] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 3 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t14] at u0 u1
  by_cases t15 : fieldM x 0 = lit 15
  · rw [ite_eq_left t15] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 3 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t15] at u0
  rw [hk0, u0, fstPair] at hok; exact False.elim (zeroNeOne hok)

private theorem kont_cons_C_step (x r C : M)
    (ih' : ∀ y : M, y <ₚ x →
      (cellOkM B y C = O → cellOkM B y (consN r C) = O ∧ cellTyM B y (consN r C) = cellTyM B y C) ∧
      (envOkM B y C = O → envOkM B y (consN r C) = O ∧ envTyM B y (consN r C) = envTyM B y C) ∧
      (kontOkM B y C = O → kontOkM B y (consN r C) = O ∧ kontTyM B y (consN r C) = kontTyM B y C))
    (hok : kontOkM B x C = O) :
    kontOkM B x (consN r C) = O ∧ kontTyM B x (consN r C) = kontTyM B x C := by
  by_cases hz : x = Z
  · rw [hz, kontOkM_Z] at hok; exact False.elim (zeroNeOne hok)
  have u0 := kontCheck_unfold B hz C
  have u1 := kontCheck_unfold B hz (consN r C)
  dsimp only at u0 u1
  have hk0 : kontOkM B x C = Aperture.PRA.F (G (G (at2 (checkInfoPR B) x C))) := kontOk_of_info B x C
  have ht0 : kontTyM B x C = G (G (G (at2 (checkInfoPR B) x C))) := kontTy_of_info B x C
  have hk1 : kontOkM B x (consN r C) = Aperture.PRA.F (G (G (at2 (checkInfoPR B) x (consN r C)))) :=
    kontOk_of_info B x (consN r C)
  have ht1 : kontTyM B x (consN r C) = G (G (G (at2 (checkInfoPR B) x (consN r C)))) :=
    kontTy_of_info B x (consN r C)
  have cih : ∀ i : Nat, cellOkM B (fieldM x i) C = O →
      cellOkM B (fieldM x i) (consN r C) = O ∧
      cellTyM B (fieldM x i) (consN r C) = cellTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hz i)).1
  have eih : ∀ i : Nat, envOkM B (fieldM x i) C = O →
      envOkM B (fieldM x i) (consN r C) = O ∧
      envTyM B (fieldM x i) (consN r C) = envTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hz i)).2.1
  have kih : ∀ i : Nat, kontOkM B (fieldM x i) C = O →
      kontOkM B (fieldM x i) (consN r C) = O ∧
      kontTyM B (fieldM x i) (consN r C) = kontTyM B (fieldM x i) C :=
    fun i => (ih' _ (fieldM_lt_any hz i)).2.2
  by_cases t0 : fieldM x 0 = lit 0
  · rw [ite_eq_left t0] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := cih 1 a1
    rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t0] at u0 u1
  by_cases t1 : fieldM x 0 = lit 1
  · rw [ite_eq_left t1] at u0 u1
    rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right t1] at u0 u1
  by_cases t2 : fieldM x 0 = lit 2
  · rw [ite_eq_left t2] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨b1, bt1⟩ := kih 1 hok; rw [bt1]; exact ⟨b1, rfl⟩
  rw [ite_eq_right t2] at u0 u1
  by_cases t3 : fieldM x 0 = lit 3
  · rw [ite_eq_left t3] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, a2⟩ := ite_one_iff.mp hok
    obtain ⟨b1, bt1⟩ := kih 1 a1; rw [bt1]; exact ⟨ite_one_iff.mpr ⟨b1, a2⟩, rfl⟩
  rw [ite_eq_right t3] at u0 u1
  by_cases t4 : fieldM x 0 = lit 4
  · rw [ite_eq_left t4] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨b1, bt1⟩ := kih 1 hok; rw [bt1]; exact ⟨b1, rfl⟩
  rw [ite_eq_right t4] at u0 u1
  by_cases t5 : fieldM x 0 = lit 5
  · rw [ite_eq_left t5] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, hok⟩ := ite_one_iff.mp hok; obtain ⟨a4, a5⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := eih 3 a2; obtain ⟨b4, bt4⟩ := kih 4 a4
    rw [bt2, bt4]
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨b2, ite_one_iff.mpr ⟨a3,
      ite_one_iff.mpr ⟨b4, a5⟩⟩⟩⟩, rfl⟩
  rw [ite_eq_right t5] at u0 u1
  by_cases t6 : fieldM x 0 = lit 6
  · rw [ite_eq_left t6] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, a3⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := kih 2 a2
    rw [bt2]; exact ⟨ite_one_iff.mpr ⟨lineCheckM_cons_C a1, ite_one_iff.mpr ⟨b2, a3⟩⟩, rfl⟩
  rw [ite_eq_right t6] at u0 u1
  by_cases t7 : fieldM x 0 = lit 7
  · rw [ite_eq_left t7] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, hok⟩ := ite_one_iff.mp hok; obtain ⟨a4, a5⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := eih 3 a2; obtain ⟨b4, bt4⟩ := kih 4 a4
    rw [bt2, bt4]
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨b2, ite_one_iff.mpr ⟨a3,
      ite_one_iff.mpr ⟨b4, a5⟩⟩⟩⟩, rfl⟩
  rw [ite_eq_right t7] at u0 u1
  by_cases t8 : fieldM x 0 = lit 8
  · rw [ite_eq_left t8] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, a3⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := kih 2 a2
    rw [bt2]; exact ⟨ite_one_iff.mpr ⟨lineCheckM_cons_C a1, ite_one_iff.mpr ⟨b2, a3⟩⟩, rfl⟩
  rw [ite_eq_right t8] at u0 u1
  by_cases t9 : fieldM x 0 = lit 9
  · rw [ite_eq_left t9] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, hok⟩ := ite_one_iff.mp hok
    obtain ⟨a3, hok⟩ := ite_one_iff.mp hok; obtain ⟨a4, a5⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := eih 3 a2; obtain ⟨b4, bt4⟩ := kih 4 a4
    rw [bt2, bt4]
    exact ⟨ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨b2, ite_one_iff.mpr ⟨a3,
      ite_one_iff.mpr ⟨b4, a5⟩⟩⟩⟩, rfl⟩
  rw [ite_eq_right t9] at u0 u1
  by_cases t10 : fieldM x 0 = lit 10
  · rw [ite_eq_left t10] at u0 u1
    rw [hk0, u0, fstPair] at hok; rw [hk1, ht1, ht0, u0, u1, fstPair, sndPair, sndPair]
    obtain ⟨a1, hok⟩ := ite_one_iff.mp hok; obtain ⟨a2, a3⟩ := ite_one_iff.mp hok
    obtain ⟨b2, bt2⟩ := kih 2 a2
    rw [bt2]; exact ⟨ite_one_iff.mpr ⟨lineCheckM_cons_C a1, ite_one_iff.mpr ⟨b2, a3⟩⟩, rfl⟩
  rw [ite_eq_right t10] at u0; rw [hk0, u0, fstPair] at hok; exact False.elim (zeroNeOne hok)

theorem checkInfo_cons_C (w r C : M) :
    (cellOkM B w C = O → cellOkM B w (consN r C) = O ∧ cellTyM B w (consN r C) = cellTyM B w C) ∧
    (envOkM B w C = O → envOkM B w (consN r C) = O ∧ envTyM B w (consN r C) = envTyM B w C) ∧
    (kontOkM B w C = O → kontOkM B w (consN r C) = O ∧ kontTyM B w (consN r C) = kontTyM B w C) := by
  let c0 : PR 2 := one Aperture.Code.first (PR.proj 1)
  let c1 : PR 2 := pushPR (one Aperture.Code.second (PR.proj 1)) c0
  let imp := fun (ok ty : PR 2) =>
    chooseZero (eqIf (two ok (.proj 0) c0) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (pAnd (two ok (.proj 0) c1) (pEq (two ty (.proj 0) c1) (two ty (.proj 0) c0)))
        (inc .zero) .zero (inc .zero))
  let q : PR 2 := add (imp (cellOkPR B) (cellTyPR B))
    (add (imp (envOkPR B) (envTyPR B)) (imp (kontOkPR B) (kontTyPR B)))
  have himp : ∀ (ok ty : PR 2) (x : M),
      at2 (imp ok ty) x (pairN C r) = Z ↔
        (at2 ok x C = O → at2 ok x (consN r C) = O ∧ at2 ty x (consN r C) = at2 ty x C) := by
    intro ok ty x
    unfold at2 imp c0 c1
    have hp0 : push x (push (pairN C r) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN C r) Fin.elim0) 1 = pairN C r := rfl
    rw [chooseIte]
    have hc0 : eval (one Aperture.Code.first (PR.proj 1)) (push x (push (pairN C r) Fin.elim0)) = C := by
      rw [oneE, Equations.proj, hp1, fE, fstPair]
    have hc1 : eval (pushPR (one Aperture.Code.second (PR.proj 1)) (one Aperture.Code.first (PR.proj 1)))
        (push x (push (pairN C r) Fin.elim0)) = consN r C := by
      rw [push_model, oneE, oneE, Equations.proj, hp1, fE, gE, fstPair, sndPair]
    by_cases h1 : at2 ok x C = O
    · have he1 : eval (eqIf (two ok (.proj 0) (one Aperture.Code.first (.proj 1)))
          (inc .zero) (inc .zero) .zero) (push x (push (pairN C r) Fin.elim0)) = O := by
        rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hc0, incE, Equations.zero]; exact h1),
          incE, Equations.zero]; rfl
      rw [he1, ite_eq_right oneNeZero]
      by_cases h2 : at2 ok x (consN r C) = O ∧ at2 ty x (consN r C) = at2 ty x C
      · have he2 : eval (pAnd (two ok (.proj 0) (pushPR (one Aperture.Code.second (.proj 1))
            (one Aperture.Code.first (.proj 1))))
            (pEq (two ty (.proj 0) (pushPR (one Aperture.Code.second (.proj 1))
              (one Aperture.Code.first (.proj 1))))
              (two ty (.proj 0) (one Aperture.Code.first (.proj 1)))))
            (push x (push (pairN C r) Fin.elim0)) = O := by
          rw [pAndE, pEqE, twoE, twoE, twoE, Equations.proj, hp0, hc0, hc1,
            ite_eq_left h2.2, ite_eq_left ⟨h2.1, rfl⟩]
        rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact he2), Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · have he2 : eval (pAnd (two ok (.proj 0) (pushPR (one Aperture.Code.second (.proj 1))
            (one Aperture.Code.first (.proj 1))))
            (pEq (two ty (.proj 0) (pushPR (one Aperture.Code.second (.proj 1))
              (one Aperture.Code.first (.proj 1))))
              (two ty (.proj 0) (one Aperture.Code.first (.proj 1)))))
            (push x (push (pairN C r) Fin.elim0)) ≠ O := by
          rw [pAndE, pEqE, twoE, twoE, twoE, Equations.proj, hp0, hc0, hc1]
          intro he
          obtain ⟨a, b⟩ := ite_one_iff.mp he
          exact h2 ⟨a, ite_one_iff.mp b⟩
        rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact he2), incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (h2 (f h1))⟩
    · have he1 : eval (eqIf (two ok (.proj 0) (one Aperture.Code.first (.proj 1)))
          (inc .zero) (inc .zero) .zero) (push x (push (pairN C r) Fin.elim0)) = Z := by
        rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, hp0, hc0, incE, Equations.zero]; exact h1),
          Equations.zero]
      rw [he1, ite_eq_left rfl, Equations.zero]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hq : ∀ x : M, at2 q x (pairN C r) = Z ↔
      (cellOkM B x C = O → cellOkM B x (consN r C) = O ∧ cellTyM B x (consN r C) = cellTyM B x C) ∧
      (envOkM B x C = O → envOkM B x (consN r C) = O ∧ envTyM B x (consN r C) = envTyM B x C) ∧
      (kontOkM B x C = O → kontOkM B x (consN r C) = O ∧ kontTyM B x (consN r C) = kontTyM B x C) := by
    intro x
    have hadd : at2 q x (pairN C r) =
        at2 (imp (cellOkPR B) (cellTyPR B)) x (pairN C r) ⊕ₚ
        (at2 (imp (envOkPR B) (envTyPR B)) x (pairN C r) ⊕ₚ
         at2 (imp (kontOkPR B) (kontTyPR B)) x (pairN C r)) := by
      unfold at2 q; rw [addE, addE]
    rw [hadd]
    have hsumZ : ∀ a b : M, a ⊕ₚ b = Z ↔ a = Z ∧ b = Z := fun a b => by
      constructor
      · intro h
        have ha : a ≤ₚ Z := by rw [← h]; exact leParts a b
        have hb : b ≤ₚ Z := by rw [← h]; exact leParts' a b
        exact ⟨by rwa [LEq, subZ] at ha, by rwa [LEq, subZ] at hb⟩
      · rintro ⟨rfl, rfl⟩; exact addZ Z
    rw [hsumZ, hsumZ, himp, himp, himp]; rfl
  have hall := strong_induction q (pairN C r) (fun x ih => by
    rw [hq]
    have ih' : ∀ y : M, y <ₚ x →
        (cellOkM B y C = O → cellOkM B y (consN r C) = O ∧ cellTyM B y (consN r C) = cellTyM B y C) ∧
        (envOkM B y C = O → envOkM B y (consN r C) = O ∧ envTyM B y (consN r C) = envTyM B y C) ∧
        (kontOkM B y C = O → kontOkM B y (consN r C) = O ∧ kontTyM B y (consN r C) = kontTyM B y C) :=
      fun y hlt => (hq y).mp (ih y hlt)
    refine ⟨cell_cons_C_step B x r C ih', ?_, kont_cons_C_step B x r C ih'⟩
    intro hok
    by_cases hz : x = Z
    · rw [hz, envOkM_Z, envTyM_Z, envTyM_Z]; exact ⟨rfl, rfl⟩
    · rw [← cons_eta x hz] at hok ⊢
      obtain ⟨h1, h2⟩ := (envOkM_cons B _ _ C).mp hok
      obtain ⟨b1, bt1⟩ := (ih' _ (head_lt_of_nz hz)).1 h1
      obtain ⟨b2, bt2⟩ := (ih' _ (tail_lt_of_nz hz)).2.1 h2
      rw [envOkM_cons, envTyM_cons, envTyM_cons, bt1, bt2]
      exact ⟨⟨b1, b2⟩, rfl⟩) w
  exact (hq w).mp hall

end Machine

#print axioms lineSlotsM_rec
#print axioms lineDebtM_rec
#print axioms lineEndsM_rec
#print axioms lineCheckM_rec
#print axioms cellPriceM_unfold
#print axioms envPriceM_selectRowsM
#print axioms envPriceM_seatsCells
#print axioms kontPriceM_unfold
#print axioms kontDebtM_unfold
#print axioms envOkM_valAtM
#print axioms envOkM_selectRowsM
#print axioms envOkM_seatsCells
#print axioms cellCheck_unfold
#print axioms kontCheck_unfold
#print axioms checkInfo_cons_C

end StockSponsor.PRA

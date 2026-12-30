import StockSponsorPRACellsLaws

/-!
**Search terms** · arbitrary PRA model | zigOk_rev | stripPR |
cast peeling | Cell constructor checks | Kont constructor checks |
Line constructor checks | kontDebtM constructor equations

Proves in every PRA model `[Ops M] [Model M]`:
1. `zigOk_rev`: reversing a valid `Zig` flips its endpoints (`zigOk f z a b → zigOk f (revZigM z) b a`).
2. `stripPR`: peels `cCastPM`/`cCastNM` wrappers while accumulating the composite `rootBeta` zig,
   preserving `cellOkM`, `cellPriceM`, polarity, and yielding a non-cast head cell.
3. Exact constructor validity/type lemmas for all 15 non-neutral `Cell` constructors,
   all 11 `Kont` constructors, the 6 compound `Line` constructors (`sym`, `trans`, `succ`,
   `add`, `mul`, `inj`), and `kontDebtM`.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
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

/-! ### Reversing a valid `Zig` in arbitrary PRA models -/

private theorem advance_step_eval (step : PR 2) (st : M) :
    G (at1 (StockLeftFold.advance step) st) =
      Aperture.PRA.cond (Aperture.PRA.F st) (G st)
        (at2 step (G st) (Aperture.PRA.head (Aperture.PRA.F st))) := by
  unfold at1 StockLeftFold.advance
  have hp0 : push st Fin.elim0 0 = st := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE]
  by_cases h : Aperture.PRA.F st = Z
  · rw [h, condZ, condZ]
  · rw [condNZ h, condNZ h, pairE, sndPair, twoE, oneE, headE, oneE,
      Equations.proj, hp0, gE, fE]

private theorem eqIf_ne_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (eqIf a b .zero (inc .zero)) v = if eval a v = eval b v then Z else O := by
  by_cases h : eval a v = eval b v
  · rw [eqIfSame _ _ _ _ _ h, ite_eq_left h, Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ h, ite_eq_right h, incE, Equations.zero]; rfl

local macro "peel_tag" : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)]
    | rw [ite_eq_right (lit_ne (by decide))])

private theorem scan_step_eval (step : PR 2) (k xs a : M) :
    G (StockLeftFold.scan step (S k) xs a) =
      Aperture.PRA.cond (Aperture.PRA.F (StockLeftFold.scan step k xs a))
        (G (StockLeftFold.scan step k xs a))
        (at2 step (G (StockLeftFold.scan step k xs a))
          (Aperture.PRA.head (Aperture.PRA.F (StockLeftFold.scan step k xs a)))) := by
  unfold StockLeftFold.scan; rw [runS, advance_step_eval]

private theorem zigStep_ok_export (f : PR 1) (cur s : M) :
    at2 (zigStepPR f) (pairN O cur) s =
      if cur = fieldM s 1 then
        if fieldM s 0 = Z then
          if at1 f (fieldM s 1) = S (fieldM s 2) then pairN O (fieldM s 2) else pairN Z Z
        else
          if at1 f (fieldM s 2) = S (fieldM s 1) then pairN O (fieldM s 2) else pairN Z Z
      else pairN Z Z := by
  unfold at2 zigStepPR
  have hp0 : push (pairN O cur) (push s Fin.elim0) 0 = pairN O cur := rfl
  have hp1 : push (pairN O cur) (push s Fin.elim0) 1 = s := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condNZ oneNeZero]
  by_cases hcx : cur = fieldM s 1
  · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact hcx),
      ite_eq_left hcx, chooseE, fieldE, Equations.proj, hp1]
    by_cases hd : fieldM s 0 = Z
    · rw [hd, condZ, ite_eq_left rfl]
      by_cases hf : at1 f (fieldM s 1) = S (fieldM s 2)
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_left hf, pairE, incE, Equations.zero, fieldE, Equations.proj, hp1]; rfl
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_right hf, pairE, Equations.zero]
    · rw [condNZ hd, ite_eq_right hd]
      by_cases hf : at1 f (fieldM s 2) = S (fieldM s 1)
      · rw [eqIfSame _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_left hf, pairE, incE, Equations.zero, fieldE, Equations.proj, hp1]; rfl
      · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, incE, fieldE, Equations.proj, hp1]; exact hf),
          ite_eq_right hf, pairE, Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, fieldE, Equations.proj, Equations.proj, hp0, hp1, gE, sndPair]; exact hcx),
      ite_eq_right hcx, pairE, Equations.zero]

private theorem zigStep_bad_export (f : PR 1) (s : M) :
    at2 (zigStepPR f) (pairN Z Z) s = pairN Z Z := by
  unfold at2 zigStepPR
  have hp0 : push (pairN Z Z) (push s Fin.elim0) 0 = pairN Z Z := rfl
  rw [chooseE, oneE, Equations.proj, hp0, fE, fstPair, condZ, pairE, Equations.zero]

private theorem zigOk_of_flipStep {f : PR 1} {s cur : M}
    (hok : at2 (zigStepPR f) (pairN O cur) s = pairN O (fieldM s 2)) :
    cur = fieldM s 1 ∧ zigOk f (consN (at1 flipStepPR s) Z) (fieldM s 2) cur := by
  rw [zigStep_ok_export] at hok
  have hcx : cur = fieldM s 1 := by
    by_cases h : cur = fieldM s 1
    · exact h
    · rw [ite_eq_right h] at hok
      have := congrArg Aperture.PRA.F hok; rw [fstPair, fstPair] at this
      exact False.elim (zeroNeOne this)
  rw [ite_eq_left hcx] at hok
  refine ⟨hcx, ?_⟩
  rw [hcx, flipStep_eval]
  by_cases hd : fieldM s 0 = Z
  · rw [ite_eq_left hd] at hok
    have hf : at1 f (fieldM s 1) = S (fieldM s 2) := by
      by_cases h : at1 f (fieldM s 1) = S (fieldM s 2)
      · exact h
      · rw [ite_eq_right h] at hok
        have := congrArg Aperture.PRA.F hok; rw [fstPair, fstPair] at this
        exact False.elim (zeroNeOne this)
    rw [hd, condZ]
    have hback : consN O (consN (fieldM s 2) (consN (fieldM s 1) Z)) =
        zigBackM (fieldM s 2) (fieldM s 1) := by
      rw [zigBackM, node2M, lit_succ 0, lit_zero]; rfl
    rw [hback]
    exact zigOk_back hf (zigOk_nil f _)
  · rw [ite_eq_right hd] at hok
    have hf : at1 f (fieldM s 2) = S (fieldM s 1) := by
      by_cases h : at1 f (fieldM s 2) = S (fieldM s 1)
      · exact h
      · rw [ite_eq_right h] at hok
        have := congrArg Aperture.PRA.F hok; rw [fstPair, fstPair] at this
        exact False.elim (zeroNeOne this)
    rw [condNZ hd]
    have hforth : consN Z (consN (fieldM s 2) (consN (fieldM s 1) Z)) =
        zigForthM (fieldM s 2) (fieldM s 1) := by
      rw [zigForthM, node2M, lit_zero]
    rw [hforth]
    exact zigOk_forth hf (zigOk_nil f _)

theorem zigOk_rev {f : PR 1} {z a b : M} (hz : zigOk f z a b) :
    zigOk f (revZigM z) b a := by
  let L := at1 lenPR z
  have hgood : ∀ k : M, k ≤ₚ L →
      Aperture.PRA.F (G (StockLeftFold.scan (zigStepPR f) k z (pairN O a))) = O := by
    intro k hk
    have hsplit : StockLeftFold.scan (zigStepPR f) L z (pairN O a) =
        run (StockLeftFold.advance (zigStepPR f)) (L ⊖ₚ k)
          (StockLeftFold.scan (zigStepPR f) k z (pairN O a)) := by
      unfold StockLeftFold.scan; rw [← runPlus, invSub k L hk]
    have hend : G (StockLeftFold.scan (zigStepPR f) L z (pairN O a)) = pairN O b := by
      rw [← out_eq_len]; exact hz
    have h01 : ∀ i : M, Aperture.PRA.F (G (StockLeftFold.scan (zigStepPR f) i z (pairN O a))) = O ∨
        G (StockLeftFold.scan (zigStepPR f) i z (pairN O a)) = pairN Z Z := by
      refine Model.induction (fun i =>
        Aperture.PRA.F (G (StockLeftFold.scan (zigStepPR f) i z (pairN O a))) = O ∨
        G (StockLeftFold.scan (zigStepPR f) i z (pairN O a)) = pairN Z Z)
        (by unfold StockLeftFold.scan run Aperture.PRA.F G; pra_matrix) ?_ ?_
      · rw [StockLeftFold.scan, runZ, sndPair, fstPair]; exact .inl rfl
      · intro i ih
        rw [scan_step_eval]
        by_cases hf : Aperture.PRA.F (StockLeftFold.scan (zigStepPR f) i z (pairN O a)) = Z
        · rw [hf, condZ]; exact ih
        · rw [condNZ hf]
          rcases ih with ho | hbad
          · have hpair : G (StockLeftFold.scan (zigStepPR f) i z (pairN O a)) =
                pairN O (G (G (StockLeftFold.scan (zigStepPR f) i z (pairN O a)))) := by
              conv => lhs; rw [← StockPairRaw.pair_eta (G (StockLeftFold.scan (zigStepPR f) i z (pairN O a)))]
              rw [ho]
            rw [hpair, zigStep_ok_export]
            split
            · split
              · split
                · left; rw [fstPair]
                · right; rfl
              · split
                · left; rw [fstPair]
                · right; rfl
            · right; rfl
          · rw [hbad, zigStep_bad_export]; exact .inr rfl
    rcases h01 k with ho | hbad
    · exact ho
    · exfalso
      have hstay : ∀ m : M,
          G (run (StockLeftFold.advance (zigStepPR f)) m
            (StockLeftFold.scan (zigStepPR f) k z (pairN O a))) = pairN Z Z := by
        refine Model.induction (fun m =>
          G (run (StockLeftFold.advance (zigStepPR f)) m
            (StockLeftFold.scan (zigStepPR f) k z (pairN O a))) = pairN Z Z)
          (by unfold StockLeftFold.scan run G; pra_matrix) ?_ ?_
        · rw [runZ]; exact hbad
        · intro m ihm
          rw [runS, advance_step_eval]
          by_cases hf : Aperture.PRA.F (run (StockLeftFold.advance (zigStepPR f)) m
              (StockLeftFold.scan (zigStepPR f) k z (pairN O a))) = Z
          · rw [hf, condZ]; exact ihm
          · rw [condNZ hf, ihm, zigStep_bad_export]
      have hbadEnd := hstay (L ⊖ₚ k)
      rw [← hsplit, hend] at hbadEnd
      have := congrArg Aperture.PRA.F hbadEnd
      rw [fstPair, fstPair] at this
      exact oneNeZero this
  have hwalk : ∀ j : M, j ≤ₚ L →
      let k := L ⊖ₚ j
      let suf := run tailPR k z
      let cur := G (G (StockLeftFold.scan (zigStepPR f) k z (pairN O a)))
      zigOk f (revZigM suf) b cur := by
    refine Model.induction (fun j => j ≤ₚ L →
      zigOk f (revZigM (run tailPR (L ⊖ₚ j) z)) b
        (G (G (StockLeftFold.scan (zigStepPR f) (L ⊖ₚ j) z (pairN O a)))))
      (by unfold LEq zigOk zigEndM revZigM StockLeftFold.out StockLeftFold.scan run G; pra_matrix)
      ?_ ?_
    · intro _
      rw [subZ, run_tail_len, revZigM_Z]
      have hend : G (StockLeftFold.scan (zigStepPR f) L z (pairN O a)) = pairN O b := by
        rw [← out_eq_len]; exact hz
      rw [hend, sndPair]
      exact zigOk_nil f b
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      have hih := ih hj
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hk_le : k ≤ₚ L := by
        have h1 := invSub (S j) L hSj
        rw [← h1]; exact leParts' (S j) k
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]; conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k z ≠ Z := run_tail_ne_zero hSk_le
      let s := Aperture.PRA.head (run tailPR k z)
      let rest := tail (run tailPR k z)
      have hrest : run tailPR (S k) z = rest := by rw [runS, tail_model]
      have hsuf : run tailPR k z = consN s rest := (cons_eta _ hnz).symm
      rw [hSk, hrest] at hih
      have hok_k := hgood k hk_le
      have hok_Sk := hgood (S k) hSk_le
      let curK := G (G (StockLeftFold.scan (zigStepPR f) k z (pairN O a)))
      let curSk := G (G (StockLeftFold.scan (zigStepPR f) (S k) z (pairN O a)))
      have hpairK : G (StockLeftFold.scan (zigStepPR f) k z (pairN O a)) = pairN O curK := by
        conv => lhs; rw [← StockPairRaw.pair_eta (G (StockLeftFold.scan (zigStepPR f) k z (pairN O a)))]
        rw [hok_k]
      have hstep_st : G (StockLeftFold.scan (zigStepPR f) (S k) z (pairN O a)) =
          at2 (zigStepPR f) (pairN O curK) s := by
        rw [scan_step_eval, scan_fst, condNZ hnz, hpairK]
      have hstep_ok : at2 (zigStepPR f) (pairN O curK) s = pairN O (fieldM s 2) := by
        rw [zigStep_ok_export] at hstep_st ⊢
        by_cases hcx : curK = fieldM s 1
        · rw [ite_eq_left hcx] at hstep_st ⊢
          by_cases hd : fieldM s 0 = Z
          · rw [ite_eq_left hd] at hstep_st ⊢
            by_cases hf : at1 f (fieldM s 1) = S (fieldM s 2)
            · rw [ite_eq_left hf]
            · rw [ite_eq_right hf] at hstep_st; rw [hstep_st, fstPair] at hok_Sk
              exact False.elim (zeroNeOne hok_Sk)
          · rw [ite_eq_right hd] at hstep_st ⊢
            by_cases hf : at1 f (fieldM s 2) = S (fieldM s 1)
            · rw [ite_eq_left hf]
            · rw [ite_eq_right hf] at hstep_st; rw [hstep_st, fstPair] at hok_Sk
              exact False.elim (zeroNeOne hok_Sk)
        · rw [ite_eq_right hcx] at hstep_st; rw [hstep_st, fstPair] at hok_Sk
          exact False.elim (zeroNeOne hok_Sk)
      have hcurSk : curSk = fieldM s 2 := by
        change G (G (StockLeftFold.scan (zigStepPR f) (S k) z (pairN O a))) = _
        rw [hstep_st, hstep_ok, sndPair]
      have hflip := (zigOk_of_flipStep hstep_ok).2
      rw [← hcurSk] at hflip
      change zigOk f (revZigM (run tailPR k z)) b curK
      rw [hsuf, revZigM_cons]
      exact zigOk_append hih hflip
  have hfin := hwalk L (leR L)
  dsimp only at hfin
  rw [subSelf, runZ, StockLeftFold.scan, runZ, sndPair, sndPair] at hfin
  exact hfin

/-! ### PR cast peeling `stripPR` -/

def stripStepPR : PR 2 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let sub := priorPR w (field w 3) tb
  let inner := pair (one Aperture.Code.first sub) (two appPR (one Aperture.Code.second sub) (field w 2))
  matchTag w 14 inner (matchTag w 15 inner (pair w .zero))

def stripPR : PR 1 := appendPR stripStepPR
def stripHeadM (w : M) : M := Aperture.PRA.F (at1 stripPR w)
def stripZigM (w : M) : M := G (at1 stripPR w)

theorem stripPR_unfold (w : M) :
    at1 stripPR w =
      if fieldM w 0 = lit 14 then
        pairN (stripHeadM (fieldM w 3)) (app (stripZigM (fieldM w 3)) (fieldM w 2))
      else if fieldM w 0 = lit 15 then
        pairN (stripHeadM (fieldM w 3)) (app (stripZigM (fieldM w 3)) (fieldM w 2))
      else pairN w Z := by
  rw [stripPR, appendPR_eq]
  let tb := at1 (tablePR stripStepPR) w
  change at2 stripStepPR w tb = _
  unfold at2 stripStepPR
  have hp0 : push w (push tb Fin.elim0) 0 = w := rfl
  have hp1 : push w (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, pairE, twoE, oneE, priorE, fieldE, Equations.proj, Equations.zero,
    hp0, hp1, fE, gE, app_exact]
  by_cases h14 : fieldM w 0 = lit 14
  · rw [ite_eq_left h14, ite_eq_left h14]
    have hnz : w ≠ Z := nz_of_field0_ne_zero (by rw [h14, ← lit_zero]; exact lit_ne (by decide))
    rw [priorM_tableM stripStepPR (fieldM_lt_any hnz 3)]; rfl
  · rw [ite_eq_right h14, ite_eq_right h14]
    by_cases h15 : fieldM w 0 = lit 15
    · rw [ite_eq_left h15, ite_eq_left h15]
      have hnz : w ≠ Z := nz_of_field0_ne_zero (by rw [h15, ← lit_zero]; exact lit_ne (by decide))
      rw [priorM_tableM stripStepPR (fieldM_lt_any hnz 3)]; rfl
    · rw [ite_eq_right h15, ite_eq_right h15]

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
    (hd : lineCheckM d F = O) (hed : lineEndsM d = pairN y z)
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
    (hd : lineCheckM d F = O) (hed : lineEndsM d = pairN a2 b2)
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
    (hd : lineCheckM d F = O) (hed : lineEndsM d = pairN a2 b2)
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

/-! ### `Line` constructor check & `kontDebtM` constructor lemmas -/

theorem lineCheck_sym (d C : M) (hd : lineCheckM d C = O) :
    lineCheckM (lnSymM d) C = O ∧
    lineEndsM (lnSymM d) = pairN (G (lineEndsM d)) (Aperture.PRA.F (lineEndsM d)) := by
  constructor
  · rw [lineCheckM_rec, lnSymM, fieldM_node1_0, fieldM_node1_1]
    peel_tag; exact hd
  · rw [lineEndsM_rec, lnSymM, fieldM_node1_0, fieldM_node1_1]
    peel_tag

theorem lineCheck_trans (d1 d2 C : M) (h1 : lineCheckM d1 C = O) (h2 : lineCheckM d2 C = O)
    (hm : G (lineEndsM d1) = Aperture.PRA.F (lineEndsM d2)) :
    lineCheckM (lnTransM d1 d2) C = O ∧
    lineEndsM (lnTransM d1 d2) = pairN (Aperture.PRA.F (lineEndsM d1)) (G (lineEndsM d2)) := by
  constructor
  · rw [lineCheckM_rec, lnTransM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag; simp only [ite_one_iff]
    exact ⟨h1, h2, hm⟩
  · rw [lineEndsM_rec, lnTransM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag

theorem lineCheck_succ (d C : M) (hd : lineCheckM d C = O) :
    lineCheckM (lnSuccM d) C = O ∧
    lineEndsM (lnSuccM d) = pairN (eSuccM (Aperture.PRA.F (lineEndsM d))) (eSuccM (G (lineEndsM d))) := by
  constructor
  · rw [lineCheckM_rec, lnSuccM, fieldM_node1_0, fieldM_node1_1]
    peel_tag; exact hd
  · rw [lineEndsM_rec, lnSuccM, fieldM_node1_0, fieldM_node1_1]
    peel_tag

theorem lineCheck_add (d1 d2 C : M) (h1 : lineCheckM d1 C = O) (h2 : lineCheckM d2 C = O) :
    lineCheckM (lnAddM d1 d2) C = O ∧
    lineEndsM (lnAddM d1 d2) =
      pairN (eAddM (Aperture.PRA.F (lineEndsM d1)) (Aperture.PRA.F (lineEndsM d2)))
        (eAddM (G (lineEndsM d1)) (G (lineEndsM d2))) := by
  constructor
  · rw [lineCheckM_rec, lnAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag; simp only [ite_one_iff]
    exact ⟨h1, h2⟩
  · rw [lineEndsM_rec, lnAddM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag

theorem lineCheck_mul (d1 d2 C : M) (h1 : lineCheckM d1 C = O) (h2 : lineCheckM d2 C = O) :
    lineCheckM (lnMulM d1 d2) C = O ∧
    lineEndsM (lnMulM d1 d2) =
      pairN (eMulM (Aperture.PRA.F (lineEndsM d1)) (Aperture.PRA.F (lineEndsM d2)))
        (eMulM (G (lineEndsM d1)) (G (lineEndsM d2))) := by
  constructor
  · rw [lineCheckM_rec, lnMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag; simp only [ite_one_iff]
    exact ⟨h1, h2⟩
  · rw [lineEndsM_rec, lnMulM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
    peel_tag

theorem lineCheck_inj (x y d C : M) (hd : lineCheckM d C = O)
    (he : lineEndsM d = pairN (eSuccM x) (eSuccM y)) :
    lineCheckM (lnInjM x y d) C = O ∧ lineEndsM (lnInjM x y d) = pairN x y := by
  constructor
  · rw [lineCheckM_rec, lnInjM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
    peel_tag; simp only [ite_one_iff]
    exact ⟨hd, he⟩
  · rw [lineEndsM_rec, lnInjM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]
    peel_tag

theorem kontDebtM_sym (t : M) : kontDebtM (kSymM t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kSymM, fieldM_node1_0, fieldM_node1_1]
  peel_tag

theorem kontDebtM_succ (t : M) : kontDebtM (kSuccM t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kSuccM, fieldM_node1_0, fieldM_node1_1]
  peel_tag

theorem kontDebtM_inj (t : M) : kontDebtM (kInjM t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kInjM, fieldM_node1_0, fieldM_node1_1]
  peel_tag

theorem kontDebtM_transL (d F g t : M) :
    kontDebtM (kTransLM d F g t) = lit 2 ⊕ₚ (lineDebtM d ⊕ₚ kontDebtM t) := by
  rw [kontDebtM_unfold, kTransLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_4]
  peel_tag

theorem kontDebtM_transR (d t : M) : kontDebtM (kTransRM d t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kTransRM, fieldM_node2_0, fieldM_node2_2]
  peel_tag

theorem kontDebtM_addL (d F g t : M) :
    kontDebtM (kAddLM d F g t) = lit 2 ⊕ₚ (lineDebtM d ⊕ₚ kontDebtM t) := by
  rw [kontDebtM_unfold, kAddLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_4]
  peel_tag

theorem kontDebtM_addR (d t : M) : kontDebtM (kAddRM d t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kAddRM, fieldM_node2_0, fieldM_node2_2]
  peel_tag

theorem kontDebtM_mulL (d F g t : M) :
    kontDebtM (kMulLM d F g t) = lit 2 ⊕ₚ (lineDebtM d ⊕ₚ kontDebtM t) := by
  rw [kontDebtM_unfold, kMulLM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_4]
  peel_tag

theorem kontDebtM_mulR (d t : M) : kontDebtM (kMulRM d t) = S (kontDebtM t) := by
  rw [kontDebtM_unfold, kMulRM, fieldM_node2_0, fieldM_node2_2]
  peel_tag

#print axioms zigOk_rev
#print axioms strip_sound
#print axioms cellCheck_clos
#print axioms cellCheck_family
#print axioms cellCheck_castN
#print axioms kontCheck_mulR
#print axioms lineCheck_inj

end StockSponsor.PRA

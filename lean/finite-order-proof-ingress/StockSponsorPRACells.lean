import StockSponsorPRAZig

/-!
**Search terms** · arbitrary PRA model | CodeBackend interface | sinkPR |
deskPR | seatsPR | firstSlotPR | lineSlotsPR | lineDebtPR | coded Cell Env Kont |
mutual priceInfoPR | mutual checkInfoPR | ambient badRoof monotonicity

Defines the PR-coded Stock machine values (`Cell`, `Env`, `Kont`, `Cmd`, `Instr`),
the static source-compiler interface `CodeBackend`, and proves in every PRA model
`[Ops M] [Model M]`:
1. Exact equations for `sinkPR`, `deskPR`, `seatsPR`, `firstSlotPR`, `lineSlotsPR`,
   and `lineDebtPR`, including `lineSlots_app` and `valAtM_firstSlot`.
2. Mutual PR price evaluation `priceInfoPR` (`cellPriceM`, `envPriceM`, `kontPriceM`)
   with exact equations on all 16 `Cell`, 2 `Env`, and 11 `Kont` constructors,
   plus `valAtM_envPrice`, `envPrice_selectRows`, and `envPrice_seatsCells`.
3. Mutual PR type-and-validity checking `checkInfoPR` (`cellOkM`/`cellTyM`,
   `envOkM`/`envTyM`, `kontOkM`/`kontTyM`) with exact unfolding on all constructors
   and monotonicity under extending the ambient bad roof `C ↦ consN r C`
   (where `lift = id`, so prices and debts are literally invariant).
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero mass mass_fit mass_strict)
open Aperture.PRA.StockWordFields (field_model match_model push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model tail_remove app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (three tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawBad (rawBadPR)
open StockIndexedUnifiedPRRawPlug (plugPR)
open StockSponsor.Number (fillPR nextPR withdrawPR closedPR)
open StockSponsorOriginalRawProof (provesPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### Helper PR node builders and field strictness -/

def constN {k : Nat} (n : Nat) : PR k := StockIndexedUnifiedPRPaintThin.constant n
def pNode0 {k : Nat} (tag : Nat) : PR k := pushPR (constN tag) .zero
def pNode1 {k : Nat} (tag : Nat) (a : PR k) : PR k := pushPR (constN tag) (pushPR a .zero)
def pNode2 {k : Nat} (tag : Nat) (a b : PR k) : PR k :=
  pushPR (constN tag) (pushPR a (pushPR b .zero))
def pNode3 {k : Nat} (tag : Nat) (a b c : PR k) : PR k :=
  pushPR (constN tag) (pushPR a (pushPR b (pushPR c .zero)))
def pNode4 {k : Nat} (tag : Nat) (a b c d : PR k) : PR k :=
  pushPR (constN tag) (pushPR a (pushPR b (pushPR c (pushPR d .zero))))
def pNode5 {k : Nat} (tag : Nat) (a b c d e : PR k) : PR k :=
  pushPR (constN tag) (pushPR a (pushPR b (pushPR c (pushPR d (pushPR e .zero)))))
def pNode6 {k : Nat} (tag : Nat) (a b c d e f : PR k) : PR k :=
  pushPR (constN tag) (pushPR a (pushPR b (pushPR c (pushPR d (pushPR e (pushPR f .zero))))))

def node4M (tag : Nat) (a b c d : M) : M :=
  consN (lit tag) (consN a (consN b (consN c (consN d Z))))
def node5M (tag : Nat) (a b c d e : M) : M :=
  consN (lit tag) (consN a (consN b (consN c (consN d (consN e Z)))))
def node6M (tag : Nat) (a b c d e f : M) : M :=
  consN (lit tag) (consN a (consN b (consN c (consN d (consN e (consN f Z))))))

def pAnd {k : Nat} (a b : PR k) : PR k :=
  eqIf a (inc .zero) (eqIf b (inc .zero) (inc .zero) .zero) .zero

def pEq {k : Nat} (a b : PR k) : PR k :=
  eqIf a b (inc .zero) .zero

theorem pNode0E {k : Nat} (tag : Nat) (a : Fin k → M) :
    eval (pNode0 (k := k) tag) a = node0M tag := by
  unfold pNode0 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode1E {k : Nat} (tag : Nat) (x : PR k) (a : Fin k → M) :
    eval (pNode1 tag x) a = node1M tag (eval x a) := by
  unfold pNode1 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode2E {k : Nat} (tag : Nat) (x y : PR k) (a : Fin k → M) :
    eval (pNode2 tag x y) a = node2M tag (eval x a) (eval y a) := by
  unfold pNode2 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode3E {k : Nat} (tag : Nat) (x y z : PR k) (a : Fin k → M) :
    eval (pNode3 tag x y z) a = node3M tag (eval x a) (eval y a) (eval z a) := by
  unfold pNode3 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode4E {k : Nat} (tag : Nat) (x y z u : PR k) (a : Fin k → M) :
    eval (pNode4 tag x y z u) a = node4M tag (eval x a) (eval y a) (eval z a) (eval u a) := by
  unfold pNode4 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode5E {k : Nat} (tag : Nat) (x y z u v : PR k) (a : Fin k → M) :
    eval (pNode5 tag x y z u v) a = node5M tag (eval x a) (eval y a) (eval z a) (eval u a) (eval v a) := by
  unfold pNode5 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pNode6E {k : Nat} (tag : Nat) (x y z u v w : PR k) (a : Fin k → M) :
    eval (pNode6 tag x y z u v w) a =
      node6M tag (eval x a) (eval y a) (eval z a) (eval u a) (eval v a) (eval w a) := by
  unfold pNode6 constN; simp only [push_model, const_model, Equations.zero]; rfl

theorem pAndE {k : Nat} (a b : PR k) (args : Fin k → M) :
    eval (pAnd a b) args = if eval a args = O ∧ eval b args = O then O else Z := by
  unfold pAnd
  by_cases ha : eval a args = O
  · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha)]
    by_cases hb : eval b args = O
    · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb), ite_eq_left ⟨ha, hb⟩,
        incE, Equations.zero]; rfl
    · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb),
        ite_eq_right (fun h => hb h.2), Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha),
      ite_eq_right (fun h => ha h.1), Equations.zero]

theorem pEqE {k : Nat} (a b : PR k) (args : Fin k → M) :
    eval (pEq a b) args = if eval a args = eval b args then O else Z := by
  unfold pEq
  by_cases h : eval a args = eval b args
  · rw [eqIfSame _ _ _ _ _ h, ite_eq_left h, incE, Equations.zero]; rfl
  · rw [eqIfDiff _ _ _ _ _ h, ite_eq_right h, Equations.zero]

theorem pMatchIte {k : Nat} (w yes no : PR k) (tag : Nat) (a : Fin k → M) :
    eval (matchTag w tag yes no) a =
      if fieldM (eval w a) 0 = lit tag then eval yes a else eval no a := by
  by_cases h : fieldM (eval w a) 0 = lit tag
  · rw [matchTagHit w yes no tag a h, ite_eq_left h]
  · rw [matchTagMiss w yes no tag a h, ite_eq_right h]

theorem ite_one_iff {P : Prop} [Decidable P] :
    ((if P then (O : M) else Z) = O) ↔ P := by
  by_cases h : P
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun e => False.elim (zeroNeOne e), fun hp => False.elim (h hp)⟩

theorem fieldM_lt_any {w : M} (hnz : w ≠ Z) (i : Nat) : fieldM w i <ₚ w := by
  have hf : fieldM w i = StockWordFields.nth w i := by
    have hm := field_model (M := M) (k := 1) (.proj 0) i (push w Fin.elim0)
    rw [fieldE, Equations.proj] at hm
    exact hm
  have hfit : ∀ (k : Nat) (u : M), StockWordFields.nth u k ≤ₚ mass (k + 1) u := by
    intro k
    induction k with
    | zero =>
      intro u
      change Aperture.PRA.head u ≤ₚ Aperture.PRA.head u ⊕ₚ Z
      rw [addZ]; exact leR _
    | succ k ih =>
      intro u
      have htn : StockWordFields.tailN (k + 1) u = StockWordFields.tailN k (tail u) := by
        clear ih
        induction k generalizing u with
        | zero => rfl
        | succ m ihm => change tail (StockWordFields.tailN (m + 1) u) = _; rw [ihm]; rfl
      change Aperture.PRA.head (StockWordFields.tailN (k + 1) u) ≤ₚ
        Aperture.PRA.head u ⊕ₚ mass (k + 1) (tail u)
      rw [htn]
      exact leTrans (ih (tail u)) (leParts' _ _)
  rw [hf]
  exact leTrans (leSucc (hfit i w)) (mass_strict (i + 1) w hnz)

theorem fieldM_node4_0 (t : Nat) (a b c d : M) : fieldM (node4M t a b c d) 0 = lit t := fieldM_cons_zero _ _
theorem fieldM_node4_1 (t : Nat) (a b c d : M) : fieldM (node4M t a b c d) 1 = a := by
  rw [node4M, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node4_2 (t : Nat) (a b c d : M) : fieldM (node4M t a b c d) 2 = b := by
  rw [node4M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node4_3 (t : Nat) (a b c d : M) : fieldM (node4M t a b c d) 3 = c := by
  rw [node4M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node4_4 (t : Nat) (a b c d : M) : fieldM (node4M t a b c d) 4 = d := by
  rw [node4M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node5_0 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 0 = lit t := fieldM_cons_zero _ _
theorem fieldM_node5_1 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 1 = a := by
  rw [node5M, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node5_2 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 2 = b := by
  rw [node5M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node5_3 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 3 = c := by
  rw [node5M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node5_4 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 4 = d := by
  rw [node5M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node5_5 (t : Nat) (a b c d e : M) : fieldM (node5M t a b c d e) 5 = e := by
  rw [node5M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ,
    fieldM_cons_succ, fieldM_cons_zero]

theorem fieldM_node6_0 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 0 = lit t := fieldM_cons_zero _ _
theorem fieldM_node6_1 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 1 = a := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node6_2 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 2 = b := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node6_3 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 3 = c := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node6_4 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 4 = d := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node6_5 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 5 = e := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ,
    fieldM_cons_succ, fieldM_cons_zero]
theorem fieldM_node6_6 (t : Nat) (a b c d e f : M) : fieldM (node6M t a b c d e f) 6 = f := by
  rw [node6M, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_succ,
    fieldM_cons_succ, fieldM_cons_succ, fieldM_cons_zero]

/-! ### Generic PR list map, `sinkPR`, `deskPR`, `seatsPR`, `firstSlotPR`, `lineSlotsPR`, `lineDebtPR` -/

def mapPR (f : PR 1) : PR 1 :=
  two (foldrPR (pushPR (one f (.proj 0)) (.proj 1))) (.proj 0) .zero

def mapM (f : PR 1) (xs : M) : M := at1 (mapPR f) xs

theorem mapM_Z (f : PR 1) : mapM f (Z : M) = Z := by
  unfold mapM mapPR at1
  rw [twoE, Equations.proj, Equations.zero]
  exact foldrM_Z _ Z

theorem mapM_cons (f : PR 1) (x xs : M) :
    mapM f (consN x xs) = consN (at1 f x) (mapM f xs) := by
  have heq : ∀ w : M, mapM f w = foldrM (pushPR (one f (.proj 0)) (.proj 1)) w Z := by
    intro w; unfold mapM mapPR at1; rw [twoE, Equations.proj, Equations.zero]; rfl
  rw [heq (consN x xs), foldrM_cons, ← heq xs]
  unfold at2; rw [push_model, oneE, Equations.proj, Equations.proj]; rfl

theorem valAtM_mapM (f : PR 1) {xs i : M} (hlt : i <ₚ at1 lenPR xs) :
    valAtM i (mapM f xs) = at1 f (valAtM i xs) := by
  -- Induct on i via StockLeftFold / run tailPR: run tailPR i (mapM f xs) = mapM f (run tailPR i xs)
  have htail : ∀ k : M, run tailPR k (mapM f xs) = mapM f (run tailPR k xs) := by
    refine Model.induction (fun k => run tailPR k (mapM f xs) = mapM f (run tailPR k xs))
      (by unfold mapM run; pra_matrix) ?_ ?_
    · rw [runZ, runZ]
    · intro k ih
      rw [runS, runS, ih, tail_model, tail_model]
      by_cases hz : run tailPR k xs = Z
      · rw [hz, mapM_Z, tail_zero, mapM_Z]
      · conv => lhs; rw [← cons_eta (run tailPR k xs) hz, mapM_cons, tailCons]
  rw [valAtM, valAtM, htail i]
  have hnz : run tailPR i xs ≠ Z := run_tail_ne_zero hlt
  conv => lhs; rw [← cons_eta (run tailPR i xs) hnz, mapM_cons, headCons]

theorem mapM_selectRowsM (f : PR 1) (is g : M)
    (hbounds : ∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR g) :
    mapM f (selectRowsM is g) = selectRowsM is (mapM f g) := by
  -- Use trace-indexed backwards induction on is!
  let L := at1 lenPR is
  have hwalk : ∀ j : M, j ≤ₚ L →
      let suf := run tailPR (L ⊖ₚ j) is
      mapM f (selectRowsM suf g) = selectRowsM suf (mapM f g) := by
    refine Model.induction (fun j => j ≤ₚ L →
      mapM f (selectRowsM (run tailPR (L ⊖ₚ j) is) g) =
        selectRowsM (run tailPR (L ⊖ₚ j) is) (mapM f g))
      (by unfold LEq mapM selectRowsM run; pra_matrix) ?_ ?_
    · intro _; rw [subZ, run_tail_len, selectRowsM_Z, selectRowsM_Z, mapM_Z]
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]
        conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k is ≠ Z := run_tail_ne_zero hSk_le
      have hih := ih hj
      rw [hSk, runS, tail_model] at hih
      conv => lhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons, mapM_cons]
      conv => rhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons]
      rw [hih]
      change consN (at1 f (valAtM (valAtM k is) g)) _ = consN (valAtM (valAtM k is) (mapM f g)) _
      rw [valAtM_mapM f (hbounds k hSk_le)]
  have hfin := hwalk L (leR L)
  rwa [subSelf, runZ] at hfin

/-- Fixed Bill combinators as PR terms for `sinkPR` and `deskPR`. -/
def sendPR {k : Nat} : PR k := pNode2 9 (pNode1 0 .zero) (pNode1 0 (inc .zero))
def takePR {k : Nat} : PR k := pNode2 9 (pNode1 0 (inc .zero)) (pNode1 0 .zero)
def denyOutPR {k : Nat} : PR k :=
  pNode2 9 (pNode1 0 (inc .zero)) (pNode2 4 takePR (pNode2 4 sendPR (pNode1 0 .zero)))
def affirmOutPR {k : Nat} : PR k :=
  pNode2 9 (pNode2 4 sendPR (pNode1 0 .zero)) (pNode1 0 (inc .zero))
def selectBodyPR {k : Nat} : PR k :=
  pNode2 9 (pNode1 0 (inc .zero)) (pNode2 4 sendPR (pNode1 0 .zero))
def passLinePR' {k : Nat} : PR k :=
  pNode2 9 (pNode1 0 (inc .zero)) (pNode1 0 (constN 2))
def useLinePR {k : Nat} : PR k :=
  pNode2 9 (pNode2 4 sendPR (pNode0 1)) (pNode1 0 (inc .zero))
def stopVPR {k : Nat} : PR k := pNode2 2 (pNode0 6) (pushPR .zero .zero)
def inspectPairPR {k : Nat} (flag : PR k) : PR k :=
  pNode1 12 (pNode3 8 flag
    (pNode2 9 (pNode1 0 .zero) (pNode1 0 (constN 2)))
    (pNode2 9 (pNode1 0 (inc .zero)) (pNode1 0 (constN 3))))

def sinkStepPR : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let a := field w 1
  let b := field w 2
  matchTag w 11
    (pNode2 2 (inspectPairPR (one rawBadPR b))
      (pushPR (priorPR w a t) (pushPR (priorPR w b t) .zero)))
    stopVPR

def sinkPR : PR 1 := appendPR sinkStepPR
def sinkM (e : M) : M := at1 sinkPR e

def deskPR : PR 1 :=
  matchTag (.proj 0) 18 (one sinkPR (field (.proj 0) 1)) stopVPR

def deskM (s : M) : M := at1 deskPR s

def seatsPR : PR 1 := mapPR deskPR
def seatsM (C : M) : M := mapM deskPR C

theorem sinkM_conj (a b : M) :
    sinkM (eConjM a b) = sinkConjVM (rawBadM b) (sinkM a) (sinkM b) := by
  rw [sinkM, sinkPR, appendPR_eq]
  let tb := at1 (tablePR sinkStepPR) (eConjM a b)
  change at2 sinkStepPR (eConjM a b) tb = _
  unfold at2 sinkStepPR inspectPairPR
  have hp0 : push (eConjM a b) (push tb Fin.elim0) 0 = eConjM a b := rfl
  have hp1 : push (eConjM a b) (push tb Fin.elim0) 1 = tb := rfl
  rw [pMatchIte, Equations.proj, hp0, show fieldM (eConjM a b) 0 = lit 11 from fieldM_node2_0 11 a b,
    ite_eq_left rfl]
  simp only [pNode2E, pNode1E, pNode3E, push_model, constN, const_model, oneE, priorE, fieldE,
    incE, Equations.proj, Equations.zero, hp0, hp1]
  dsimp only [tb]
  rw [eConjM, fieldM_node2_1, fieldM_node2_2,
    priorM_tableM sinkStepPR (lt_node2_1 11 a b),
    priorM_tableM sinkStepPR (lt_node2_2 11 a b)]
  rfl

theorem sinkM_other {e : M} (h : fieldM e 0 ≠ lit 11) : sinkM e = stopVM := by
  rw [sinkM, sinkPR, appendPR_eq]
  let tb := at1 (tablePR sinkStepPR) e
  change at2 sinkStepPR e tb = _
  unfold at2 sinkStepPR stopVPR
  have hp0 : push e (push tb Fin.elim0) 0 = e := rfl
  rw [pMatchIte, Equations.proj, hp0, ite_eq_right h, pNode2E, pNode0E, push_model, Equations.zero]
  rfl

theorem deskM_pos (a : M) : deskM (sPosM a) = stopVM := by
  unfold deskM deskPR stopVPR at1
  rw [pMatchIte, Equations.proj]
  change (if fieldM (sPosM a) 0 = lit 18 then _ else _) = _
  rw [sPosM, fieldM_node1_0, ite_eq_right (lit_ne (by decide)),
    pNode2E, pNode0E, push_model, Equations.zero]
  rfl

theorem deskM_neg (a : M) : deskM (sNegM a) = sinkM a := by
  unfold deskM deskPR at1
  rw [pMatchIte, Equations.proj]
  change (if fieldM (sNegM a) 0 = lit 18 then _ else _) = _
  rw [sNegM, fieldM_node1_0, ite_eq_left rfl, oneE, fieldE, Equations.proj]
  change sinkM (fieldM (sNegM a) 1) = _
  rw [sNegM, fieldM_node1_1]

/-! ### `firstSlotPR`, `lineSlotsPR`, and `lineDebtPR` in arbitrary PRA models -/

def firstSlotStepPR : PR 2 :=
  let y := PR.proj 0
  let st := PR.proj 1
  let s := one Aperture.Code.first st
  let j := one Aperture.Code.second st
  pair s (eqIf y s .zero (inc j))

def firstSlotPR : PR 2 :=
  one Aperture.Code.second (two (foldrPR firstSlotStepPR) (.proj 1) (pair (.proj 0) .zero))

def firstSlotM (s C : M) : M := at2 firstSlotPR s C

private theorem firstSlotStep_eval (y s j : M) :
    at2 firstSlotStepPR y (pairN s j) = pairN s (if y = s then Z else S j) := by
  unfold at2 firstSlotStepPR
  have hp0 : push y (push (pairN s j) Fin.elim0) 0 = y := rfl
  have hp1 : push y (push (pairN s j) Fin.elim0) 1 = pairN s j := rfl
  rw [pairE, oneE, Equations.proj, hp1, fE, fstPair]
  congr 1
  by_cases h : y = s
  · rw [eqIfSame _ _ _ _ _ (by rw [Equations.proj, oneE, Equations.proj, hp0, hp1, fE, fstPair]; exact h),
      ite_eq_left h, Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj, oneE, Equations.proj, hp0, hp1, fE, fstPair]; exact h),
      ite_eq_right h, incE, oneE, Equations.proj, hp1, gE, sndPair]

private theorem foldr_firstSlot_fst (s C : M) : F (foldrM firstSlotStepPR C (pairN s Z)) = s := by
  let f : PR 2 := one Aperture.Code.first (two (foldrPR firstSlotStepPR) (.proj 0) (pair (.proj 1) .zero))
  let g : PR 2 := .proj 1
  have fe : ∀ l : M, at2 f l s = F (foldrM firstSlotStepPR l (pairN s Z)) := by
    intro l; unfold at2 f
    rw [oneE, twoE, pairE, Equations.proj, Equations.proj, Equations.zero, fE]; rfl
  have ge : ∀ l : M, at2 g l s = s := fun l => by unfold at2 g; rw [Equations.proj]; rfl
  have res := list_induction_eq f g s
    (by rw [fe, ge, foldrM_Z, fstPair])
    (fun a w ih => by
      rw [fe, ge] at ih ⊢
      rw [foldrM_cons]
      have hpair : foldrM firstSlotStepPR w (pairN s Z) =
          pairN s (G (foldrM firstSlotStepPR w (pairN s Z))) := by
        conv => lhs; rw [← StockPairRaw.pair_eta (foldrM firstSlotStepPR w (pairN s Z))]
        rw [ih]
      rw [hpair, firstSlotStep_eval, fstPair])
    C
  rwa [fe, ge] at res

theorem firstSlotM_eq (s C : M) : firstSlotM s C = G (foldrM firstSlotStepPR C (pairN s Z)) := by
  unfold firstSlotM firstSlotPR at2
  rw [oneE, twoE, pairE, Equations.proj, Equations.proj, Equations.zero, gE]
  rfl

theorem firstSlotM_Z (s : M) : firstSlotM s Z = Z := by
  rw [firstSlotM_eq, foldrM_Z, sndPair]

theorem firstSlotM_cons (s y ys : M) :
    firstSlotM s (consN y ys) = if y = s then Z else S (firstSlotM s ys) := by
  rw [firstSlotM_eq, foldrM_cons]
  have hpair : foldrM firstSlotStepPR ys (pairN s Z) =
      pairN s (G (foldrM firstSlotStepPR ys (pairN s Z))) := by
    conv => lhs; rw [← StockPairRaw.pair_eta (foldrM firstSlotStepPR ys (pairN s Z))]
    rw [foldr_firstSlot_fst s ys]
  conv => lhs; arg 1; arg 3; rw [hpair]
  rw [firstSlotStep_eval, sndPair, firstSlotM_eq]

theorem firstSlot_hit {s C : M} (hm : memM s C = O) :
    firstSlotM s C <ₚ at1 lenPR C ∧ valAtM (firstSlotM s C) C = s := by
  let q : PR 2 :=
    chooseZero (eqIf (two memPR (.proj 1) (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (chooseZero (sub (inc (two firstSlotPR (.proj 1) (.proj 0))) (one lenPR (.proj 0)))
        (eqIf (valuePR (two firstSlotPR (.proj 1) (.proj 0)) (.proj 0)) (.proj 1) .zero (inc .zero))
        (inc .zero))
  have hq : ∀ xs : M, at2 q xs s = Z ↔
      (memM s xs = O → firstSlotM s xs <ₚ at1 lenPR xs ∧ valAtM (firstSlotM s xs) xs = s) := by
    intro xs
    unfold at2 q
    have hp0 : push xs (push s Fin.elim0) 0 = xs := rfl
    have hp1 : push xs (push s Fin.elim0) 1 = s := rfl
    rw [chooseE]
    by_cases h1 : memM s xs = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS, chooseE, subE, incE, twoE, oneE, Equations.proj, Equations.proj, hp0, hp1]
      change Aperture.PRA.cond (S (firstSlotM s xs) ⊖ₚ at1 lenPR xs) _ _ = Z ↔ _
      by_cases hlt : firstSlotM s xs <ₚ at1 lenPR xs
      · rw [hlt, condZ]
        by_cases hv : valAtM (firstSlotM s xs) xs = s
        · rw [eqIfSame _ _ _ _ _ (by rw [value_model, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact hv),
            Equations.zero]
          exact ⟨fun _ _ => ⟨hlt, hv⟩, fun _ => rfl⟩
        · rw [eqIfDiff _ _ _ _ _ (by rw [value_model, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact hv),
            incE, Equations.zero]
          exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (hv (f h1).2)⟩
      · rw [condNZ hlt, incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (hlt (f h1).1)⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ hm => False.elim (h1 hm), fun _ => rfl⟩
  have hall := strong_induction q s (fun xs ih => by
    rw [hq]
    intro hmem
    by_cases hz : xs = Z
    · rw [hz, memM_Z] at hmem; exact False.elim (zeroNeOne hmem)
    · have hlt : tail xs <ₚ xs := by
        have hs : S (tail xs) ≤ₚ S (pairN (Aperture.PRA.head xs) (tail xs)) := leSucc (sndSmall _ _)
        change S (tail xs) ≤ₚ consN (Aperture.PRA.head xs) (tail xs) at hs
        rwa [cons_eta xs hz] at hs
      rw [← cons_eta xs hz, memM_cons] at hmem
      rw [← cons_eta xs hz, firstSlotM_cons, lenPR_cons]
      by_cases heq : Aperture.PRA.head xs = s
      · rw [ite_eq_left heq, valAtM_cons_Z]
        exact ⟨leSucc (leZ _), heq⟩
      · rw [ite_eq_right heq] at hmem ⊢
        obtain ⟨h1, h2⟩ := (hq (tail xs)).mp (ih (tail xs) hlt) hmem
        rw [valAtM_cons_S]
        exact ⟨leSucc h1, h2⟩) C
  exact (hq C).mp hall hm

def lineSlotsStepPR : PR 3 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let F := PR.proj 2
  let f1 := field d 1
  let f2 := field d 2
  let s1 := priorPR d f1 t
  let s2 := priorPR d f2 t
  matchTag d 0 (pushPR (two firstSlotPR (pNode1 17 (pNode2 8 f1 f2)) F) .zero)
    (matchTag d 2 s1
    (matchTag d 3 (two appPR s1 s2)
    (matchTag d 4 s1
    (matchTag d 5 (two appPR s1 s2)
    (matchTag d 6 (two appPR s1 s2)
    (matchTag d 7 (priorPR d (field d 3) t) .zero))))))

def lineSlotsPR : PR 2 := appendAt lineSlotsStepPR
def lineSlotsM (d F : M) : M := at2 lineSlotsPR d F

def lineDebtStepPR : PR 2 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let d1 := priorPR d (field d 1) t
  let d2 := priorPR d (field d 2) t
  let d3 := priorPR d (field d 3) t
  matchTag d 2 (add (constN 2) d1)
    (matchTag d 3 (add (constN 3) (add d1 d2))
    (matchTag d 4 (add (constN 2) d1)
    (matchTag d 5 (add (constN 3) (add d1 d2))
    (matchTag d 6 (add (constN 3) (add d1 d2))
    (matchTag d 7 (add (constN 2) d3) (inc .zero))))))

def lineDebtPR : PR 1 := appendPR lineDebtStepPR
def lineDebtM (d : M) : M := at1 lineDebtPR d

/-! ### Exact `lineSlotsM` and `lineDebtM` unfolding lemmas -/

theorem lineSlotsM_unfold (d F : M) :
    let tb := at2 (tableAt lineSlotsStepPR) d F
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let s1 := valAtM (d ⊖ₚ S f1) tb
    let s2 := valAtM (d ⊖ₚ S f2) tb
    let s3 := valAtM (d ⊖ₚ S (fieldM d 3)) tb
    let t := fieldM d 0
    lineSlotsM d F =
      if t = lit 0 then consN (firstSlotM (sPosM (eEqM f1 f2)) F) Z
      else if t = lit 2 then s1
      else if t = lit 3 then app s1 s2
      else if t = lit 4 then s1
      else if t = lit 5 then app s1 s2
      else if t = lit 6 then app s1 s2
      else if t = lit 7 then s3
      else Z := by
  intro tb f1 f2 s1 s2 s3 t
  rw [lineSlotsM, lineSlotsPR, appendAt_eq]
  change at3 lineSlotsStepPR d tb F = _
  unfold at3 lineSlotsStepPR
  have hp0 : push d (push tb (push F Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push F Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push F Fin.elim0)) 2 = F := rfl
  simp only [pMatchIte, push_model, twoE, pNode1E, pNode2E, priorE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1, hp2, app_exact]
  rfl

theorem lineDebtM_unfold (d : M) :
    let tb := at1 (tablePR lineDebtStepPR) d
    let d1 := valAtM (d ⊖ₚ S (fieldM d 1)) tb
    let d2 := valAtM (d ⊖ₚ S (fieldM d 2)) tb
    let d3 := valAtM (d ⊖ₚ S (fieldM d 3)) tb
    let t := fieldM d 0
    lineDebtM d =
      if t = lit 2 then lit 2 ⊕ₚ d1
      else if t = lit 3 then lit 3 ⊕ₚ (d1 ⊕ₚ d2)
      else if t = lit 4 then lit 2 ⊕ₚ d1
      else if t = lit 5 then lit 3 ⊕ₚ (d1 ⊕ₚ d2)
      else if t = lit 6 then lit 3 ⊕ₚ (d1 ⊕ₚ d2)
      else if t = lit 7 then lit 2 ⊕ₚ d3
      else O := by
  intro tb d1 d2 d3 t
  rw [lineDebtM, lineDebtPR, appendPR_eq]
  change at2 lineDebtStepPR d tb = _
  unfold at2 lineDebtStepPR
  have hp0 : push d (push tb Fin.elim0) 0 = d := rfl
  have hp1 : push d (push tb Fin.elim0) 1 = tb := rfl
  simp only [pMatchIte, addE, constN, const_model, priorE, fieldE, incE, Equations.proj,
    Equations.zero, hp0, hp1]
  rfl

/-! ### Ambient-roof monotonicity of `memM` and `lineCheckM` -/

theorem memM_cons_tail {x r C : M} (hm : memM x C = O) : memM x (consN r C) = O := by
  rw [memM_cons]
  by_cases h : r = x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact hm

theorem lineCheckM_cons_C {d r C : M} (hok : lineCheckM d C = O) :
    lineCheckM d (consN r C) = O := by
  let q : PR 2 :=
    chooseZero (eqIf (two lineCheckPR (.proj 0) (one Aperture.Code.first (.proj 1)))
        (inc .zero) (inc .zero) .zero) .zero
      (eqIf (two lineCheckPR (.proj 0)
          (pushPR (one Aperture.Code.second (.proj 1)) (one Aperture.Code.first (.proj 1))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x (pairN C r) = Z ↔
      (lineCheckM x C = O → lineCheckM x (consN r C) = O) := by
    intro x
    unfold at2 q
    have hp0 : push x (push (pairN C r) Fin.elim0) 0 = x := rfl
    have hp1 : push x (push (pairN C r) Fin.elim0) 1 = pairN C r := rfl
    rw [chooseE]
    by_cases h1 : lineCheckM x C = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, fstPair, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : lineCheckM x (consN r C) = O
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, push_model, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair, incE, Equations.zero]; exact h2),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, push_model, oneE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, gE, fstPair, sndPair, incE, Equations.zero]; exact h2),
          incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, oneE, Equations.proj, Equations.proj, hp0, hp1, fE, fstPair, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q (pairN C r) (fun x ih => by
    rw [hq]
    intro hx
    have hu1 := lineCheck_unfold x C
    have hu2 := lineCheck_unfold x (consN r C)
    dsimp only at hu1 hu2
    rw [hx] at hu1
    rw [hu2]
    by_cases t0 : fieldM x 0 = lit 0
    · rw [ite_eq_left t0] at hu1 ⊢; exact memM_cons_tail hu1.symm
    rw [ite_eq_right t0] at hu1 ⊢
    have hnz : x ≠ Z := fun ez => t0 (by rw [ez, fieldM_Z]; rfl)
    have hlt1 : fieldM x 1 <ₚ x := fieldM_lt_any hnz 1
    have hlt2 : fieldM x 2 <ₚ x := fieldM_lt_any hnz 2
    have hlt3 : fieldM x 3 <ₚ x := fieldM_lt_any hnz 3
    have hc1 := priorM_tableAtM lineCheckStep C hlt1
    have hc2 := priorM_tableAtM lineCheckStep C hlt2
    have hc3 := priorM_tableAtM lineCheckStep C hlt3
    have hd1 := priorM_tableAtM lineCheckStep (consN r C) hlt1
    have hd2 := priorM_tableAtM lineCheckStep (consN r C) hlt2
    have hd3 := priorM_tableAtM lineCheckStep (consN r C) hlt3
    by_cases t1 : fieldM x 0 = lit 1
    · rw [ite_eq_left t1]
    rw [ite_eq_right t1] at hu1 ⊢
    by_cases t2 : fieldM x 0 = lit 2
    · rw [ite_eq_left t2, hc1] at hu1; rw [ite_eq_left t2, hd1]
      exact (hq _).mp (ih _ hlt1) hu1.symm
    rw [ite_eq_right t2] at hu1 ⊢
    by_cases t3 : fieldM x 0 = lit 3
    · rw [ite_eq_left t3, hc1, hc2] at hu1; rw [ite_eq_left t3, hd1, hd2]
      obtain ⟨a1, rest⟩ := ite_one_iff.mp hu1.symm
      obtain ⟨a2, a3⟩ := ite_one_iff.mp rest
      exact ite_one_iff.mpr ⟨(hq _).mp (ih _ hlt1) a1,
        ite_one_iff.mpr ⟨(hq _).mp (ih _ hlt2) a2, a3⟩⟩
    rw [ite_eq_right t3] at hu1 ⊢
    by_cases t4 : fieldM x 0 = lit 4
    · rw [ite_eq_left t4, hc1] at hu1; rw [ite_eq_left t4, hd1]
      exact (hq _).mp (ih _ hlt1) hu1.symm
    rw [ite_eq_right t4] at hu1 ⊢
    by_cases t5 : fieldM x 0 = lit 5
    · rw [ite_eq_left t5, hc1, hc2] at hu1; rw [ite_eq_left t5, hd1, hd2]
      obtain ⟨a1, a2⟩ := ite_one_iff.mp hu1.symm
      exact ite_one_iff.mpr ⟨(hq _).mp (ih _ hlt1) a1, (hq _).mp (ih _ hlt2) a2⟩
    rw [ite_eq_right t5] at hu1 ⊢
    by_cases t6 : fieldM x 0 = lit 6
    · rw [ite_eq_left t6, hc1, hc2] at hu1; rw [ite_eq_left t6, hd1, hd2]
      obtain ⟨a1, a2⟩ := ite_one_iff.mp hu1.symm
      exact ite_one_iff.mpr ⟨(hq _).mp (ih _ hlt1) a1, (hq _).mp (ih _ hlt2) a2⟩
    rw [ite_eq_right t6] at hu1 ⊢
    by_cases t7 : fieldM x 0 = lit 7
    · rw [ite_eq_left t7, hc3] at hu1; rw [ite_eq_left t7, hd3]
      obtain ⟨a3, heq⟩ := ite_one_iff.mp hu1.symm
      exact ite_one_iff.mpr ⟨(hq _).mp (ih _ hlt3) a3, heq⟩
    rw [ite_eq_right t7] at hu1 ⊢
    by_cases t8 : fieldM x 0 = lit 8
    · rw [ite_eq_left t8]
    rw [ite_eq_right t8] at hu1 ⊢
    by_cases t9 : fieldM x 0 = lit 9
    · rw [ite_eq_left t9]
    rw [ite_eq_right t9] at hu1 ⊢
    by_cases t10 : fieldM x 0 = lit 10
    · rw [ite_eq_left t10]
    rw [ite_eq_right t10] at hu1 ⊢
    by_cases t11 : fieldM x 0 = lit 11
    · rw [ite_eq_left t11]
    rw [ite_eq_right t11] at hu1
    exact False.elim (oneNeZero hu1)) d
  exact (hq d).mp hall hok

/-! ### Static source-compiler interface `CodeBackend` -/

/-- Purely static PR source-compiler interface consumed by the generic coded Stock runtime.
Instantiating this interface with `planPR` + `fromTree` + `provesPR` discharges the
remaining source-specific obligation for the unconditional object-PRA descent theorem. -/
structure CodeBackend where
  /-- Compiled `Plan` word for a delayed code `c`. -/
  codePlan : PR 1
  /-- Typing check `at2 codeOk c F = O` for delayed code `c` in frame `F : Br`. -/
  codeOk : PR 2
  /-- One-step instruction expansion `at2 codeExpand c F` (tags 0..14). -/
  codeExpand : PR 2
  /-- Eigen-parameter freshness predicate `at2 freshOk (pairN s n) (pairN a F) = O`. -/
  freshOk : PR 2
  /-- Term sort predicate `at2 termOk s t = O`. -/
  termOk : PR 2
  /-- Eigen-parameter specialization `at2 codeSpec c (pairN (pairN s n) t)`. -/
  codeSpec : PR 2
  /-- Initial `(C0, c0)` produced from an accepted contradiction proof code `p`. -/
  initRoot : PR 1

/-- Exact arbitrary-PRA-model laws required of a `CodeBackend`. -/
structure CodeBackend.Laws (M : Type) [Ops M] [Model M] (B : CodeBackend) : Prop where
  plan_nz : ∀ c F : M, at2 B.codeOk c F = O → at1 B.codePlan c ≠ Z
  spec_plan : ∀ c s n a F t : M,
    at2 B.freshOk (pairN s n) (pairN a F) = O →
    at2 B.termOk s t = O →
    at2 B.codeOk c (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O →
    at1 B.codePlan (at2 B.codeSpec c (pairN (pairN s n) t)) = at1 B.codePlan c
  spec_ok : ∀ c s n a F t : M,
    at2 B.freshOk (pairN s n) (pairN a F) = O →
    at2 B.termOk s t = O →
    at2 B.codeOk c (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O →
    at2 B.codeOk (at2 B.codeSpec c (pairN (pairN s n) t))
      (consN (sNegM (at2 plugPR (pairN a Z) t)) F) = O
  init_bad : ∀ p : M, at1 provesPR p = O → badRoofM (F (at1 B.initRoot p)) = O
  init_canon : ∀ p m : M, at1 provesPR p = O →
    memM m (F (at1 B.initRoot p)) = O → m = sNegM (fieldM m 1)
  init_ok : ∀ p : M, at1 provesPR p = O →
    at2 B.codeOk (G (at1 B.initRoot p)) (F (at1 B.initRoot p)) = O
  init_price : ∀ p : M, at1 provesPR p = O →
    at2 fillPR (at1 B.codePlan (G (at1 B.initRoot p))) (seatsM (F (at1 B.initRoot p))) =
      at1 closedPR p
  /-- Soundness of one-step expansion `ins := at2 B.codeExpand c F` on any typed code `c`. -/
  expand_sound : ∀ c F : M, at2 B.codeOk c F = O →
    let ins := at2 B.codeExpand c F
    let tag := fieldM ins 0
    let p := at1 B.codePlan c
    (tag = lit 0 ∧
      let is := fieldM ins 1; let D := fieldM ins 2; let c' := fieldM ins 3
      (∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR F) ∧
      selectRowsM is F = D ∧ at2 B.codeOk c' D = O ∧ p = thinM is (at1 B.codePlan c')) ∨
    (tag = lit 1 ∧
      let a := fieldM ins 1; let cL := fieldM ins 2; let cR := fieldM ins 3
      at2 B.codeOk cL (consN (sNegM a) F) = O ∧ at2 B.codeOk cR (consN (sPosM a) F) = O ∧
      p = cutM (at1 B.codePlan cL) (at1 B.codePlan cR)) ∨
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 B.codeOk c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (at1 B.codePlan c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 B.codeOk cL (consN (sNegM a) F) = O ∧ at2 B.codeOk cR (consN (sNegM b) F) = O ∧
      p = offerM i (at1 B.codePlan cL) (at1 B.codePlan cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 B.freshOk (pairN s n) (pairN a F) = O ∧
      at2 B.codeOk c' (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O ∧
      p = familyM i (at1 B.codePlan c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 B.codeOk c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (at1 B.codePlan c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 B.codeOk c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (at1 B.codePlan c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 B.termOk s t = O ∧
      at2 B.codeOk c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = extendM i selectBodyM (at1 B.codePlan c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 B.codeOk c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = aliasAtM i (at1 B.codePlan c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 B.codeOk c' (consN (sNegM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = aliasAtM i (at1 B.codePlan c')) ∨
    (tag = lit 10 ∧
      let i := fieldM ins 1
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM ∧ p = haltAtM i) ∨
    (tag = lit 11 ∧
      let i := fieldM ins 1; let j := fieldM ins 2; let a := fieldM ins 3
      i <ₚ at1 lenPR F ∧ j <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM j F = sNegM a ∧ p = linkM i j) ∨
    (tag = lit 12 ∧
      let i := fieldM ins 1; let d := fieldM ins 2
      i <ₚ at1 lenPR F ∧ lineCheckM d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (lineSlotsM d F) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      lineCheckM d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (lineSlotsM d F) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 B.codeOk c' F = O ∧ p = planReserveM (at1 B.codePlan c'))

/-! ### Coded `Cell` (tags 0..15), `Kont` (tags 0..10), and `Cmd` (tags 0..3) constructors -/

def cNeutralM (m : M) : M := node1M 0 m
def cClosM (F c g : M) : M := node3M 1 F c g
def cPairM (u v : M) : M := node2M 2 u v
def cSplitM (F c g : M) : M := node3M 3 F c g
def cFamilyM (s n a F c g : M) : M := node6M 4 s n a F c g
def cDenyM (q : M) : M := node1M 5 q
def cAffirmM (p : M) : M := node1M 6 p
def cNegOutM (p : M) : M := node1M 7 p
def cPosOutM (q : M) : M := node1M 8 q
def cSpecOutM (t p : M) : M := node2M 9 t p
def cRequestM (s a t q : M) : M := node4M 10 s a t q
def cLineM (d : M) : M := node1M 11 d
def cTakeLineM (j : M) : M := node1M 12 j
def cStopM : M := node0M 13
def cCastPM (b z p : M) : M := node3M 14 b z p
def cCastNM (b z q : M) : M := node3M 15 b z q

def kUseM (q : M) : M := node1M 0 q
def kRefuteM (x : M) : M := node1M 1 x
def kSymM (t : M) : M := node1M 2 t
def kSuccM (t : M) : M := node1M 3 t
def kInjM (t : M) : M := node1M 4 t
def kTransLM (d F g t : M) : M := node4M 5 d F g t
def kTransRM (d t : M) : M := node2M 6 d t
def kAddLM (d F g t : M) : M := node4M 7 d F g t
def kAddRM (d t : M) : M := node2M 8 d t
def kMulLM (d F g t : M) : M := node4M 9 d F g t
def kMulRM (d t : M) : M := node2M 10 d t

def cmdExecM (F c g : M) : M := node3M 0 F c g
def cmdPlayM (p q z : M) : M := node3M 1 p q z
def cmdArithM (d F g j : M) : M := node4M 2 d F g j
def cmdRetLineM (d j : M) : M := node2M 3 d j

/-! ### Mutual PR price (`priceInfoPR`) and debt (`kontDebtPR`) -/

section Machine
variable (B : CodeBackend)

/-- Mutual PR price computation `(cellPrice, (envPrice, kontPrice))` for every word `w`. -/
def priceInfoStepPR : PR 2 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let f1 := field w 1
  let f2 := field w 2
  let f3 := field w 3
  let f4 := field w 4
  let f5 := field w 5
  let f6 := field w 6
  let cp := fun x => one Aperture.Code.first (priorPR w x tb)
  let ep := fun x => one Aperture.Code.first (one Aperture.Code.second (priorPR w x tb))
  let kp := fun x => one Aperture.Code.second (one Aperture.Code.second (priorPR w x tb))
  let outV := fun x => pNode2 2 sendPR (pushPR x .zero)
  let firstV := fun x => pNode2 2 takePR (pushPR x .zero)
  let negOutV := fun x => pNode2 2 denyOutPR (pushPR x .zero)
  let posOutV := fun x => pNode2 2 affirmOutPR (pushPR x .zero)
  let selectV := fun x => pNode2 2 selectBodyPR (pushPR x .zero)
  let useLineV := fun x => pNode2 2 useLinePR (pushPR x .zero)
  let cVal :=
    matchTag w 0 (one deskPR f1)
      (matchTag w 1 (pNode2 2 (one B.codePlan f2) (ep f3))
      (matchTag w 2 (outV (pNode2 1 (cp f1) (cp f2)))
      (matchTag w 3 (pNode2 2 (pNode1 12 (one B.codePlan f2)) (ep f3))
      (matchTag w 4 (outV (pNode2 2 (one B.codePlan f5) (ep f6)))
      (matchTag w 5 (outV (cp f1))
      (matchTag w 6 (firstV (cp f1))
      (matchTag w 7 (negOutV (cp f1))
      (matchTag w 8 (posOutV (cp f1))
      (matchTag w 9 (selectV (cp f2))
      (matchTag w 10 (outV (cp f4))
      (matchTag w 11 (outV .zero)
      (matchTag w 12 (kp f1)
      (matchTag w 13 stopVPR
      (matchTag w 14 (cp f3)
      (matchTag w 15 (cp f3) .zero)))))))))))))))
  let eVal :=
    chooseZero w .zero (pushPR (cp (hd w)) (ep (tl w)))
  let kVal :=
    matchTag w 0 (useLineV (cp f1))
      (matchTag w 1 stopVPR
      (matchTag w 2 (kp f1)
      (matchTag w 3 (kp f1)
      (matchTag w 4 (kp f1)
      (matchTag w 5 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two lineSlotsPR f1 f2))
      (matchTag w 6 (kp f2)
      (matchTag w 7 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two lineSlotsPR f1 f2))
      (matchTag w 8 (kp f2)
      (matchTag w 9 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two lineSlotsPR f1 f2))
      (matchTag w 10 (kp f2) .zero))))))))))
  pair cVal (pair eVal kVal)

def priceInfoPR : PR 1 := appendPR (priceInfoStepPR B)
def cellPricePR : PR 1 := one Aperture.Code.first (priceInfoPR B)
def envPricePR : PR 1 := one Aperture.Code.first (one Aperture.Code.second (priceInfoPR B))
def kontPricePR : PR 1 := one Aperture.Code.second (one Aperture.Code.second (priceInfoPR B))

def cellPriceM (w : M) : M := at1 (cellPricePR B) w
def envPriceM (w : M) : M := at1 (envPricePR B) w
def kontPriceM (w : M) : M := at1 (kontPricePR B) w

def kontDebtStepPR : PR 2 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let d1 := priorPR w (field w 1) tb
  let d2 := priorPR w (field w 2) tb
  let d4 := priorPR w (field w 4) tb
  matchTag w 0 (inc .zero)
    (matchTag w 1 (inc .zero)
    (matchTag w 2 (inc d1)
    (matchTag w 3 (inc d1)
    (matchTag w 4 (inc d1)
    (matchTag w 5 (add (constN 2) (add (one lineDebtPR (field w 1)) d4))
    (matchTag w 6 (inc d2)
    (matchTag w 7 (add (constN 2) (add (one lineDebtPR (field w 1)) d4))
    (matchTag w 8 (inc d2)
    (matchTag w 9 (add (constN 2) (add (one lineDebtPR (field w 1)) d4))
    (matchTag w 10 (inc d2) .zero))))))))))

def kontDebtPR : PR 1 := appendPR kontDebtStepPR
def kontDebtM (j : M) : M := at1 kontDebtPR j

/-! ### Mutual PR validity-and-type synthesis `checkInfoPR` -/

/-- Mutual PR `(cellInfo, (envInfo, kontInfo))` at ambient roof `C`, where each component
is `pairN ok ty` (`ok = O` iff valid). -/
def checkInfoStepPR : PR 3 :=
  let w := PR.proj 0
  let tb := PR.proj 1
  let C := PR.proj 2
  let f1 := field w 1
  let f2 := field w 2
  let f3 := field w 3
  let f4 := field w 4
  let f5 := field w 5
  let f6 := field w 6
  let cOk := fun x => one Aperture.Code.first (one Aperture.Code.first (priorPR w x tb))
  let cTy := fun x => one Aperture.Code.second (one Aperture.Code.first (priorPR w x tb))
  let eOk := fun x => one Aperture.Code.first (one Aperture.Code.first (one Aperture.Code.second (priorPR w x tb)))
  let eTy := fun x => one Aperture.Code.second (one Aperture.Code.first (one Aperture.Code.second (priorPR w x tb)))
  let kOk := fun x => one Aperture.Code.first (one Aperture.Code.second (one Aperture.Code.second (priorPR w x tb)))
  let kTy := fun x => one Aperture.Code.second (one Aperture.Code.second (one Aperture.Code.second (priorPR w x tb)))
  let isPos := fun s => pEq s (pNode1 17 (field s 1))
  let isNeg := fun s => pEq s (pNode1 18 (field s 1))
  let body := fun s => field s 1
  let bad := pair .zero .zero
  -- Cell checks
  let cInfo :=
    matchTag w 0 (pair (pAnd (two memPR f1 C) (chooseZero (isPos f1) (isNeg f1) (inc .zero))) f1)
      (matchTag w 1
        (let ok := pAnd (chooseZero f1 .zero (inc .zero))
          (pAnd (isNeg (hd f1)) (pAnd (two B.codeOk f2 f1) (pAnd (eOk f3) (pEq (eTy f3) (tl f1)))))
         pair ok (pNode1 17 (body (hd f1))))
      (matchTag w 2
        (let ok := pAnd (cOk f1) (pAnd (cOk f2) (pAnd (isPos (cTy f1)) (isPos (cTy f2))))
         pair ok (pNode1 17 (pNode2 11 (body (cTy f1)) (body (cTy f2)))))
      (matchTag w 3
        (let h1 := hd f1
         let h2 := hd (tl f1)
         let ok := pAnd (chooseZero f1 .zero (inc .zero))
          (pAnd (chooseZero (tl f1) .zero (inc .zero))
          (pAnd (isPos h1) (pAnd (isPos h2)
          (pAnd (two B.codeOk f2 f1) (pAnd (eOk f3) (pEq (eTy f3) (tl (tl f1))))))))
         pair ok (pNode1 18 (pNode2 11 (body h1) (body h2))))
      (matchTag w 4
        (let inst := two plugPR (pair f3 .zero) (pNode2 0 f1 f2)
         let ok := pAnd (two B.freshOk (pair f1 f2) (pair f3 f4))
          (pAnd (two B.codeOk f5 (pushPR (pNode1 18 inst) f4)) (pAnd (eOk f6) (pEq (eTy f6) f4)))
         pair ok (pNode1 17 (pNode2 12 f1 f3)))
      (matchTag w 5
        (let ok := pAnd (cOk f1) (isNeg (cTy f1))
         pair ok (pNode1 17 (pNode1 10 (body (cTy f1)))))
      (matchTag w 6
        (let ok := pAnd (cOk f1) (isPos (cTy f1))
         pair ok (pNode1 18 (pNode1 10 (body (cTy f1)))))
      (matchTag w 7
        (let t1 := cTy f1
         let ok := pAnd (cOk f1) (pAnd (isPos t1) (pEq (body t1) (pNode1 10 (field (body t1) 1))))
         pair ok (pNode1 18 (field (body t1) 1)))
      (matchTag w 8
        (let t1 := cTy f1
         let ok := pAnd (cOk f1) (pAnd (isNeg t1) (pEq (body t1) (pNode1 10 (field (body t1) 1))))
         pair ok (pNode1 17 (field (body t1) 1)))
      (matchTag w 9
        (let t2 := cTy f2
         let s := field (body t2) 1
         let a := field (body t2) 2
         let ok := pAnd (cOk f2) (pAnd (isPos t2)
          (pAnd (pEq (body t2) (pNode2 12 s a)) (two B.termOk s f1)))
         pair ok (pNode1 17 (two plugPR (pair a .zero) f1)))
      (matchTag w 10
        (let inst := two plugPR (pair f2 .zero) f3
         let ok := pAnd (two B.termOk f1 f3) (pAnd (cOk f4) (pEq (cTy f4) (pNode1 18 inst)))
         pair ok (pNode1 18 (pNode2 12 f1 f2)))
      (matchTag w 11
        (let e := one lineEndsPR f1
         pair (two lineCheckPR f1 C) (pNode1 17 (pNode2 8 (one Aperture.Code.first e) (one Aperture.Code.second e))))
      (matchTag w 12
        (let e := kTy f1
         pair (kOk f1) (pNode1 18 (pNode2 8 (one Aperture.Code.first e) (one Aperture.Code.second e))))
      (matchTag w 13 (pair (inc .zero) (pNode1 18 (pNode0 7)))
      (matchTag w 14
        (let t3 := cTy f3
         let ok := pAnd (cOk f3) (pAnd (isPos t3)
          (pEq (two (zigEndPR rootBetaPR) f2 (body t3)) (pair (inc .zero) f1)))
         pair ok (pNode1 17 f1))
      (matchTag w 15
        (let t3 := cTy f3
         let ok := pAnd (cOk f3) (pAnd (isNeg t3)
          (pEq (two (zigEndPR rootBetaPR) f2 (body t3)) (pair (inc .zero) f1)))
         pair ok (pNode1 18 f1))
        bad)))))))))))))))
  -- Env checks
  let eInfo :=
    chooseZero w (pair (inc .zero) .zero)
      (pair (pAnd (cOk (hd w)) (eOk (tl w))) (pushPR (cTy (hd w)) (eTy (tl w))))
  -- Kont checks
  let kInfo :=
    matchTag w 0
      (let t1 := cTy f1
       let ok := pAnd (cOk f1) (pAnd (isNeg t1)
        (pEq (body t1) (pNode2 8 (field (body t1) 1) (field (body t1) 2))))
       pair ok (pair (field (body t1) 1) (field (body t1) 2)))
      (matchTag w 1 (pair (inc .zero) (pair (pNode1 3 f1) (pNode0 2)))
      (matchTag w 2
        (let e := kTy f1
         pair (kOk f1) (pair (one Aperture.Code.second e) (one Aperture.Code.first e)))
      (matchTag w 3
        (let e := kTy f1
         let l := one Aperture.Code.first e
         let r := one Aperture.Code.second e
         let ok := pAnd (kOk f1)
          (pAnd (pEq l (pNode1 3 (field l 1))) (pEq r (pNode1 3 (field r 1))))
         pair ok (pair (field l 1) (field r 1)))
      (matchTag w 4
        (let e := kTy f1
         pair (kOk f1) (pair (pNode1 3 (one Aperture.Code.first e)) (pNode1 3 (one Aperture.Code.second e))))
      (matchTag w 5
        (let ed := one lineEndsPR f1
         let et := kTy f4
         let ok := pAnd (two lineCheckPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
          (pAnd (kOk f4) (pEq (one Aperture.Code.second ed) (one Aperture.Code.second et)))))
         pair ok (pair (one Aperture.Code.first et) (one Aperture.Code.first ed)))
      (matchTag w 6
        (let ed := one lineEndsPR f1
         let et := kTy f2
         let ok := pAnd (two lineCheckPR f1 C) (pAnd (kOk f2)
          (pEq (one Aperture.Code.first ed) (one Aperture.Code.first et)))
         pair ok (pair (one Aperture.Code.second ed) (one Aperture.Code.second et)))
      (matchTag w 7
        (let ed := one lineEndsPR f1
         let et := kTy f4
         let l := one Aperture.Code.first et
         let r := one Aperture.Code.second et
         let ok := pAnd (two lineCheckPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
          (pAnd (kOk f4) (pAnd (pEq l (pNode2 4 (field l 1) (field l 2)))
          (pAnd (pEq r (pNode2 4 (field r 1) (field r 2)))
          (pAnd (pEq (field l 2) (one Aperture.Code.first ed))
                (pEq (field r 2) (one Aperture.Code.second ed))))))))
         pair ok (pair (field l 1) (field r 1)))
      (matchTag w 8
        (let ed := one lineEndsPR f1
         let et := kTy f2
         let l := one Aperture.Code.first et
         let r := one Aperture.Code.second et
         let ok := pAnd (two lineCheckPR f1 C) (pAnd (kOk f2)
          (pAnd (pEq l (pNode2 4 (field l 1) (field l 2)))
          (pAnd (pEq r (pNode2 4 (field r 1) (field r 2)))
          (pAnd (pEq (field l 1) (one Aperture.Code.first ed))
                (pEq (field r 1) (one Aperture.Code.second ed))))))
         pair ok (pair (field l 2) (field r 2)))
      (matchTag w 9
        (let ed := one lineEndsPR f1
         let et := kTy f4
         let l := one Aperture.Code.first et
         let r := one Aperture.Code.second et
         let ok := pAnd (two lineCheckPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
          (pAnd (kOk f4) (pAnd (pEq l (pNode2 5 (field l 1) (field l 2)))
          (pAnd (pEq r (pNode2 5 (field r 1) (field r 2)))
          (pAnd (pEq (field l 2) (one Aperture.Code.first ed))
                (pEq (field r 2) (one Aperture.Code.second ed))))))))
         pair ok (pair (field l 1) (field r 1)))
      (matchTag w 10
        (let ed := one lineEndsPR f1
         let et := kTy f2
         let l := one Aperture.Code.first et
         let r := one Aperture.Code.second et
         let ok := pAnd (two lineCheckPR f1 C) (pAnd (kOk f2)
          (pAnd (pEq l (pNode2 5 (field l 1) (field l 2)))
          (pAnd (pEq r (pNode2 5 (field r 1) (field r 2)))
          (pAnd (pEq (field l 1) (one Aperture.Code.first ed))
                (pEq (field r 1) (one Aperture.Code.second ed))))))
         pair ok (pair (field l 2) (field r 2)))
        bad))))))))))
  pair cInfo (pair eInfo kInfo)

def checkInfoPR : PR 2 := appendAt (checkInfoStepPR B)
def cellOkPR : PR 2 := one Aperture.Code.first (one Aperture.Code.first (checkInfoPR B))
def cellTyPR : PR 2 := one Aperture.Code.second (one Aperture.Code.first (checkInfoPR B))
def envOkPR : PR 2 := one Aperture.Code.first (one Aperture.Code.first (one Aperture.Code.second (checkInfoPR B)))
def envTyPR : PR 2 := one Aperture.Code.second (one Aperture.Code.first (one Aperture.Code.second (checkInfoPR B)))
def kontOkPR : PR 2 := one Aperture.Code.first (one Aperture.Code.second (one Aperture.Code.second (checkInfoPR B)))
def kontTyPR : PR 2 := one Aperture.Code.second (one Aperture.Code.second (one Aperture.Code.second (checkInfoPR B)))

def cellOkM (w C : M) : M := at2 (cellOkPR B) w C
def cellTyM (w C : M) : M := at2 (cellTyPR B) w C
def envOkM (w C : M) : M := at2 (envOkPR B) w C
def envTyM (w C : M) : M := at2 (envTyPR B) w C
def kontOkM (w C : M) : M := at2 (kontOkPR B) w C
def kontTyM (w C : M) : M := at2 (kontTyPR B) w C

end Machine

#print axioms mapM_selectRowsM
#print axioms sinkM_conj
#print axioms deskM_neg
#print axioms firstSlot_hit
#print axioms lineSlotsM_unfold
#print axioms lineDebtM_unfold
#print axioms lineCheckM_cons_C

end StockSponsor.PRA

import StockSponsorPRAStrip
import StockSponsorPRAWalletBridge

/-!
**Search terms** · arbitrary PRA model | coded Stock runtime |
exec play arith retLine | runtimeWallet | CodeBackend to WalletSpec |
object-PRA conditional descent | Derives plain [] targetMatrix

Constructs the complete PR-coded Stock runtime machine `runtimeWallet B : WalletSpec`
parametrized by any static source-compiler `B : CodeBackend`, and proves in every
PRA model `[Ops M] [Model M]` from `B.Laws M`:
1. `initOk` and `initPrice` (initializing `(C0, exec C0 c0 (seatsCells C0))` from `provesPR p = O`).
2. `exec_step` (all 15 `Instr` cases via `B.expand_sound`, `fillPR_*`, and `debit_cap`).
3. `play_step` (cast stripping via `stripPR`, `badPositiveM`, `badNegativeM`, `noClashEM`,
   `nearAmbient_rigid`, `zig_rigidEq`, `badConsM`, `checkInfo_cons_C`, `B.spec_plan`/`B.spec_ok`,
   and all 1-, 2-, and 3-step `debit_*` laws).
4. `arith_step` (all 12 `Line` cases: `hyp` paid via `debit_arith_hyp` + `firstSlot_hit`,
   11 quiet cases with strict debt decrease).
5. `retLine_step` (all 11 `Kont` cases: `kUseM` paid via `debit_retLine_use`, `kRefuteM`
   contradiction via `noImpossibleM`, 9 quiet cases with strict debt decrease).
6. Assembly of `runtimeWallet_local : B.Laws M → (runtimeWallet B).Local M`,
   `runtime_derives`, and `runtime_order_derives` via `StockSponsor.PRA.Object.descent_byModels`.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl)
open Aperture.PRA
open Aperture.PRA.Object (Derives plain)
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawBad (rawBadPR)
open StockIndexedUnifiedPRRawPlug (plugPR)
open StockSponsor.Number (selectRows fillPR nextPR withdrawPR closedPR)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (lessPR certifiedPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

local macro "peel_tag" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)] $(loc)?
    | rw [ite_eq_right (lit_ne (by decide))] $(loc)?)

private theorem fieldM_sPos (a : M) : fieldM (sPosM a) 1 = a := by rw [sPosM, fieldM_node1_1]
private theorem fieldM_sNeg (a : M) : fieldM (sNegM a) 1 = a := by rw [sNegM, fieldM_node1_1]

/-! ### Elementary debt arithmetic inequalities in arbitrary PRA models -/

private theorem add_O_left (a : M) : O ⊕ₚ a = S a := by
  rw [O, addSucc, addZero]

private theorem add_lit2_left (a : M) : lit 2 ⊕ₚ a = S (S a) := by
  rw [lit_succ 1, addSucc, lit_one, add_O_left]

private theorem add_lit3_left (a : M) : lit 3 ⊕ₚ a = S (S (S a)) := by
  rw [lit_succ 2, addSucc, add_lit2_left]

private theorem lt_add_O (a : M) : a <ₚ O ⊕ₚ a := by
  rw [add_O_left]; exact leR (S a)

private theorem lt_add_lit2_S (a b : M) : a ⊕ₚ S b <ₚ (lit 2 ⊕ₚ a) ⊕ₚ b := by
  rw [add_lit2_left, addSucc, addSucc, addComm a (S b), addSucc, addComm b a]
  exact leR _

private theorem lt_add_lit3_lit2 (a b c : M) :
    a ⊕ₚ (lit 2 ⊕ₚ (b ⊕ₚ c)) <ₚ (lit 3 ⊕ₚ (a ⊕ₚ b)) ⊕ₚ c := by
  rw [add_lit2_left, add_lit3_left, addSucc, addSucc, addSucc, addAssoc a b c]
  rw [addComm a (S (S (b ⊕ₚ c))), addSucc, addSucc, addComm (b ⊕ₚ c) a]
  exact leR _

private theorem lt_S_self (a : M) : a <ₚ S a := leR (S a)

private theorem lt_add_lit2_S_right (a b : M) : a ⊕ₚ S b <ₚ lit 2 ⊕ₚ (a ⊕ₚ b) := by
  rw [add_lit2_left, addComm a (S b), addSucc, addComm b a]
  exact leR _

/-! ### PR definitions for the coded Stock runtime machine -/

section RuntimeDef
variable (B : CodeBackend)

def execNextPR : PR 2 :=
  let C := PR.proj 0
  let cmd := PR.proj 1
  let F := field cmd 1
  let c := field cmd 2
  let g := field cmd 3
  let ins := two B.codeExpand c F
  let i1 := field ins 1
  let i2 := field ins 2
  let i3 := field ins 3
  let i4 := field ins 4
  let i5 := field ins 5
  let inst7 := two plugPR (pair i3 .zero) i4
  let orig8 := pNode2 9 (pNode2 6 i2 i3) i4
  let z8 := pushPR (pNode2 0 orig8 inst7) .zero
  let nextCmd :=
    matchTag ins 0 (pNode3 0 i2 i3 (selectRows i1 g))
      (matchTag ins 1 (pNode3 0 (pushPR (pNode1 17 i1) F) i3 (pushPR (pNode3 1 (pushPR (pNode1 18 i1) F) i2 g) g))
      (matchTag ins 2 (pNode3 1 (valuePR i1 g) (pNode3 3 (pushPR (pNode1 17 i2) (pushPR (pNode1 17 i3) F)) i4 g) .zero)
      (matchTag ins 3 (pNode3 1 (pNode2 2 (pNode3 1 (pushPR (pNode1 18 i2) F) i4 g)
          (pNode3 1 (pushPR (pNode1 18 i3) F) i5 g)) (valuePR i1 g) .zero)
      (matchTag ins 4 (pNode3 1 (pNode6 4 i2 i4 i3 F i5 g) (valuePR i1 g) .zero)
      (matchTag ins 5 (pNode3 0 (pushPR (pNode1 18 i2) F) i3 (pushPR (pNode1 7 (valuePR i1 g)) g))
      (matchTag ins 6 (pNode3 0 (pushPR (pNode1 17 i2) F) i3 (pushPR (pNode1 8 (valuePR i1 g)) g))
      (matchTag ins 7 (pNode3 0 (pushPR (pNode1 17 inst7) F) i5 (pushPR (pNode2 9 i4 (valuePR i1 g)) g))
      (matchTag ins 8 (pNode3 0 (pushPR (pNode1 17 inst7) F) i5 (pushPR (pNode3 14 inst7 z8 (valuePR i1 g)) g))
      (matchTag ins 9 (pNode3 0 (pushPR (pNode1 18 inst7) F) i5 (pushPR (pNode3 15 inst7 z8 (valuePR i1 g)) g))
      (matchTag ins 10 (pNode3 1 (valuePR i1 g) (pNode0 13) .zero)
      (matchTag ins 11 (pNode3 1 (valuePR i1 g) (valuePR i2 g) .zero)
      (matchTag ins 12 (pNode4 2 i2 F g (pNode1 0 (valuePR i1 g)))
      (matchTag ins 13 (pNode4 2 i2 F g (pNode1 1 i1))
      (matchTag ins 14 (pNode3 0 F i1 g) .zero))))))))))))))
  pair C nextCmd

def playChargePR : PR 1 :=
  let cmd := PR.proj 0
  let ph := one Aperture.Code.first (one stripPR (field cmd 1))
  let qh := one Aperture.Code.first (one stripPR (field cmd 2))
  let coreCharge :=
    matchTag qh 0 (constN 3)
      (matchTag qh 7 (constN 2)
        (matchTag ph 4 (constN 3)
          (matchTag ph 11 (inc .zero) (constN 2))))
  matchTag ph 1 (inc .zero)
    (matchTag ph 8 (inc .zero)
      (matchTag ph 9 (inc .zero) coreCharge))

def playNextPR : PR 2 :=
  let C := PR.proj 0
  let cmd := PR.proj 1
  let sp := one stripPR (field cmd 1)
  let sq := one stripPR (field cmd 2)
  let ph := one Aperture.Code.first sp
  let zp := one Aperture.Code.second sp
  let qh := one Aperture.Code.first sq
  let zq := one Aperture.Code.second sq
  let zAll := two appPR (two appPR zp (field cmd 3)) (one revZigPR zq)
  let zRev := one revZigPR zAll
  -- tp = 1 (clos F c g)
  let pF := field ph 1
  let pA1 := field (hd pF) 1
  let stClos := pair C (pNode3 0 pF (field ph 2) (pushPR (pNode3 15 pA1 zRev qh) (field ph 3)))
  -- tp = 8 (posOut r)
  let pR8 := field ph 1
  let pA8 := field (field (two (cellTyPR B) pR8 C) 1) 1
  let stPosOut := pair C (pNode3 1 (pNode1 5 (pNode3 15 pA8 zRev qh)) pR8 .zero)
  -- tp = 9 (specOut t p')
  let pT9 := field ph 1
  let pP9 := field ph 2
  let pB9 := field (two (cellTyPR B) pP9 C) 1
  let pS9 := field pB9 1
  let pA9 := field pB9 2
  let pInst9 := two plugPR (pair pA9 .zero) pT9
  let stSpecOut := pair C (pNode3 1 pP9 (pNode4 10 pS9 pA9 pT9 (pNode3 15 pInst9 zRev qh)) .zero)
  -- tq = 0 (neutral m) with tp = 2 (pair u v)
  let qM := field qh 1
  let qA1 := field (field qM 1) 1
  let qA2 := field (field qM 1) 2
  let stAmbient :=
    chooseZero (one rawBadPR qA2)
      (pair (pushPR (pNode1 18 qA1) C) (pNode3 1 (field ph 1) (pNode1 0 (pNode1 18 qA1)) .zero))
      (pair (pushPR (pNode1 18 qA2) C) (pNode3 1 (field ph 2) (pNode1 0 (pNode1 18 qA2)) .zero))
  -- tq = 7 (negOut r)
  let qR7 := field qh 1
  let qB7 := field (field (two (cellTyPR B) qR7 C) 1) 1
  let stNegOut := pair C (pNode3 1 qR7 (pNode1 6 (pNode3 14 qB7 zAll ph)) .zero)
  -- principal core-core cases
  let stPairSplit :=
    pair C (pNode3 0 (field qh 1) (field qh 2) (pushPR (field ph 1) (pushPR (field ph 2) (field qh 3))))
  let famInst := two plugPR (pair (field ph 3) .zero) (field qh 3)
  let famSpec := two B.codeSpec (field ph 5) (pair (pair (field ph 1) (field ph 2)) (field qh 3))
  let stFamReq :=
    pair C (pNode3 0 (pushPR (pNode1 18 famInst) (field ph 4)) famSpec (pushPR (field qh 4) (field ph 6)))
  let stDenyAffirm := pair C (pNode3 1 (field qh 1) (field ph 1) .zero)
  let stLineTake := pair C (pNode2 3 (field ph 1) (field qh 1))
  let stCoreCore :=
    matchTag ph 2 stPairSplit
      (matchTag ph 4 stFamReq
        (matchTag ph 5 stDenyAffirm stLineTake))
  let stCore :=
    matchTag qh 0 stAmbient (matchTag qh 7 stNegOut stCoreCore)
  matchTag ph 1 stClos (matchTag ph 8 stPosOut (matchTag ph 9 stSpecOut stCore))

def arithNextPR : PR 2 :=
  let C := PR.proj 0
  let cmd := PR.proj 1
  let d := field cmd 1
  let F := field cmd 2
  let g := field cmd 3
  let j := field cmd 4
  let d1 := field d 1
  let d2 := field d 2
  let d3 := field d 3
  let slot0 := two firstSlotPR (pNode1 17 (pNode2 8 d1 d2)) F
  let nextCmd :=
    matchTag d 0 (pNode3 1 (valuePR slot0 g) (pNode1 12 j) .zero)
      (matchTag d 2 (pNode4 2 d1 F g (pNode1 2 j))
      (matchTag d 3 (pNode4 2 d1 F g (pNode4 5 d2 F g j))
      (matchTag d 4 (pNode4 2 d1 F g (pNode1 3 j))
      (matchTag d 5 (pNode4 2 d1 F g (pNode4 7 d2 F g j))
      (matchTag d 6 (pNode4 2 d1 F g (pNode4 9 d2 F g j))
      (matchTag d 7 (pNode4 2 d3 F g (pNode1 4 j))
      (pNode2 3 d j)))))))
  pair C nextCmd

def retLineNextPR : PR 2 :=
  let C := PR.proj 0
  let cmd := PR.proj 1
  let d := field cmd 1
  let j := field cmd 2
  let j1 := field j 1
  let j2 := field j 2
  let j3 := field j 3
  let j4 := field j 4
  let ty4 := two (kontTyPR B) j1 C
  let nextCmd :=
    matchTag j 0 (pNode3 1 (pNode1 11 d) j1 .zero)
      (matchTag j 2 (pNode2 3 (pNode1 2 d) j1)
      (matchTag j 3 (pNode2 3 (pNode1 4 d) j1)
      (matchTag j 4 (pNode2 3 (pNode3 7 (one Aperture.Code.first ty4) (one Aperture.Code.second ty4) d) j1)
      (matchTag j 5 (pNode4 2 j1 j2 j3 (pNode2 6 d j4))
      (matchTag j 6 (pNode2 3 (pNode2 3 j1 d) j2)
      (matchTag j 7 (pNode4 2 j1 j2 j3 (pNode2 8 d j4))
      (matchTag j 8 (pNode2 3 (pNode2 5 j1 d) j2)
      (matchTag j 9 (pNode4 2 j1 j2 j3 (pNode2 10 d j4))
      (pNode2 3 (pNode2 6 j1 d) j2)))))))))
  pair C nextCmd

def walletInitPR : PR 1 :=
  let r := one B.initRoot (.proj 0)
  let C0 := one Aperture.Code.first r
  let c0 := one Aperture.Code.second r
  pair C0 (pNode3 0 C0 c0 (one seatsCellsPR C0))

def walletOkPR : PR 1 :=
  let C := one Aperture.Code.first (.proj 0)
  let cmd := one Aperture.Code.second (.proj 0)
  let f1 := field cmd 1
  let f2 := field cmd 2
  let f3 := field cmd 3
  let f4 := field cmd 4
  let tp := two (cellTyPR B) f1 C
  let tq := two (cellTyPR B) f2 C
  let body :=
    matchTag cmd 0
      (pAnd (two B.codeOk f2 f1) (pAnd (two (envOkPR B) f3 C) (pEq (two (envTyPR B) f3 C) f1)))
      (matchTag cmd 1
        (pAnd (two (cellOkPR B) f1 C) (pAnd (two (cellOkPR B) f2 C)
          (pAnd (pEq tp (pNode1 17 (field tp 1))) (pAnd (pEq tq (pNode1 18 (field tq 1)))
            (pEq (two (zigEndPR rootBetaPR) f3 (field tp 1)) (pair (inc .zero) (field tq 1)))))))
      (matchTag cmd 2
        (pAnd (two lineCheckPR f1 f2) (pAnd (two (envOkPR B) f3 C)
          (pAnd (pEq (two (envTyPR B) f3 C) f2)
            (pAnd (two (kontOkPR B) f4 C) (pEq (two (kontTyPR B) f4 C) (one lineEndsPR f1))))))
      (matchTag cmd 3
        (pAnd (two lineCheckPR f1 C)
          (pAnd (two (kontOkPR B) f2 C) (pEq (two (kontTyPR B) f2 C) (one lineEndsPR f1))))
        .zero)))
  pAnd (one badRoofPR C) body

def walletPricePR : PR 1 :=
  let cmd := one Aperture.Code.second (.proj 0)
  let f1 := field cmd 1
  let f2 := field cmd 2
  let f3 := field cmd 3
  let f4 := field cmd 4
  matchTag cmd 0 (two fillPR (one B.codePlan f2) (one (envPricePR B) f3))
    (matchTag cmd 1 (pNode2 3 (one (cellPricePR B) f1) (one (cellPricePR B) f2))
    (matchTag cmd 2 (pNode2 3
      (StockIndexedUnifiedPRTableAt.three pendingLinesPR (one (envPricePR B) f3)
        (one (kontPricePR B) f4) (two lineSlotsPR f1 f2)) .zero)
    (matchTag cmd 3 (pNode2 3 (one (kontPricePR B) f2) .zero) .zero)))

def walletDebtPR : PR 1 :=
  let cmd := one Aperture.Code.second (.proj 0)
  matchTag cmd 2 (add (one lineDebtPR (field cmd 1)) (one kontDebtPR (field cmd 4)))
    (matchTag cmd 3 (one kontDebtPR (field cmd 2)) .zero)

def walletChargePR : PR 1 :=
  let cmd := one Aperture.Code.second (.proj 0)
  matchTag cmd 0 (inc .zero)
    (matchTag cmd 1 (one playChargePR cmd)
    (matchTag cmd 2 (matchTag (field cmd 1) 0 (inc .zero) .zero)
    (matchTag cmd 3 (matchTag (field cmd 2) 0 (inc .zero) .zero) .zero)))

def walletNextPR : PR 1 :=
  let C := one Aperture.Code.first (.proj 0)
  let cmd := one Aperture.Code.second (.proj 0)
  matchTag cmd 0 (two (execNextPR B) C cmd)
    (matchTag cmd 1 (two (playNextPR B) C cmd)
    (matchTag cmd 2 (two arithNextPR C cmd)
    (matchTag cmd 3 (two (retLineNextPR B) C cmd) .zero)))

def runtimeWallet : WalletSpec where
  init := walletInitPR B
  ok := walletOkPR B
  charge := walletChargePR
  next := walletNextPR B
  debt := walletDebtPR
  price := walletPricePR B

end RuntimeDef

/-! ### Exact evaluation lemmas for `walletOkPR`, `walletPricePR`, `walletDebtPR`, `walletChargePR` -/

section RuntimeProof
variable (B : CodeBackend)

private theorem walletOk_exec (C F c g : M) :
    at1 (walletOkPR B) (pairN C (cmdExecM F c g)) = O ↔
      badRoofM C = O ∧ at2 B.codeOk c F = O ∧ envOkM B g C = O ∧ envTyM B g C = F := by
  unfold at1 walletOkPR
  have hp0 : push (pairN C (cmdExecM F c g)) Fin.elim0 0 = pairN C (cmdExecM F c g) := rfl
  simp only [pAndE, pMatchIte, pEqE, twoE, oneE, fieldE, Equations.proj, hp0, fE, gE, fstPair, sndPair]
  rw [cmdExecM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; simp only [ite_one_iff]; rfl

private theorem walletOk_play (C p q z : M) :
    at1 (walletOkPR B) (pairN C (cmdPlayM p q z)) = O ↔
      badRoofM C = O ∧ cellOkM B p C = O ∧ cellOkM B q C = O ∧
      cellTyM B p C = sPosM (fieldM (cellTyM B p C) 1) ∧
      cellTyM B q C = sNegM (fieldM (cellTyM B q C) 1) ∧
      zigOk rootBetaPR z (fieldM (cellTyM B p C) 1) (fieldM (cellTyM B q C) 1) := by
  unfold at1 walletOkPR
  have hp0 : push (pairN C (cmdPlayM p q z)) Fin.elim0 0 = pairN C (cmdPlayM p q z) := rfl
  simp only [pAndE, pMatchIte, pEqE, pNode1E, pairE, twoE, oneE, fieldE, incE, Equations.proj,
    Equations.zero, hp0, fE, gE, fstPair, sndPair, zigEndM_exact]
  rw [cmdPlayM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]
  peel_tag; simp only [ite_one_iff]; rfl

private theorem walletOk_arith (C d F g j : M) :
    at1 (walletOkPR B) (pairN C (cmdArithM d F g j)) = O ↔
      badRoofM C = O ∧ lineCheckM d F = O ∧ envOkM B g C = O ∧ envTyM B g C = F ∧
      kontOkM B j C = O ∧ kontTyM B j C = lineEndsM d := by
  unfold at1 walletOkPR
  have hp0 : push (pairN C (cmdArithM d F g j)) Fin.elim0 0 = pairN C (cmdArithM d F g j) := rfl
  simp only [pAndE, pMatchIte, pEqE, twoE, oneE, fieldE, Equations.proj, hp0, fE, gE, fstPair, sndPair]
  rw [cmdArithM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag; simp only [ite_one_iff]; rfl

private theorem walletOk_retLine (C d j : M) :
    at1 (walletOkPR B) (pairN C (cmdRetLineM d j)) = O ↔
      badRoofM C = O ∧ lineCheckM d C = O ∧ kontOkM B j C = O ∧ kontTyM B j C = lineEndsM d := by
  unfold at1 walletOkPR
  have hp0 : push (pairN C (cmdRetLineM d j)) Fin.elim0 0 = pairN C (cmdRetLineM d j) := rfl
  simp only [pAndE, pMatchIte, pEqE, twoE, oneE, fieldE, Equations.proj, hp0, fE, gE, fstPair, sndPair]
  rw [cmdRetLineM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
  peel_tag; simp only [ite_one_iff]; rfl

private theorem walletPrice_exec (C F c g : M) :
    at1 (walletPricePR B) (pairN C (cmdExecM F c g)) = at2 fillPR (at1 B.codePlan c) (envPriceM B g) := by
  unfold at1 walletPricePR
  have hp0 : push (pairN C (cmdExecM F c g)) Fin.elim0 0 = pairN C (cmdExecM F c g) := rfl
  simp only [pMatchIte, twoE, oneE, fieldE, Equations.proj, hp0, gE, sndPair]
  rw [cmdExecM, fieldM_node3_0, fieldM_node3_2, fieldM_node3_3]
  peel_tag; rfl

private theorem walletPrice_play (C p q z : M) :
    at1 (walletPricePR B) (pairN C (cmdPlayM p q z)) = billApplyM (cellPriceM B p) (cellPriceM B q) := by
  unfold at1 walletPricePR
  have hp0 : push (pairN C (cmdPlayM p q z)) Fin.elim0 0 = pairN C (cmdPlayM p q z) := rfl
  simp only [pMatchIte, pNode2E, oneE, fieldE, Equations.proj, hp0, gE, sndPair]
  rw [cmdPlayM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]
  peel_tag; rfl

private theorem walletPrice_arith (C d F g j : M) :
    at1 (walletPricePR B) (pairN C (cmdArithM d F g j)) =
      billApplyM (pendingLinesM (envPriceM B g) (kontPriceM B j) (lineSlotsM d F)) valUnitM := by
  unfold at1 walletPricePR
  have hp0 : push (pairN C (cmdArithM d F g j)) Fin.elim0 0 = pairN C (cmdArithM d F g j) := rfl
  simp only [pMatchIte, pNode2E, threeE, twoE, oneE, fieldE, Equations.proj, Equations.zero,
    hp0, gE, sndPair, pendingLinesPR_eval]
  rw [cmdArithM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_2, fieldM_node4_3, fieldM_node4_4]
  peel_tag; rfl

private theorem walletPrice_retLine (C d j : M) :
    at1 (walletPricePR B) (pairN C (cmdRetLineM d j)) = billApplyM (kontPriceM B j) valUnitM := by
  unfold at1 walletPricePR
  have hp0 : push (pairN C (cmdRetLineM d j)) Fin.elim0 0 = pairN C (cmdRetLineM d j) := rfl
  simp only [pMatchIte, pNode2E, oneE, fieldE, Equations.proj, Equations.zero, hp0, gE, sndPair]
  rw [cmdRetLineM, fieldM_node2_0, fieldM_node2_2]
  peel_tag; rfl

private theorem walletDebt_arith (C d F g j : M) :
    at1 walletDebtPR (pairN C (cmdArithM d F g j)) = lineDebtM d ⊕ₚ kontDebtM j := by
  unfold at1 walletDebtPR
  have hp0 : push (pairN C (cmdArithM d F g j)) Fin.elim0 0 = pairN C (cmdArithM d F g j) := rfl
  simp only [pMatchIte, addE, oneE, fieldE, Equations.proj, hp0, gE, sndPair]
  rw [cmdArithM, fieldM_node4_0, fieldM_node4_1, fieldM_node4_4]
  peel_tag; rfl

private theorem walletDebt_retLine (C d j : M) :
    at1 walletDebtPR (pairN C (cmdRetLineM d j)) = kontDebtM j := by
  unfold at1 walletDebtPR
  have hp0 : push (pairN C (cmdRetLineM d j)) Fin.elim0 0 = pairN C (cmdRetLineM d j) := rfl
  simp only [pMatchIte, oneE, fieldE, Equations.proj, hp0, gE, sndPair]
  rw [cmdRetLineM, fieldM_node2_0, fieldM_node2_2]
  peel_tag; rfl

/-! ### Initialization laws -/

theorem runtime_initOk (hB : B.Laws M) (p : M) (hp : at1 provesPR p = O) :
    at1 (walletOkPR B) (at1 (walletInitPR B) p) = O := by
  let C0 := Aperture.PRA.F (at1 B.initRoot p)
  let c0 := G (at1 B.initRoot p)
  have hinit : at1 (walletInitPR B) p = pairN C0 (cmdExecM C0 c0 (seatsCellsM C0)) := by
    unfold at1 walletInitPR
    simp only [pairE, pNode3E, oneE, Equations.proj, fE, gE]; rfl
  rw [hinit, walletOk_exec]
  have hsc := envOkM_seatsCells B (C0 := C0) (C := C0) (fun m hm => ⟨hm, .inr (hB.init_canon p m hp hm)⟩)
  exact ⟨hB.init_bad p hp, hB.init_ok p hp, hsc.1, hsc.2⟩

theorem runtime_initPrice (hB : B.Laws M) (p : M) (hp : at1 provesPR p = O) :
    at1 (walletPricePR B) (at1 (walletInitPR B) p) = at1 closedPR p := by
  let C0 := Aperture.PRA.F (at1 B.initRoot p)
  let c0 := G (at1 B.initRoot p)
  have hinit : at1 (walletInitPR B) p = pairN C0 (cmdExecM C0 c0 (seatsCellsM C0)) := by
    unfold at1 walletInitPR
    simp only [pairE, pNode3E, oneE, Equations.proj, fE, gE]; rfl
  rw [hinit, walletPrice_exec, envPriceM_seatsCells]
  exact hB.init_price p hp

/-! ### `exec` transition (all 15 `Instr` cases) -/

private theorem exec_step (hB : B.Laws M) {C cmd : M}
    (htag : fieldM cmd 0 = lit 0)
    (hC : badRoofM C = O)
    (hc : at2 B.codeOk (fieldM cmd 2) (fieldM cmd 1) = O)
    (hg : envOkM B (fieldM cmd 3) C = O)
    (hgt : envTyM B (fieldM cmd 3) C = fieldM cmd 1) :
    let c := fieldM cmd 2; let g := fieldM cmd 3
    let st' := at2 (execNextPR B) C cmd
    at1 (walletOkPR B) st' = O ∧
    withdrawM O (at2 fillPR (at1 B.codePlan c) (envPriceM B g)) = S (at1 (walletPricePR B) st') := by
  intro c g st'
  let F := fieldM cmd 1
  have hlen : at1 lenPR F = at1 lenPR g := by
    change at1 lenPR (fieldM cmd 1) = at1 lenPR (fieldM cmd 3)
    rw [← hgt, envOkM_len]
  have hnext : st' =
      let ins := at2 B.codeExpand c F
      let i1 := fieldM ins 1; let i2 := fieldM ins 2; let i3 := fieldM ins 3
      let i4 := fieldM ins 4; let i5 := fieldM ins 5
      let inst7 := at2 plugPR (pairN i3 Z) i4
      let orig8 := eApM (eAbsM i2 i3) i4
      let z8 := consN (zigForthM orig8 inst7) Z
      pairN C
        (if fieldM ins 0 = lit 0 then cmdExecM i2 i3 (selectRowsM i1 g)
        else if fieldM ins 0 = lit 1 then cmdExecM (consN (sPosM i1) F) i3 (consN (cClosM (consN (sNegM i1) F) i2 g) g)
        else if fieldM ins 0 = lit 2 then cmdPlayM (valAtM i1 g) (cSplitM (consN (sPosM i2) (consN (sPosM i3) F)) i4 g) Z
        else if fieldM ins 0 = lit 3 then cmdPlayM (cPairM (cClosM (consN (sNegM i2) F) i4 g) (cClosM (consN (sNegM i3) F) i5 g)) (valAtM i1 g) Z
        else if fieldM ins 0 = lit 4 then cmdPlayM (cFamilyM i2 i4 i3 F i5 g) (valAtM i1 g) Z
        else if fieldM ins 0 = lit 5 then cmdExecM (consN (sNegM i2) F) i3 (consN (cNegOutM (valAtM i1 g)) g)
        else if fieldM ins 0 = lit 6 then cmdExecM (consN (sPosM i2) F) i3 (consN (cPosOutM (valAtM i1 g)) g)
        else if fieldM ins 0 = lit 7 then cmdExecM (consN (sPosM inst7) F) i5 (consN (cSpecOutM i4 (valAtM i1 g)) g)
        else if fieldM ins 0 = lit 8 then cmdExecM (consN (sPosM inst7) F) i5 (consN (cCastPM inst7 z8 (valAtM i1 g)) g)
        else if fieldM ins 0 = lit 9 then cmdExecM (consN (sNegM inst7) F) i5 (consN (cCastNM inst7 z8 (valAtM i1 g)) g)
        else if fieldM ins 0 = lit 10 then cmdPlayM (valAtM i1 g) cStopM Z
        else if fieldM ins 0 = lit 11 then cmdPlayM (valAtM i1 g) (valAtM i2 g) Z
        else if fieldM ins 0 = lit 12 then cmdArithM i2 F g (kUseM (valAtM i1 g))
        else if fieldM ins 0 = lit 13 then cmdArithM i2 F g (kRefuteM i1)
        else if fieldM ins 0 = lit 14 then cmdExecM F i1 g
        else Z) := by
    show at2 (execNextPR B) C cmd = _
    unfold at2 execNextPR
    have hp0 : push C (push cmd Fin.elim0) 0 = C := rfl
    have hp1 : push C (push cmd Fin.elim0) 1 = cmd := rfl
    simp only [pairE, pMatchIte, pNode6E, pNode4E, pNode3E, pNode2E, pNode1E, pNode0E,
      push_model, selectRowsE, value_model, twoE, fieldE, Equations.proj, Equations.zero, hp0, hp1]
    rfl
  have _ := htag
  dsimp only at hnext
  have hexp := hB.expand_sound c F hc
  dsimp only at hexp
  rcases hexp with ⟨t0, hb, hsel, hc', hp⟩ | ⟨t1, hcL, hcR, hp⟩ |
    ⟨t2, hi, hvi, hc', hp⟩ | ⟨t3, hi, hvi, hcL, hcR, hp⟩ |
    ⟨t4, hi, hvi, hfr, hc', hp⟩ | ⟨t5, hi, hvi, hc', hp⟩ |
    ⟨t6, hi, hvi, hc', hp⟩ | ⟨t7, hi, hvi, htm, hc', hp⟩ |
    ⟨t8, hi, hvi, hc', hp⟩ | ⟨t9, hi, hvi, hc', hp⟩ |
    ⟨t10, hi, hvi, hp⟩ | ⟨t11, hi, hj, hvi, hvj, hp⟩ |
    ⟨t12, hi, hlc, hvi, hp⟩ | ⟨t13, hlc, hle, hp⟩ | ⟨t14, hc', hp⟩
  · -- 0: thin
    rw [t0] at hnext; peel_tag at hnext; rw [hnext]
    have hb' : ∀ k : M, k <ₚ at1 lenPR (fieldM (at2 B.codeExpand c F) 1) →
        valAtM k (fieldM (at2 B.codeExpand c F) 1) <ₚ at1 lenPR g := fun k hk => by
      rw [← hlen]; exact hb k hk
    have hsr := envOkM_selectRowsM B hg hb'
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_thin _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_selectRowsM B _ g hb']
    exact ⟨⟨hC, hc', hsr.1, by rw [hsr.2, hgt, hsel]⟩, rfl⟩
  · -- 1: cut
    rw [t1] at hnext; peel_tag at hnext; rw [hnext]
    have hcl := cellCheck_clos B _ F _ g C hcL hg hgt
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_cut _ (hB.plan_nz _ _ hcR), debit_cap,
      envPriceM_cons, cellPriceM_clos]
    exact ⟨⟨hC, hcR, (envOkM_cons B _ g C).mpr ⟨hcl.1, hg⟩, by rw [envTyM_cons, hcl.2, hgt]⟩, rfl⟩
  · -- 2: splitAt
    rw [t2] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hsp := cellCheck_split B _ _ F _ g C hc' hg hgt
    rw [walletOk_play, walletPrice_play, hp, fillPR_splitAt, debit_cap,
      valAtM_envPriceM B hi', cellPriceM_split]
    refine ⟨⟨hC, hv.1, hsp.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hv.2, fieldM_sPos]
    · rw [hsp.2, fieldM_sNeg]
    · rw [hv.2, hsp.2, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- 3: offer
    rw [t3] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hc1 := cellCheck_clos B _ F _ g C hcL hg hgt
    have hc2 := cellCheck_clos B _ F _ g C hcR hg hgt
    have hpr := cellCheck_pair B _ _ _ _ C hc1.1 hc2.1 hc1.2 hc2.2
    rw [walletOk_play, walletPrice_play, hp, fillPR_offer, debit_cap,
      valAtM_envPriceM B hi', cellPriceM_pair, cellPriceM_clos, cellPriceM_clos]
    refine ⟨⟨hC, hpr.1, hv.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hpr.2, fieldM_sPos]
    · rw [hv.2, fieldM_sNeg]
    · rw [hpr.2, hv.2, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- 4: family
    rw [t4] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hfm := cellCheck_family B _ _ _ F _ g C hfr hc' hg hgt
    rw [walletOk_play, walletPrice_play, hp, fillPR_family, debit_cap,
      valAtM_envPriceM B hi', cellPriceM_family]
    refine ⟨⟨hC, hfm.1, hv.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hfm.2, fieldM_sPos]
    · rw [hv.2, fieldM_sNeg]
    · rw [hfm.2, hv.2, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- 5: extend denyOut
    rw [t5] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hno := cellCheck_negOut B _ _ C hv.1 hv.2
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_extend _ _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_cons, cellPriceM_negOut, valAtM_envPriceM B hi']
    exact ⟨⟨hC, hc', (envOkM_cons B _ g C).mpr ⟨hno.1, hg⟩, by rw [envTyM_cons, hno.2, hgt]⟩, rfl⟩
  · -- 6: extend affirmOut
    rw [t6] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hpo := cellCheck_posOut B _ _ C hv.1 hv.2
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_extend _ _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_cons, cellPriceM_posOut, valAtM_envPriceM B hi']
    exact ⟨⟨hC, hc', (envOkM_cons B _ g C).mpr ⟨hpo.1, hg⟩, by rw [envTyM_cons, hpo.2, hgt]⟩, rfl⟩
  · -- 7: extend selectBody
    rw [t7] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hso := cellCheck_specOut B _ _ _ _ C hv.1 hv.2 htm
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_extend _ _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_cons, cellPriceM_specOut, valAtM_envPriceM B hi']
    exact ⟨⟨hC, hc', (envOkM_cons B _ g C).mpr ⟨hso.1, hg⟩, by rw [envTyM_cons, hso.2, hgt]⟩, rfl⟩
  · -- 8: aliasAt pos
    rw [t8] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hz1 : zigOk rootBetaPR
        (consN (zigForthM (eApM (eAbsM (fieldM (at2 B.codeExpand c F) 2) (fieldM (at2 B.codeExpand c F) 3))
          (fieldM (at2 B.codeExpand c F) 4))
          (at2 plugPR (pairN (fieldM (at2 B.codeExpand c F) 3) Z) (fieldM (at2 B.codeExpand c F) 4))) Z)
        (eApM (eAbsM (fieldM (at2 B.codeExpand c F) 2) (fieldM (at2 B.codeExpand c F) 3))
          (fieldM (at2 B.codeExpand c F) 4))
        (at2 plugPR (pairN (fieldM (at2 B.codeExpand c F) 3) Z) (fieldM (at2 B.codeExpand c F) 4)) :=
      zigOk_forth (rootBetaM_beta _ _ _) (zigOk_nil rootBetaPR _)
    have hcp := cellCheck_castP B _ _ _ _ C hv.1 hv.2 hz1
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_aliasAt _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_cons, cellPriceM_castP, valAtM_envPriceM B hi']
    exact ⟨⟨hC, hc', (envOkM_cons B _ g C).mpr ⟨hcp.1, hg⟩, by rw [envTyM_cons, hcp.2, hgt]⟩, rfl⟩
  · -- 9: aliasAt neg
    rw [t9] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hz1 : zigOk rootBetaPR
        (consN (zigForthM (eApM (eAbsM (fieldM (at2 B.codeExpand c F) 2) (fieldM (at2 B.codeExpand c F) 3))
          (fieldM (at2 B.codeExpand c F) 4))
          (at2 plugPR (pairN (fieldM (at2 B.codeExpand c F) 3) Z) (fieldM (at2 B.codeExpand c F) 4))) Z)
        (eApM (eAbsM (fieldM (at2 B.codeExpand c F) 2) (fieldM (at2 B.codeExpand c F) 3))
          (fieldM (at2 B.codeExpand c F) 4))
        (at2 plugPR (pairN (fieldM (at2 B.codeExpand c F) 3) Z) (fieldM (at2 B.codeExpand c F) 4)) :=
      zigOk_forth (rootBetaM_beta _ _ _) (zigOk_nil rootBetaPR _)
    have hcn := cellCheck_castN B _ _ _ _ C hv.1 hv.2 hz1
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_aliasAt _ (hB.plan_nz _ _ hc'), debit_cap,
      envPriceM_cons, cellPriceM_castN, valAtM_envPriceM B hi']
    exact ⟨⟨hC, hc', (envOkM_cons B _ g C).mpr ⟨hcn.1, hg⟩, by rw [envTyM_cons, hcn.2, hgt]⟩, rfl⟩
  · -- 10: haltAt
    rw [t10] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'
    rw [hgt, hvi] at hv
    have hst := cellCheck_stop B C
    rw [walletOk_play, walletPrice_play, hp, fillPR_haltAt, debit_cap,
      valAtM_envPriceM B hi', cellPriceM_stop]
    refine ⟨⟨hC, hv.1, hst.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hv.2, fieldM_sPos]
    · rw [hst.2, fieldM_sNeg]
    · rw [hv.2, hst.2, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- 11: link
    rw [t11] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hj' : fieldM (at2 B.codeExpand c F) 2 <ₚ at1 lenPR g := by rwa [← hlen]
    have hvi' := envOkM_valAtM B hg hi'; rw [hgt, hvi] at hvi'
    have hvj' := envOkM_valAtM B hg hj'; rw [hgt, hvj] at hvj'
    rw [walletOk_play, walletPrice_play, hp, fillPR_link, debit_cap,
      valAtM_envPriceM B hi', valAtM_envPriceM B hj']
    refine ⟨⟨hC, hvi'.1, hvj'.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hvi'.2, fieldM_sPos]
    · rw [hvj'.2, fieldM_sNeg]
    · rw [hvi'.2, hvj'.2, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- 12: clashE
    rw [t12] at hnext; peel_tag at hnext; rw [hnext]
    have hi' : fieldM (at2 B.codeExpand c F) 1 <ₚ at1 lenPR g := by rwa [← hlen]
    have hv := envOkM_valAtM B hg hi'; rw [hgt, hvi] at hv
    have hku := kontCheck_use B _ _ _ C hv.1 hv.2
    have hqnz : argOneM useLineM (argSlotM (fieldM (at2 B.codeExpand c F) 1)) ≠ Z :=
      argOneM_nz _ _
    rw [walletOk_arith, walletPrice_arith, hp, fillPR_chargeLine _ hqnz, debit_cap,
      fillPR_argOne useLineM (argSlotM_nz (fieldM (at2 B.codeExpand c F) 1)), fillPR_argSlot, valAtM_envPriceM B hi', kontPriceM_use]
    exact ⟨⟨hC, hlc, hg, hgt, hku.1, by rw [hku.2, StockPairRaw.pair_eta]⟩, rfl⟩
  · -- 13: impossible
    rw [t13] at hnext; peel_tag at hnext; rw [hnext]
    have hkr := kontCheck_refute B (fieldM (at2 B.codeExpand c F) 1) C
    have hqnz : argOneM planStopM argUnitM ≠ (Z : M) := argOneM_nz _ _
    rw [walletOk_arith, walletPrice_arith, hp, fillPR_chargeLine _ hqnz, debit_cap,
      fillPR_argOne planStopM (argUnitM_nz (M := M)), fillPR_argUnit, kontPriceM_refute]
    exact ⟨⟨hC, hlc, hg, hgt, hkr.1, by rw [hkr.2, hle]⟩, rfl⟩
  · -- 14: reserve
    rw [t14] at hnext; peel_tag at hnext; rw [hnext]
    rw [walletOk_exec, walletPrice_exec, hp, fillPR_planReserve (hB.plan_nz _ _ hc'), debit_cap]
    exact ⟨⟨hC, hc', hg, hgt⟩, rfl⟩

/-! ### Head-classification helpers for `play_step` -/

private theorem sPos_ne_sNeg (a b : M) : sPosM a ≠ sNegM b := fun h => by
  have := congrArg (fun u => fieldM u 0) h
  rw [sPosM, sNegM, fieldM_node1_0, fieldM_node1_0] at this
  exact lit_ne (by decide) this

private theorem posHead_cases {ph C : M}
    (hC : badRoofM C = O) (hok : cellOkM B ph C = O)
    (hpos : cellTyM B ph C = sPosM (fieldM (cellTyM B ph C) 1))
    (h14 : fieldM ph 0 ≠ lit 14) (h15 : fieldM ph 0 ≠ lit 15) :
    let t := fieldM ph 0
    let a := fieldM (cellTyM B ph C) 1
    let f1 := fieldM ph 1; let f2 := fieldM ph 2; let f3 := fieldM ph 3
    let f4 := fieldM ph 4; let f5 := fieldM ph 5; let f6 := fieldM ph 6
    (t = lit 1 ∧ f1 ≠ Z ∧ Aperture.PRA.head f1 = sNegM a ∧ at2 B.codeOk f2 f1 = O ∧
      envOkM B f3 C = O ∧ envTyM B f3 C = tail f1 ∧
      cellPriceM B ph = valFnM (at1 B.codePlan f2) (envPriceM B f3)) ∨
    (t = lit 2 ∧ cellOkM B f1 C = O ∧ cellOkM B f2 C = O ∧
      cellTyM B f1 C = sPosM (fieldM (cellTyM B f1 C) 1) ∧
      cellTyM B f2 C = sPosM (fieldM (cellTyM B f2 C) 1) ∧
      a = eConjM (fieldM (cellTyM B f1 C) 1) (fieldM (cellTyM B f2 C) 1) ∧
      cellPriceM B ph = outVM (valPairM (cellPriceM B f1) (cellPriceM B f2))) ∨
    (t = lit 4 ∧ at2 B.freshOk (pairN f1 f2) (pairN f3 f4) = O ∧
      at2 B.codeOk f5 (consN (sNegM (at2 plugPR (pairN f3 Z) (ePM f1 f2))) f4) = O ∧
      envOkM B f6 C = O ∧ envTyM B f6 C = f4 ∧ a = eAllM f1 f3 ∧
      cellPriceM B ph = outVM (valFnM (at1 B.codePlan f5) (envPriceM B f6))) ∨
    (t = lit 5 ∧ cellOkM B f1 C = O ∧ cellTyM B f1 C = sNegM (fieldM (cellTyM B f1 C) 1) ∧
      a = eNegM (fieldM (cellTyM B f1 C) 1) ∧ cellPriceM B ph = outVM (cellPriceM B f1)) ∨
    (t = lit 8 ∧ cellOkM B f1 C = O ∧ cellTyM B f1 C = sNegM (eNegM a) ∧
      a = fieldM (fieldM (cellTyM B f1 C) 1) 1 ∧ cellPriceM B ph = posOutVM (cellPriceM B f1)) ∨
    (t = lit 9 ∧ cellOkM B f2 C = O ∧
      let b2 := fieldM (cellTyM B f2 C) 1
      let s := fieldM b2 1; let body := fieldM b2 2
      cellTyM B f2 C = sPosM (eAllM s body) ∧ at2 B.termOk s f1 = O ∧
      a = at2 plugPR (pairN body Z) f1 ∧ cellPriceM B ph = selectVM (cellPriceM B f2)) ∨
    (t = lit 11 ∧ lineCheckM f1 C = O ∧
      a = eEqM (Aperture.PRA.F (lineEndsM f1)) (G (lineEndsM f1)) ∧
      cellPriceM B ph = outVM valUnitM) := by
  have hu := cellCheck_unfold B ph C
  dsimp only at hu
  have hok_eq : cellOkM B ph C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) ph C)) := by
    unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
  have hty_eq : cellTyM B ph C = G (Aperture.PRA.F (at2 (checkInfoPR B) ph C)) := by
    unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]
  have hpr := cellPriceM_unfold B ph
  dsimp only at hpr
  by_cases t0 : fieldM ph 0 = lit 0
  · rw [ite_eq_left t0] at hu
    rw [hok_eq, hu, fstPair] at hok; rw [hty_eq, hu, sndPair] at hpos
    have hm : memM (fieldM ph 1) C = O := (ite_one_iff.mp hok).1
    rw [hpos] at hm; exact False.elim (oneNeZero (hm.symm.trans (badPositiveM hC _)))
  rw [ite_eq_right t0] at hu hpr
  by_cases t1 : fieldM ph 0 = lit 1
  · rw [ite_eq_left t1] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; rw [hty_eq, hu, sndPair] at hpos ⊢
    simp only [ite_one_iff] at hok
    obtain ⟨hnz', hisN, hc, he, het⟩ := hok
    have hnz : fieldM ph 1 ≠ Z := fun ez => by rw [ite_eq_left ez] at hnz'; exact zeroNeOne hnz'
    exact .inl ⟨t1, hnz, by rw [sPosM, fieldM_node1_1]; exact hisN, hc, he, het, hpr⟩
  rw [ite_eq_right t1] at hu hpr
  by_cases t2 : fieldM ph 0 = lit 2
  · rw [ite_eq_left t2] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨h1, h2, hp1, hp2⟩ := hok
    have ha : fieldM (cellTyM B ph C) 1 =
        eConjM (fieldM (cellTyM B (fieldM ph 1) C) 1) (fieldM (cellTyM B (fieldM ph 2) C) 1) := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inl ⟨t2, h1, h2, hp1, hp2, ha, hpr⟩)
  rw [ite_eq_right t2] at hu hpr
  by_cases t3 : fieldM ph 0 = lit 3
  · rw [ite_eq_left t3] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t3] at hu hpr
  by_cases t4 : fieldM ph 0 = lit 4
  · rw [ite_eq_left t4] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨hfr, hc, he, het⟩ := hok
    have ha : fieldM (cellTyM B ph C) 1 = eAllM (fieldM ph 1) (fieldM ph 3) := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inr (.inl ⟨t4, hfr, hc, he, het, ha, hpr⟩))
  rw [ite_eq_right t4] at hu hpr
  by_cases t5 : fieldM ph 0 = lit 5
  · rw [ite_eq_left t5] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    have ha : fieldM (cellTyM B ph C) 1 = eNegM (fieldM (cellTyM B (fieldM ph 1) C) 1) := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inl ⟨t5, hok.1, hok.2, ha, hpr⟩)))
  rw [ite_eq_right t5] at hu hpr
  by_cases t6 : fieldM ph 0 = lit 6
  · rw [ite_eq_left t6] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t6] at hu hpr
  by_cases t7 : fieldM ph 0 = lit 7
  · rw [ite_eq_left t7] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t7] at hu hpr
  by_cases t8 : fieldM ph 0 = lit 8
  · rw [ite_eq_left t8] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨h1, hisN, hneg⟩ := hok
    have ha : fieldM (cellTyM B ph C) 1 = fieldM (fieldM (cellTyM B (fieldM ph 1) C) 1) 1 := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inl ⟨t8, h1, by rw [ha, ← hneg]; exact hisN, ha, hpr⟩))))
  rw [ite_eq_right t8] at hu hpr
  by_cases t9 : fieldM ph 0 = lit 9
  · rw [ite_eq_left t9] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨h2, hisP, hall, htm⟩ := hok
    have ha : fieldM (cellTyM B ph C) 1 =
        at2 plugPR (pairN (fieldM (fieldM (cellTyM B (fieldM ph 2) C) 1) 2) Z) (fieldM ph 1) := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t9, h2, by rw [← hall]; exact hisP, htm, ha, hpr⟩)))))
  rw [ite_eq_right t9] at hu hpr
  by_cases t10 : fieldM ph 0 = lit 10
  · rw [ite_eq_left t10] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t10] at hu hpr
  by_cases t11 : fieldM ph 0 = lit 11
  · rw [ite_eq_left t11] at hu hpr
    rw [hok_eq, hu, fstPair] at hok
    have ha : fieldM (cellTyM B ph C) 1 =
        eEqM (Aperture.PRA.F (lineEndsM (fieldM ph 1))) (G (lineEndsM (fieldM ph 1))) := by
      rw [hty_eq, hu, sndPair, sPosM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨t11, hok, ha, hpr⟩)))))
  rw [ite_eq_right t11] at hu
  by_cases t12 : fieldM ph 0 = lit 12
  · rw [ite_eq_left t12] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t12] at hu
  by_cases t13 : fieldM ph 0 = lit 13
  · rw [ite_eq_left t13] at hu; rw [hty_eq, hu, sndPair] at hpos
    exact False.elim (sPos_ne_sNeg _ _ hpos.symm)
  rw [ite_eq_right t13, ite_eq_right h14, ite_eq_right h15] at hu
  rw [hok_eq, hu, fstPair] at hok; exact False.elim (zeroNeOne hok)

private theorem negHead_cases {qh C : M}
    (hok : cellOkM B qh C = O)
    (hneg : cellTyM B qh C = sNegM (fieldM (cellTyM B qh C) 1))
    (h14 : fieldM qh 0 ≠ lit 14) (h15 : fieldM qh 0 ≠ lit 15) :
    let t := fieldM qh 0
    let b := fieldM (cellTyM B qh C) 1
    let f1 := fieldM qh 1; let f2 := fieldM qh 2; let f3 := fieldM qh 3; let f4 := fieldM qh 4
    (t = lit 0 ∧ f1 = sNegM b ∧ memM (sNegM b) C = O ∧ cellPriceM B qh = sinkM b) ∨
    (t = lit 3 ∧ f1 ≠ Z ∧ tail f1 ≠ Z ∧
      let h1 := Aperture.PRA.head f1; let h2 := Aperture.PRA.head (tail f1)
      h1 = sPosM (fieldM h1 1) ∧ h2 = sPosM (fieldM h2 1) ∧
      at2 B.codeOk f2 f1 = O ∧ envOkM B f3 C = O ∧ envTyM B f3 C = tail (tail f1) ∧
      b = eConjM (fieldM h1 1) (fieldM h2 1) ∧
      cellPriceM B qh = valFnM (planSplitM (at1 B.codePlan f2)) (envPriceM B f3)) ∨
    (t = lit 6 ∧ cellOkM B f1 C = O ∧ cellTyM B f1 C = sPosM (fieldM (cellTyM B f1 C) 1) ∧
      b = eNegM (fieldM (cellTyM B f1 C) 1) ∧ cellPriceM B qh = firstVM (cellPriceM B f1)) ∨
    (t = lit 7 ∧ cellOkM B f1 C = O ∧ cellTyM B f1 C = sPosM (eNegM b) ∧
      b = fieldM (fieldM (cellTyM B f1 C) 1) 1 ∧ cellPriceM B qh = negOutVM (cellPriceM B f1)) ∨
    (t = lit 10 ∧ at2 B.termOk f1 f3 = O ∧ cellOkM B f4 C = O ∧
      cellTyM B f4 C = sNegM (at2 plugPR (pairN f2 Z) f3) ∧ b = eAllM f1 f2 ∧
      cellPriceM B qh = requestVM (cellPriceM B f4)) ∨
    (t = lit 12 ∧ kontOkM B f1 C = O ∧
      b = eEqM (Aperture.PRA.F (kontTyM B f1 C)) (G (kontTyM B f1 C)) ∧
      cellPriceM B qh = kontPriceM B f1) ∨
    (t = lit 13 ∧ b = eBotM ∧ cellPriceM B qh = stopVM) := by
  have hu := cellCheck_unfold B qh C
  dsimp only at hu
  have hok_eq : cellOkM B qh C = Aperture.PRA.F (Aperture.PRA.F (at2 (checkInfoPR B) qh C)) := by
    unfold cellOkM cellOkPR at2; rw [oneE, oneE, fE, fE]
  have hty_eq : cellTyM B qh C = G (Aperture.PRA.F (at2 (checkInfoPR B) qh C)) := by
    unfold cellTyM cellTyPR at2; rw [oneE, oneE, gE, fE]
  have hpr := cellPriceM_unfold B qh
  dsimp only at hpr
  by_cases t0 : fieldM qh 0 = lit 0
  · rw [ite_eq_left t0] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; rw [hty_eq, hu, sndPair] at hneg
    have hm : memM (fieldM qh 1) C = O := (ite_one_iff.mp hok).1
    have hf1 : fieldM qh 1 = sNegM (fieldM (cellTyM B qh C) 1) := by
      rw [hty_eq, hu, sndPair]; exact hneg
    rw [hf1, deskM_neg] at hpr
    exact .inl ⟨t0, hf1, by rwa [← hf1], hpr⟩
  rw [ite_eq_right t0] at hu hpr
  by_cases t1 : fieldM qh 0 = lit 1
  · rw [ite_eq_left t1] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t1] at hu hpr
  by_cases t2 : fieldM qh 0 = lit 2
  · rw [ite_eq_left t2] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t2] at hu hpr
  by_cases t3 : fieldM qh 0 = lit 3
  · rw [ite_eq_left t3] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨hnz1', hnz2', hp1, hp2, hc, he, het⟩ := hok
    have hnz1 : fieldM qh 1 ≠ Z := fun ez => by rw [ite_eq_left ez] at hnz1'; exact zeroNeOne hnz1'
    have hnz2 : tail (fieldM qh 1) ≠ Z := fun ez => by rw [ite_eq_left ez] at hnz2'; exact zeroNeOne hnz2'
    have hb : fieldM (cellTyM B qh C) 1 =
        eConjM (fieldM (Aperture.PRA.head (fieldM qh 1)) 1)
          (fieldM (Aperture.PRA.head (tail (fieldM qh 1))) 1) := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inl ⟨t3, hnz1, hnz2, hp1, hp2, hc, he, het, hb, hpr⟩)
  rw [ite_eq_right t3] at hu hpr
  by_cases t4 : fieldM qh 0 = lit 4
  · rw [ite_eq_left t4] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t4] at hu hpr
  by_cases t5 : fieldM qh 0 = lit 5
  · rw [ite_eq_left t5] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t5] at hu hpr
  by_cases t6 : fieldM qh 0 = lit 6
  · rw [ite_eq_left t6] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    have hb : fieldM (cellTyM B qh C) 1 = eNegM (fieldM (cellTyM B (fieldM qh 1) C) 1) := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inr (.inl ⟨t6, hok.1, hok.2, hb, hpr⟩))
  rw [ite_eq_right t6] at hu hpr
  by_cases t7 : fieldM qh 0 = lit 7
  · rw [ite_eq_left t7] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨h1, hisP, hne⟩ := hok
    have hb : fieldM (cellTyM B qh C) 1 = fieldM (fieldM (cellTyM B (fieldM qh 1) C) 1) 1 := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inl ⟨t7, h1, by rw [hb, ← hne]; exact hisP, hb, hpr⟩)))
  rw [ite_eq_right t7] at hu hpr
  by_cases t8 : fieldM qh 0 = lit 8
  · rw [ite_eq_left t8] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t8] at hu hpr
  by_cases t9 : fieldM qh 0 = lit 9
  · rw [ite_eq_left t9] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t9] at hu hpr
  by_cases t10 : fieldM qh 0 = lit 10
  · rw [ite_eq_left t10] at hu hpr
    rw [hok_eq, hu, fstPair] at hok; simp only [ite_one_iff] at hok
    obtain ⟨htm, h4, ht4⟩ := hok
    have hb : fieldM (cellTyM B qh C) 1 = eAllM (fieldM qh 1) (fieldM qh 2) := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inl ⟨t10, htm, h4, ht4, hb, hpr⟩))))
  rw [ite_eq_right t10] at hu hpr
  by_cases t11 : fieldM qh 0 = lit 11
  · rw [ite_eq_left t11] at hu; rw [hty_eq, hu, sndPair] at hneg
    exact False.elim (sPos_ne_sNeg _ _ hneg)
  rw [ite_eq_right t11] at hu hpr
  by_cases t12 : fieldM qh 0 = lit 12
  · rw [ite_eq_left t12] at hu hpr
    rw [hok_eq, hu, fstPair] at hok
    have hb : fieldM (cellTyM B qh C) 1 =
        eEqM (Aperture.PRA.F (kontTyM B (fieldM qh 1) C)) (G (kontTyM B (fieldM qh 1) C)) := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t12, hok, hb, hpr⟩)))))
  rw [ite_eq_right t12] at hu hpr
  by_cases t13 : fieldM qh 0 = lit 13
  · rw [ite_eq_left t13] at hu hpr
    have hb : fieldM (cellTyM B qh C) 1 = eBotM := by
      rw [hty_eq, hu, sndPair, sNegM, fieldM_node1_1]
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨t13, hb, hpr⟩)))))
  rw [ite_eq_right t13, ite_eq_right h14, ite_eq_right h15] at hu
  rw [hok_eq, hu, fstPair] at hok; exact False.elim (zeroNeOne hok)

private theorem node_tag_ne {t1 t2 : Nat} (h : t1 ≠ t2) {x y : M}
    (hx : fieldM x 0 = lit t1) (hy : fieldM y 0 = lit t2) : x ≠ y := fun e => by
  rw [e] at hx; exact lit_ne h (hx.symm.trans hy)

/-! ### `play` transition (all head/core pairs, paid 1..3 steps) -/

private theorem play_step (hB : B.Laws M) {C cmd : M}
    (hC : badRoofM C = O)
    (hp : cellOkM B (fieldM cmd 1) C = O)
    (hq : cellOkM B (fieldM cmd 2) C = O)
    (hpos : cellTyM B (fieldM cmd 1) C = sPosM (fieldM (cellTyM B (fieldM cmd 1) C) 1))
    (hneg : cellTyM B (fieldM cmd 2) C = sNegM (fieldM (cellTyM B (fieldM cmd 2) C) 1))
    (hz : zigOk rootBetaPR (fieldM cmd 3)
      (fieldM (cellTyM B (fieldM cmd 1) C) 1) (fieldM (cellTyM B (fieldM cmd 2) C) 1)) :
    let ch := at1 playChargePR cmd
    let st' := at2 (playNextPR B) C cmd
    ch ≠ Z ∧ at1 (walletOkPR B) st' = O ∧
    withdrawM ch (billApplyM (cellPriceM B (fieldM cmd 1)) (cellPriceM B (fieldM cmd 2))) =
      S (at1 (walletPricePR B) st') := by
  intro ch st'
  let p := fieldM cmd 1; let q := fieldM cmd 2; let z := fieldM cmd 3
  let ph := stripHeadM p; let zp := stripZigM p
  let qh := stripHeadM q; let zq := stripZigM q
  obtain ⟨hph_ok, hp14, hp15, hp_pr, hps, _⟩ := strip_sound B p C hp
  obtain ⟨hqh_ok, hq14, hq15, hq_pr, _, hqs⟩ := strip_sound B q C hq
  obtain ⟨hph_pos, hzp⟩ := hps hpos
  obtain ⟨hqh_neg, hzq⟩ := hqs hneg
  let a0 := fieldM (cellTyM B ph C) 1
  let b0 := fieldM (cellTyM B qh C) 1
  let zAll := app (app zp z) (revZigM zq)
  have hzAll : zigOk rootBetaPR zAll a0 b0 :=
    zigOk_append (zigOk_append hzp hz) (zigOk_rev hzq)
  have hzRev : zigOk rootBetaPR (revZigM zAll) b0 a0 := zigOk_rev hzAll
  have hch_ev : ch =
      if fieldM ph 0 = lit 1 then O
      else if fieldM ph 0 = lit 8 then O
      else if fieldM ph 0 = lit 9 then O
      else if fieldM qh 0 = lit 0 then lit 3
      else if fieldM qh 0 = lit 7 then lit 2
      else if fieldM ph 0 = lit 4 then lit 3
      else if fieldM ph 0 = lit 11 then O
      else lit 2 := by
    show at1 playChargePR cmd = _
    unfold at1 playChargePR
    have hp0 : push cmd Fin.elim0 0 = cmd := rfl
    simp only [pMatchIte, oneE, fieldE, incE, constN, const_model, Equations.proj, Equations.zero,
      hp0, fE]
    rfl
  have hnext_ev : st' =
      let pF := fieldM ph 1
      let pA1 := fieldM (Aperture.PRA.head pF) 1
      let stClos := pairN C (cmdExecM pF (fieldM ph 2) (consN (cCastNM pA1 (revZigM zAll) qh) (fieldM ph 3)))
      let pR8 := fieldM ph 1
      let pA8 := fieldM (fieldM (cellTyM B pR8 C) 1) 1
      let stPosOut := pairN C (cmdPlayM (cDenyM (cCastNM pA8 (revZigM zAll) qh)) pR8 Z)
      let pT9 := fieldM ph 1
      let pP9 := fieldM ph 2
      let pB9 := fieldM (cellTyM B pP9 C) 1
      let pS9 := fieldM pB9 1; let pA9 := fieldM pB9 2
      let pInst9 := at2 plugPR (pairN pA9 Z) pT9
      let stSpecOut := pairN C (cmdPlayM pP9 (cRequestM pS9 pA9 pT9 (cCastNM pInst9 (revZigM zAll) qh)) Z)
      let qM := fieldM qh 1
      let qA1 := fieldM (fieldM qM 1) 1; let qA2 := fieldM (fieldM qM 1) 2
      let stAmbient := if rawBadM qA2 = Z
        then pairN (consN (sNegM qA1) C) (cmdPlayM (fieldM ph 1) (cNeutralM (sNegM qA1)) Z)
        else pairN (consN (sNegM qA2) C) (cmdPlayM (fieldM ph 2) (cNeutralM (sNegM qA2)) Z)
      let qR7 := fieldM qh 1
      let qB7 := fieldM (fieldM (cellTyM B qR7 C) 1) 1
      let stNegOut := pairN C (cmdPlayM qR7 (cAffirmM (cCastPM qB7 zAll ph)) Z)
      let stPairSplit := pairN C (cmdExecM (fieldM qh 1) (fieldM qh 2) (consN (fieldM ph 1) (consN (fieldM ph 2) (fieldM qh 3))))
      let famInst := at2 plugPR (pairN (fieldM ph 3) Z) (fieldM qh 3)
      let famSpec := at2 B.codeSpec (fieldM ph 5) (pairN (pairN (fieldM ph 1) (fieldM ph 2)) (fieldM qh 3))
      let stFamReq := pairN C (cmdExecM (consN (sNegM famInst) (fieldM ph 4)) famSpec (consN (fieldM qh 4) (fieldM ph 6)))
      let stDenyAffirm := pairN C (cmdPlayM (fieldM qh 1) (fieldM ph 1) Z)
      let stLineTake := pairN C (cmdRetLineM (fieldM ph 1) (fieldM qh 1))
      let stCoreCore :=
        if fieldM ph 0 = lit 2 then stPairSplit
        else if fieldM ph 0 = lit 4 then stFamReq
        else if fieldM ph 0 = lit 5 then stDenyAffirm
        else stLineTake
      let stCore := if fieldM qh 0 = lit 0 then stAmbient else if fieldM qh 0 = lit 7 then stNegOut else stCoreCore
      if fieldM ph 0 = lit 1 then stClos else if fieldM ph 0 = lit 8 then stPosOut else if fieldM ph 0 = lit 9 then stSpecOut else stCore := by
    show at2 (playNextPR B) C cmd = _
    unfold at2 playNextPR
    have hp0 : push C (push cmd Fin.elim0) 0 = C := rfl
    have hp1 : push C (push cmd Fin.elim0) 1 = cmd := rfl
    simp only [pMatchIte, chooseIte, pairE, pNode4E, pNode3E, pNode2E, pNode1E, push_model,
      headE, twoE, oneE, fieldE, Equations.proj, Equations.zero, hp0, hp1, fE, gE, app_exact]
    rfl
  dsimp only at hnext_ev
  rw [← hp_pr, ← hq_pr]
  have hpc := posHead_cases B hC hph_ok hph_pos hp14 hp15
  dsimp only at hpc
  rcases hpc with ⟨tp1, hfnz, hhd, hc, he, het, hprp⟩ |
    ⟨tp2, hu_ok, hv_ok, hu_pos, hv_pos, ha2, hprp⟩ |
    ⟨tp4, hfr, hc, he, het, ha4, hprp⟩ |
    ⟨tp5, hq1_ok, hq1_neg, ha5, hprp⟩ |
    ⟨tp8, hr8_ok, hr8_ty, ha8, hprp⟩ |
    ⟨tp9, hp9_ok, hp9_ty, htm9, ha9, hprp⟩ |
    ⟨tp11, hlc11, ha11, hprp⟩
  · -- ph = clos
    rw [tp1] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
    rw [hch_ev, hnext_ev, walletOk_exec, walletPrice_exec, hprp, debit_clos, envPriceM_cons, cellPriceM_castN]
    have hA1 : fieldM (Aperture.PRA.head (fieldM ph 1)) 1 = a0 := by rw [hhd, sNegM, fieldM_node1_1]
    have hcn := cellCheck_castN B b0 a0 (revZigM zAll) qh C hqh_ok hqh_neg hzRev
    refine ⟨oneNeZero, ⟨hC, hc, (envOkM_cons B _ _ C).mpr ⟨by rw [hA1]; exact hcn.1, he⟩, ?_⟩, rfl⟩
    rw [envTyM_cons, hA1, hcn.2, het, ← hhd, cons_eta _ hfnz]
  · -- ph = pair (core)
    have hnc := negHead_cases B hqh_ok hqh_neg hq14 hq15
    dsimp only at hnc
    have hrigP : rootBetaM a0 = Z := by show rootBetaM (fieldM (cellTyM B ph C) 1) = Z; rw [ha2]; exact rootBetaM_conj _ _
    rcases hnc with ⟨tq0, hf1, hm, hprq⟩ | ⟨tq3, hnz1, hnz2, hh1, hh2, hc, he, het, hb3, hprq⟩ |
      ⟨tq6, _, _, hb6, _⟩ | ⟨tq7, hr7_ok, hr7_ty, hb7, hprq⟩ |
      ⟨tq10, _, _, _, hb10, _⟩ | ⟨tq12, _, hb12, _⟩ | ⟨tq13, hb13, _⟩
    · -- pair vs neutral
      rw [tp2, tq0] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      have hab : fieldM (cellTyM B ph C) 1 = fieldM (cellTyM B qh C) 1 := nearAmbient_rigid hC hm hrigP hzAll
      have hb_eq : fieldM (cellTyM B qh C) 1 =
          eConjM (fieldM (cellTyM B (fieldM ph 1) C) 1) (fieldM (cellTyM B (fieldM ph 2) C) 1) :=
        hab.symm.trans ha2
      let a1 := fieldM (cellTyM B (fieldM ph 1) C) 1
      let a2 := fieldM (cellTyM B (fieldM ph 2) C) 1
      have hqA1 : fieldM (fieldM (fieldM qh 1) 1) 1 = a1 := by
        rw [hf1, sNegM, fieldM_node1_1, hb_eq, eConjM, fieldM_node2_1]
      have hqA2 : fieldM (fieldM (fieldM qh 1) 1) 2 = a2 := by
        rw [hf1, sNegM, fieldM_node1_1, hb_eq, eConjM, fieldM_node2_2]
      rw [hqA1, hqA2] at hnext_ev
      rw [hch_ev, hnext_ev, hprp, hprq, hb_eq, sinkM_conj]
      by_cases hba2 : rawBadM (fieldM (cellTyM B (fieldM ph 2) C) 1) = Z
      · rw [ite_eq_left hba2, hba2, walletOk_play, walletPrice_play, debit_pair_sink_left,
          cellPriceM_neutral, deskM_neg]
        have hba1 : rawBadM a1 ≠ Z := fun h1 =>
          badNegativeM hC hm (by
            rw [hb_eq, rawBadM_conj]
            change Aperture.PRA.cond (rawBadM a1) (rawBadM a2) O = Z
            rw [h1, condZ]; exact hba2)
        have hC' : badRoofM (consN (sNegM a1) C) = O := badConsM hC hba1
        have hu' := (checkInfo_cons_C B (fieldM ph 1) (sNegM a1) C).1 hu_ok
        have hneu := cellCheck_neutral B (sNegM a1) (consN (sNegM a1) C)
        have hneu_ok : cellOkM B (cNeutralM (sNegM a1)) (consN (sNegM a1) C) = O :=
          hneu.1.mpr ⟨by rw [memM_cons, ite_eq_left rfl], .inr (by rw [fieldM_sNeg])⟩
        refine ⟨lit_ne_zero 2, ⟨hC', hu'.1, hneu_ok, ?_, ?_, ?_⟩, rfl⟩
        · rw [hu'.2]; exact hu_pos
        · rw [hneu.2, fieldM_sNeg]
        · rw [hu'.2, hneu.2, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
      · rw [ite_eq_right hba2, walletOk_play, walletPrice_play, debit_pair_sink_right _ _ hba2,
          cellPriceM_neutral, deskM_neg]
        have hC' : badRoofM (consN (sNegM a2) C) = O := badConsM hC hba2
        have hv' := (checkInfo_cons_C B (fieldM ph 2) (sNegM a2) C).1 hv_ok
        have hneu := cellCheck_neutral B (sNegM a2) (consN (sNegM a2) C)
        have hneu_ok : cellOkM B (cNeutralM (sNegM a2)) (consN (sNegM a2) C) = O :=
          hneu.1.mpr ⟨by rw [memM_cons, ite_eq_left rfl], .inr (by rw [fieldM_sNeg])⟩
        refine ⟨lit_ne_zero 2, ⟨hC', hv'.1, hneu_ok, ?_, ?_, ?_⟩, rfl⟩
        · rw [hv'.2]; exact hv_pos
        · rw [hneu.2, fieldM_sNeg]
        · rw [hv'.2, hneu.2, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
    · -- pair vs split
      rw [tp2, tq3] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      have hab : a0 = b0 := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb3]; exact rootBetaM_conj _ _) hzAll
      have hce : eConjM (fieldM (cellTyM B (fieldM ph 1) C) 1) (fieldM (cellTyM B (fieldM ph 2) C) 1) =
          eConjM (fieldM (Aperture.PRA.head (fieldM qh 1)) 1) (fieldM (Aperture.PRA.head (tail (fieldM qh 1))) 1) :=
        ha2.symm.trans (hab.trans hb3)
      have ha1 : fieldM (cellTyM B (fieldM ph 1) C) 1 = fieldM (Aperture.PRA.head (fieldM qh 1)) 1 := by
        have := congrArg (fun u => fieldM u 1) hce; rwa [eConjM, eConjM, fieldM_node2_1, fieldM_node2_1] at this
      have ha2' : fieldM (cellTyM B (fieldM ph 2) C) 1 = fieldM (Aperture.PRA.head (tail (fieldM qh 1))) 1 := by
        have := congrArg (fun u => fieldM u 2) hce; rwa [eConjM, eConjM, fieldM_node2_2, fieldM_node2_2] at this
      rw [hch_ev, hnext_ev, walletOk_exec, walletPrice_exec, hprp, hprq,
        debit_pair_split _ _ (hB.plan_nz _ _ hc), envPriceM_cons, envPriceM_cons]
      refine ⟨lit_ne_zero 1, ⟨hC, hc, (envOkM_cons B _ _ C).mpr ⟨hu_ok, (envOkM_cons B _ _ C).mpr ⟨hv_ok, he⟩⟩, ?_⟩, rfl⟩
      rw [envTyM_cons, envTyM_cons, hu_pos, hv_pos, ha1, ha2', ← hh1, ← hh2, het,
        cons_eta _ hnz2, cons_eta _ hnz1]
    · -- pair vs affirm: impossible
      exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb6]; exact rootBetaM_neg _) hzAll
      have hce := ha2.symm.trans (hab.trans hb6)
      exact node_tag_ne (by decide) (fieldM_node2_0 11 _ _) (fieldM_node1_0 10 _) hce
    · -- pair vs negOut
      rw [tp2, tq7] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, hprq,
        debit_core_negOut, cellPriceM_affirm, cellPriceM_castP, hprp]
      have hcp := cellCheck_castP B a0 b0 zAll ph C hph_ok hph_pos hzAll
      have haf := cellCheck_affirm B _ b0 C hcp.1 hcp.2
      refine ⟨lit_ne_zero 1, ⟨hC, hr7_ok, by rw [← hb7]; exact haf.1, ?_, ?_, ?_⟩, rfl⟩
      · rw [hr7_ty, fieldM_sPos]
      · rw [← hb7, haf.2, fieldM_sNeg]
      · rw [← hb7, haf.2, hr7_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
    · -- pair vs request: impossible
      exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb10]; exact rootBetaM_all _ _) hzAll
      have hce := ha2.symm.trans (hab.trans hb10)
      exact node_tag_ne (by decide) (fieldM_node2_0 11 _ _) (fieldM_node2_0 12 _ _) hce
    · -- pair vs takeLine: impossible
      exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb12]; exact rootBetaM_eq _ _) hzAll
      have hce := ha2.symm.trans (hab.trans hb12)
      exact node_tag_ne (by decide) (fieldM_node2_0 11 _ _) (fieldM_node2_0 8 _ _) hce
    · -- pair vs stop: impossible
      exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb13]; exact rootBetaM_bot) hzAll
      have hce := ha2.symm.trans (hab.trans hb13)
      exact node_tag_ne (by decide) (fieldM_node2_0 11 _ _) (fieldM_node0_0 7) hce
  · -- ph = family (core)
    have hnc := negHead_cases B hqh_ok hqh_neg hq14 hq15
    dsimp only at hnc
    have hrigP : rootBetaM a0 = Z := by show rootBetaM (fieldM (cellTyM B ph C) 1) = Z; rw [ha4]; exact rootBetaM_all _ _
    rcases hnc with ⟨tq0, _, hm, _⟩ | ⟨tq3, _, _, _, _, _, _, _, hb3, _⟩ |
      ⟨tq6, _, _, hb6, _⟩ | ⟨tq7, hr7_ok, hr7_ty, hb7, hprq⟩ |
      ⟨tq10, htm10, hq4_ok, hq4_ty, hb10, hprq⟩ | ⟨tq12, _, hb12, _⟩ | ⟨tq13, hb13, _⟩
    · -- family vs neutral: impossible
      exfalso
      have hab : fieldM (cellTyM B ph C) 1 = fieldM (cellTyM B qh C) 1 := nearAmbient_rigid hC hm hrigP hzAll
      exact badNegativeM hC hm (by rw [← hab, ha4]; exact rawBadM_all _ _)
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb3]; exact rootBetaM_conj _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 12 _ _) (fieldM_node2_0 11 _ _) (ha4.symm.trans (hab.trans hb3))
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb6]; exact rootBetaM_neg _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 12 _ _) (fieldM_node1_0 10 _) (ha4.symm.trans (hab.trans hb6))
    · -- family vs negOut
      rw [tp4, tq7] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, hprq,
        debit_core_negOut, cellPriceM_affirm, cellPriceM_castP, hprp]
      have hcp := cellCheck_castP B a0 b0 zAll ph C hph_ok hph_pos hzAll
      have haf := cellCheck_affirm B _ b0 C hcp.1 hcp.2
      refine ⟨lit_ne_zero 1, ⟨hC, hr7_ok, by rw [← hb7]; exact haf.1, ?_, ?_, ?_⟩, rfl⟩
      · rw [hr7_ty, fieldM_sPos]
      · rw [← hb7, haf.2, fieldM_sNeg]
      · rw [← hb7, haf.2, hr7_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
    · -- family vs request
      rw [tp4, tq10] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb10]; exact rootBetaM_all _ _) hzAll
      have hall := ha4.symm.trans (hab.trans hb10)
      have hs_eq : fieldM ph 1 = fieldM qh 1 := by
        have := congrArg (fun u => fieldM u 1) hall; rwa [eAllM, eAllM, fieldM_node2_1, fieldM_node2_1] at this
      have ha_eq : fieldM ph 3 = fieldM qh 2 := by
        have := congrArg (fun u => fieldM u 2) hall; rwa [eAllM, eAllM, fieldM_node2_2, fieldM_node2_2] at this
      have htm' : at2 B.termOk (fieldM ph 1) (fieldM qh 3) = O := by rwa [hs_eq]
      have hsp_ok := hB.spec_ok (fieldM ph 5) (fieldM ph 1) (fieldM ph 2) (fieldM ph 3) (fieldM ph 4) (fieldM qh 3) hfr htm' hc
      have hsp_pl := hB.spec_plan (fieldM ph 5) (fieldM ph 1) (fieldM ph 2) (fieldM ph 3) (fieldM ph 4) (fieldM qh 3) hfr htm' hc
      rw [hch_ev, hnext_ev, walletOk_exec, walletPrice_exec, hprp, hprq,
        debit_family_request, hsp_pl, envPriceM_cons]
      refine ⟨lit_ne_zero 2, ⟨hC, hsp_ok, (envOkM_cons B _ _ C).mpr ⟨hq4_ok, he⟩, ?_⟩, rfl⟩
      rw [envTyM_cons, hq4_ty, ha_eq, het]
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb12]; exact rootBetaM_eq _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 12 _ _) (fieldM_node2_0 8 _ _) (ha4.symm.trans (hab.trans hb12))
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb13]; exact rootBetaM_bot) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 12 _ _) (fieldM_node0_0 7) (ha4.symm.trans (hab.trans hb13))
  · -- ph = deny (core)
    have hnc := negHead_cases B hqh_ok hqh_neg hq14 hq15
    dsimp only at hnc
    have hrigP : rootBetaM a0 = Z := by show rootBetaM (fieldM (cellTyM B ph C) 1) = Z; rw [ha5]; exact rootBetaM_neg _
    rcases hnc with ⟨tq0, _, hm, _⟩ | ⟨tq3, _, _, _, _, _, _, _, hb3, _⟩ |
      ⟨tq6, hp1_ok, hp1_pos, hb6, hprq⟩ | ⟨tq7, hr7_ok, hr7_ty, hb7, hprq⟩ |
      ⟨tq10, _, _, _, hb10, _⟩ | ⟨tq12, _, hb12, _⟩ | ⟨tq13, hb13, _⟩
    · exfalso
      have hab : fieldM (cellTyM B ph C) 1 = fieldM (cellTyM B qh C) 1 := nearAmbient_rigid hC hm hrigP hzAll
      exact badNegativeM hC hm (by rw [← hab, ha5]; exact rawBadM_neg _)
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb3]; exact rootBetaM_conj _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node1_0 10 _) (fieldM_node2_0 11 _ _) (ha5.symm.trans (hab.trans hb3))
    · -- deny vs affirm
      rw [tp5, tq6] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb6]; exact rootBetaM_neg _) hzAll
      have hneg_eq := ha5.symm.trans (hab.trans hb6)
      have hinner : fieldM (cellTyM B (fieldM ph 1) C) 1 = fieldM (cellTyM B (fieldM qh 1) C) 1 := by
        have := congrArg (fun u => fieldM u 1) hneg_eq; rwa [eNegM, eNegM, fieldM_node1_1, fieldM_node1_1] at this
      rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, hprq, debit_deny_affirm]
      exact ⟨lit_ne_zero 1, ⟨hC, hp1_ok, hq1_ok, hp1_pos, hq1_neg, by rw [hinner]; exact zigOk_nil rootBetaPR _⟩, rfl⟩
    · -- deny vs negOut
      rw [tp5, tq7] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, hprq,
        debit_core_negOut, cellPriceM_affirm, cellPriceM_castP, hprp]
      have hcp := cellCheck_castP B a0 b0 zAll ph C hph_ok hph_pos hzAll
      have haf := cellCheck_affirm B _ b0 C hcp.1 hcp.2
      refine ⟨lit_ne_zero 1, ⟨hC, hr7_ok, by rw [← hb7]; exact haf.1, ?_, ?_, ?_⟩, rfl⟩
      · rw [hr7_ty, fieldM_sPos]
      · rw [← hb7, haf.2, fieldM_sNeg]
      · rw [← hb7, haf.2, hr7_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb10]; exact rootBetaM_all _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node1_0 10 _) (fieldM_node2_0 12 _ _) (ha5.symm.trans (hab.trans hb10))
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb12]; exact rootBetaM_eq _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node1_0 10 _) (fieldM_node2_0 8 _ _) (ha5.symm.trans (hab.trans hb12))
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb13]; exact rootBetaM_bot) hzAll
      exact node_tag_ne (by decide) (fieldM_node1_0 10 _) (fieldM_node0_0 7) (ha5.symm.trans (hab.trans hb13))
  · -- ph = posOut
    rw [tp8] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
    rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, debit_posOut, cellPriceM_deny, cellPriceM_castN]
    have hcn := cellCheck_castN B b0 a0 (revZigM zAll) qh C hqh_ok hqh_neg hzRev
    have hdn := cellCheck_deny B _ a0 C hcn.1 hcn.2
    refine ⟨oneNeZero, ⟨hC, by rw [← ha8]; exact hdn.1, hr8_ok, ?_, ?_, ?_⟩, rfl⟩
    · rw [← ha8, hdn.2, fieldM_sPos]
    · rw [hr8_ty, fieldM_sNeg]
    · rw [← ha8, hdn.2, hr8_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- ph = specOut
    rw [tp9] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
    rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, debit_specOut,
      cellPriceM_request, cellPriceM_castN]
    let b2 := fieldM (cellTyM B (fieldM ph 2) C) 1
    let s := fieldM b2 1; let body := fieldM b2 2
    have hcn := cellCheck_castN B b0 (at2 plugPR (pairN body Z) (fieldM ph 1)) (revZigM zAll) qh C
      hqh_ok hqh_neg (by rw [← ha9]; exact hzRev)
    have hreq := cellCheck_request B s body (fieldM ph 1) _ C htm9 hcn.1 hcn.2
    refine ⟨oneNeZero, ⟨hC, hp9_ok, hreq.1, ?_, ?_, ?_⟩, rfl⟩
    · rw [hp9_ty, fieldM_sPos]
    · rw [hreq.2, fieldM_sNeg]
    · rw [hreq.2, hp9_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
  · -- ph = line (core)
    have hnc := negHead_cases B hqh_ok hqh_neg hq14 hq15
    dsimp only at hnc
    have hrigP : rootBetaM a0 = Z := by show rootBetaM (fieldM (cellTyM B ph C) 1) = Z; rw [ha11]; exact rootBetaM_eq _ _
    rcases hnc with ⟨tq0, _, hm, _⟩ | ⟨tq3, _, _, _, _, _, _, _, hb3, _⟩ |
      ⟨tq6, _, _, hb6, _⟩ | ⟨tq7, hr7_ok, hr7_ty, hb7, hprq⟩ |
      ⟨tq10, _, _, _, hb10, _⟩ | ⟨tq12, hk_ok, hb12, hprq⟩ | ⟨tq13, hb13, _⟩
    · -- line vs neutral: impossible by noClashEM!
      exfalso
      have hab : fieldM (cellTyM B ph C) 1 = fieldM (cellTyM B qh C) 1 := nearAmbient_rigid hC hm hrigP hzAll
      rw [← hab, ha11] at hm
      exact noClashEM hC hlc11 hm
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb3]; exact rootBetaM_conj _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 8 _ _) (fieldM_node2_0 11 _ _) (ha11.symm.trans (hab.trans hb3))
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb6]; exact rootBetaM_neg _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 8 _ _) (fieldM_node1_0 10 _) (ha11.symm.trans (hab.trans hb6))
    · -- line vs negOut
      rw [tp11, tq7] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      rw [hch_ev, hnext_ev, walletOk_play, walletPrice_play, hprp, hprq,
        debit_core_negOut, cellPriceM_affirm, cellPriceM_castP, hprp]
      have hcp := cellCheck_castP B a0 b0 zAll ph C hph_ok hph_pos hzAll
      have haf := cellCheck_affirm B _ b0 C hcp.1 hcp.2
      refine ⟨lit_ne_zero 1, ⟨hC, hr7_ok, by rw [← hb7]; exact haf.1, ?_, ?_, ?_⟩, rfl⟩
      · rw [hr7_ty, fieldM_sPos]
      · rw [← hb7, haf.2, fieldM_sNeg]
      · rw [← hb7, haf.2, hr7_ty, fieldM_sPos, fieldM_sNeg]; exact zigOk_nil rootBetaPR _
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb10]; exact rootBetaM_all _ _) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 8 _ _) (fieldM_node2_0 12 _ _) (ha11.symm.trans (hab.trans hb10))
    · -- line vs takeLine
      rw [tp11, tq12] at hch_ev hnext_ev; peel_tag at hch_ev; peel_tag at hnext_ev
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb12]; exact rootBetaM_eq _ _) hzAll
      have heq_eq := ha11.symm.trans (hab.trans hb12)
      have hf_eq : Aperture.PRA.F (lineEndsM (fieldM ph 1)) = Aperture.PRA.F (kontTyM B (fieldM qh 1) C) := by
        have := congrArg (fun u => fieldM u 1) heq_eq; rwa [eEqM, eEqM, fieldM_node2_1, fieldM_node2_1] at this
      have hg_eq : G (lineEndsM (fieldM ph 1)) = G (kontTyM B (fieldM qh 1) C) := by
        have := congrArg (fun u => fieldM u 2) heq_eq; rwa [eEqM, eEqM, fieldM_node2_2, fieldM_node2_2] at this
      have hty_eq : kontTyM B (fieldM qh 1) C = lineEndsM (fieldM ph 1) := by
        rw [← StockPairRaw.pair_eta (kontTyM B (fieldM qh 1) C),
          ← StockPairRaw.pair_eta (lineEndsM (fieldM ph 1)), hf_eq, hg_eq]
      rw [hch_ev, hnext_ev, walletOk_retLine, walletPrice_retLine, hprp, hprq, debit_line_takeLine]
      exact ⟨oneNeZero, ⟨hC, hlc11, hk_ok, hty_eq⟩, rfl⟩
    · exfalso
      have hab := zig_rigidEq hrigP (by show rootBetaM (fieldM (cellTyM B qh C) 1) = Z; rw [hb13]; exact rootBetaM_bot) hzAll
      exact node_tag_ne (by decide) (fieldM_node2_0 8 _ _) (fieldM_node0_0 7) (ha11.symm.trans (hab.trans hb13))

/-! ### `arith` transition (all 12 `Line` cases: `hyp` paid, 11 quiet) -/

private theorem arith_step {C cmd : M}
    (hC : badRoofM C = O)
    (hlc : lineCheckM (fieldM cmd 1) (fieldM cmd 2) = O)
    (hg : envOkM B (fieldM cmd 3) C = O)
    (hgt : envTyM B (fieldM cmd 3) C = fieldM cmd 2)
    (hj : kontOkM B (fieldM cmd 4) C = O)
    (hjt : kontTyM B (fieldM cmd 4) C = lineEndsM (fieldM cmd 1)) :
    let d := fieldM cmd 1; let F := fieldM cmd 2; let g := fieldM cmd 3; let j := fieldM cmd 4
    let ch : M := if fieldM d 0 = lit 0 then O else Z
    let st' := at2 arithNextPR C cmd
    at1 (walletOkPR B) st' = O ∧
    withdrawM ch (billApplyM (pendingLinesM (envPriceM B g) (kontPriceM B j) (lineSlotsM d F)) valUnitM) =
      S (at1 (walletPricePR B) st') ∧
    (ch = Z → at1 walletDebtPR st' <ₚ lineDebtM d ⊕ₚ kontDebtM j) := by
  intro d F g j ch st'
  have hnext_ev : st' =
      let d1 := fieldM d 1; let d2 := fieldM d 2; let d3 := fieldM d 3
      let slot0 := firstSlotM (sPosM (eEqM d1 d2)) F
      pairN C
        (if fieldM d 0 = lit 0 then cmdPlayM (valAtM slot0 g) (cTakeLineM j) Z
        else if fieldM d 0 = lit 2 then cmdArithM d1 F g (kSymM j)
        else if fieldM d 0 = lit 3 then cmdArithM d1 F g (kTransLM d2 F g j)
        else if fieldM d 0 = lit 4 then cmdArithM d1 F g (kSuccM j)
        else if fieldM d 0 = lit 5 then cmdArithM d1 F g (kAddLM d2 F g j)
        else if fieldM d 0 = lit 6 then cmdArithM d1 F g (kMulLM d2 F g j)
        else if fieldM d 0 = lit 7 then cmdArithM d3 F g (kInjM j)
        else cmdRetLineM d j) := by
    show at2 arithNextPR C cmd = _
    unfold at2 arithNextPR
    have hp0 : push C (push cmd Fin.elim0) 0 = C := rfl
    have hp1 : push C (push cmd Fin.elim0) 1 = cmd := rfl
    simp only [pairE, pMatchIte, pNode4E, pNode3E, pNode2E, pNode1E, value_model, twoE, fieldE,
      Equations.proj, Equations.zero, hp0, hp1]
    rfl
  have hc := lineCheckM_rec d F
  have he := lineEndsM_rec d
  have hs := lineSlotsM_rec d F
  have hd := lineDebtM_rec d
  dsimp only at hnext_ev hc he hs hd
  by_cases t0 : fieldM d 0 = lit 0
  · -- hyp (paid 1)
    rw [t0] at hnext_ev hc he hs; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs
    have hch : ch = O := ite_eq_left t0
    rw [hch, hnext_ev, walletOk_play, walletPrice_play]
    rw [hc] at hlc
    obtain ⟨hlt, hhit⟩ := firstSlot_hit hlc
    have hlt' : firstSlotM (sPosM (eEqM (fieldM d 1) (fieldM d 2))) F <ₚ at1 lenPR g := by
      rwa [← envOkM_len B g C, hgt]
    have hv := envOkM_valAtM B hg hlt'; rw [hgt, hhit] at hv
    have htk := cellCheck_takeLine B j C hj
    rw [hs, pendingLinesM_cons, pendingLinesM_Z, valAtM_envPriceM B hlt', debit_arith_hyp, cellPriceM_takeLine]
    refine ⟨⟨hC, hv.1, htk.1, ?_, ?_, ?_⟩, rfl, fun ez => False.elim (oneNeZero ez)⟩
    · rw [hv.2, fieldM_sPos]
    · rw [htk.2, fieldM_sNeg]
    · rw [hv.2, htk.2, hjt, he, fstPair, sndPair, fieldM_sPos, fieldM_sNeg]
      exact zigOk_nil rootBetaPR _
  have hch : ch = Z := ite_eq_right t0
  rw [hch, withdrawM_Z]
  by_cases t1 : fieldM d 0 = lit 1
  · -- refl (quiet)
    rw [t1] at hnext_ev hs hd; peel_tag at hnext_ev; peel_tag at hs; peel_tag at hd
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hs, pendingLinesM_Z, hd]
    have hlcC : lineCheckM d C = O := by rw [lineCheckM_rec, t1]; peel_tag
    exact ⟨⟨hC, hlcC, hj, hjt⟩, rfl, fun _ => lt_add_O _⟩
  by_cases t2 : fieldM d 0 = lit 2
  · -- sym (quiet)
    rw [t2] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc
    have hks := kontCheck_sym B j (G (lineEndsM (fieldM d 1))) (Aperture.PRA.F (lineEndsM (fieldM d 1))) C hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd, kontPriceM_sym, kontDebtM_sym]
    exact ⟨⟨hC, hlc, hg, hgt, hks.1, by rw [hks.2, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_add_lit2_S _ _⟩
  by_cases t3 : fieldM d 0 = lit 3
  · -- trans (quiet)
    rw [t3] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc; simp only [ite_one_iff] at hlc
    obtain ⟨h1, h2, hmid⟩ := hlc
    have hkt := kontCheck_transL B (fieldM d 2) F g j
      (Aperture.PRA.F (lineEndsM (fieldM d 1))) (Aperture.PRA.F (lineEndsM (fieldM d 2)))
      (G (lineEndsM (fieldM d 2))) C h2 (StockPairRaw.pair_eta _).symm hg hgt hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd,
      pendingLinesM_app, kontPriceM_transL, kontDebtM_transL]
    exact ⟨⟨hC, h1, hg, hgt, hkt.1, by rw [hkt.2, ← hmid, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit3_lit2 _ _ _⟩
  by_cases t4 : fieldM d 0 = lit 4
  · -- succ (quiet)
    rw [t4] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc
    have hks := kontCheck_succ B j (Aperture.PRA.F (lineEndsM (fieldM d 1))) (G (lineEndsM (fieldM d 1))) C hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd, kontPriceM_succ, kontDebtM_succ]
    exact ⟨⟨hC, hlc, hg, hgt, hks.1, by rw [hks.2, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_add_lit2_S _ _⟩
  by_cases t5 : fieldM d 0 = lit 5
  · -- add (quiet)
    rw [t5] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc; obtain ⟨h1, h2⟩ := ite_one_iff.mp hlc
    have hka := kontCheck_addL B (fieldM d 2) F g j
      (Aperture.PRA.F (lineEndsM (fieldM d 1))) (G (lineEndsM (fieldM d 1)))
      (Aperture.PRA.F (lineEndsM (fieldM d 2))) (G (lineEndsM (fieldM d 2))) C
      h2 (StockPairRaw.pair_eta _).symm hg hgt hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd,
      pendingLinesM_app, kontPriceM_addL, kontDebtM_addL]
    exact ⟨⟨hC, h1, hg, hgt, hka.1, by rw [hka.2, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit3_lit2 _ _ _⟩
  by_cases t6 : fieldM d 0 = lit 6
  · -- mul (quiet)
    rw [t6] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc; obtain ⟨h1, h2⟩ := ite_one_iff.mp hlc
    have hkm := kontCheck_mulL B (fieldM d 2) F g j
      (Aperture.PRA.F (lineEndsM (fieldM d 1))) (G (lineEndsM (fieldM d 1)))
      (Aperture.PRA.F (lineEndsM (fieldM d 2))) (G (lineEndsM (fieldM d 2))) C
      h2 (StockPairRaw.pair_eta _).symm hg hgt hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd,
      pendingLinesM_app, kontPriceM_mulL, kontDebtM_mulL]
    exact ⟨⟨hC, h1, hg, hgt, hkm.1, by rw [hkm.2, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit3_lit2 _ _ _⟩
  by_cases t7 : fieldM d 0 = lit 7
  · -- inj (quiet)
    rw [t7] at hnext_ev hc he hs hd; peel_tag at hnext_ev; peel_tag at hc; peel_tag at he; peel_tag at hs; peel_tag at hd
    rw [hc] at hlc; simp only [ite_one_iff] at hlc
    obtain ⟨h3, he3⟩ := hlc
    have hki := kontCheck_inj B j (fieldM d 1) (fieldM d 2) C hj (by rw [hjt, he])
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hs, hd, kontPriceM_inj, kontDebtM_inj]
    exact ⟨⟨hC, h3, hg, hgt, hki.1, by rw [hki.2, he3]⟩, rfl, fun _ => lt_add_lit2_S _ _⟩
  by_cases t8 : fieldM d 0 = lit 8
  · rw [t8] at hnext_ev hs hd; peel_tag at hnext_ev; peel_tag at hs; peel_tag at hd
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hs, pendingLinesM_Z, hd]
    exact ⟨⟨hC, by rw [lineCheckM_rec, t8]; peel_tag, hj, hjt⟩, rfl, fun _ => lt_add_O _⟩
  by_cases t9 : fieldM d 0 = lit 9
  · rw [t9] at hnext_ev hs hd; peel_tag at hnext_ev; peel_tag at hs; peel_tag at hd
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hs, pendingLinesM_Z, hd]
    exact ⟨⟨hC, by rw [lineCheckM_rec, t9]; peel_tag, hj, hjt⟩, rfl, fun _ => lt_add_O _⟩
  by_cases t10 : fieldM d 0 = lit 10
  · rw [t10] at hnext_ev hs hd; peel_tag at hnext_ev; peel_tag at hs; peel_tag at hd
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hs, pendingLinesM_Z, hd]
    exact ⟨⟨hC, by rw [lineCheckM_rec, t10]; peel_tag, hj, hjt⟩, rfl, fun _ => lt_add_O _⟩
  by_cases t11 : fieldM d 0 = lit 11
  · rw [t11] at hnext_ev hs hd; peel_tag at hnext_ev; peel_tag at hs; peel_tag at hd
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hs, pendingLinesM_Z, hd]
    exact ⟨⟨hC, by rw [lineCheckM_rec, t11]; peel_tag, hj, hjt⟩, rfl, fun _ => lt_add_O _⟩
  rw [ite_eq_right t0, ite_eq_right t1, ite_eq_right t2, ite_eq_right t3, ite_eq_right t4,
    ite_eq_right t5, ite_eq_right t6, ite_eq_right t7, ite_eq_right t8, ite_eq_right t9,
    ite_eq_right t10, ite_eq_right t11] at hc
  rw [hc] at hlc; exact False.elim (zeroNeOne hlc)

/-! ### `retLine` transition (all 11 `Kont` cases: `use` paid, `refute` absurd, 9 quiet) -/

private theorem retLine_step {C cmd : M}
    (hC : badRoofM C = O)
    (hlc : lineCheckM (fieldM cmd 1) C = O)
    (hj : kontOkM B (fieldM cmd 2) C = O)
    (hjt : kontTyM B (fieldM cmd 2) C = lineEndsM (fieldM cmd 1)) :
    let j := fieldM cmd 2
    let ch : M := if fieldM j 0 = lit 0 then O else Z
    let st' := at2 (retLineNextPR B) C cmd
    at1 (walletOkPR B) st' = O ∧
    withdrawM ch (billApplyM (kontPriceM B j) valUnitM) = S (at1 (walletPricePR B) st') ∧
    (ch = Z → at1 walletDebtPR st' <ₚ kontDebtM j) := by
  intro j ch st'
  let d := fieldM cmd 1
  change lineCheckM d C = O at hlc
  change kontOkM B j C = O at hj
  change kontTyM B j C = lineEndsM d at hjt
  have hjnz : j ≠ Z := fun ez => by rw [ez, kontOkM_Z] at hj; exact zeroNeOne hj
  have hnext_ev : st' =
      let j1 := fieldM j 1; let j2 := fieldM j 2; let j3 := fieldM j 3; let j4 := fieldM j 4
      let ty4 := kontTyM B j1 C
      pairN C
        (if fieldM j 0 = lit 0 then cmdPlayM (cLineM d) j1 Z
        else if fieldM j 0 = lit 2 then cmdRetLineM (lnSymM d) j1
        else if fieldM j 0 = lit 3 then cmdRetLineM (lnSuccM d) j1
        else if fieldM j 0 = lit 4 then cmdRetLineM (lnInjM (Aperture.PRA.F ty4) (G ty4) d) j1
        else if fieldM j 0 = lit 5 then cmdArithM j1 j2 j3 (kTransRM d j4)
        else if fieldM j 0 = lit 6 then cmdRetLineM (lnTransM j1 d) j2
        else if fieldM j 0 = lit 7 then cmdArithM j1 j2 j3 (kAddRM d j4)
        else if fieldM j 0 = lit 8 then cmdRetLineM (lnAddM j1 d) j2
        else if fieldM j 0 = lit 9 then cmdArithM j1 j2 j3 (kMulRM d j4)
        else cmdRetLineM (lnMulM j1 d) j2) := by
    show at2 (retLineNextPR B) C cmd = _
    unfold at2 retLineNextPR
    have hp0 : push C (push cmd Fin.elim0) 0 = C := rfl
    have hp1 : push C (push cmd Fin.elim0) 1 = cmd := rfl
    simp only [pairE, pMatchIte, pNode4E, pNode3E, pNode2E, pNode1E, twoE, oneE, fieldE,
      Equations.proj, Equations.zero, hp0, hp1, fE, gE]
    rfl
  have hk := kontCheck_unfold B hjnz C
  have hp := kontPriceM_unfold B hjnz
  have hd := kontDebtM_unfold j
  dsimp only at hnext_ev hk hp hd
  have hok_eq : kontOkM B j C = Aperture.PRA.F (G (G (at2 (checkInfoPR B) j C))) := by
    unfold kontOkM kontOkPR at2; rw [oneE, oneE, oneE, fE, gE, gE]
  have hty_eq : kontTyM B j C = G (G (G (at2 (checkInfoPR B) j C))) := by
    unfold kontTyM kontTyPR at2; rw [oneE, oneE, oneE, gE, gE, gE]
  by_cases t0 : fieldM j 0 = lit 0
  · -- kUse (paid 1)
    rw [ite_eq_left t0] at hnext_ev hk hp
    have hch : ch = O := ite_eq_left t0
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj; obtain ⟨hq_ok, hq_neg, hq_eq⟩ := hj
    have hln := cellCheck_line B d C hlc
    rw [hch, hnext_ev, walletOk_play, walletPrice_play, hp, debit_retLine_use, cellPriceM_line]
    refine ⟨⟨hC, hln.1, hq_ok, ?_, hq_neg, ?_⟩, rfl, fun ez => False.elim (oneNeZero ez)⟩
    · rw [hln.2, fieldM_sPos]
    · rw [hln.2, fieldM_sPos, ← hjt, fstPair, sndPair, ← hq_eq]; exact zigOk_nil rootBetaPR _
  rw [ite_eq_right t0] at hnext_ev hk hp hd
  have hch : ch = Z := ite_eq_right t0
  rw [hch, withdrawM_Z]
  by_cases t1 : fieldM j 0 = lit 1
  · -- kRefute: impossible by noImpossibleM!
    exfalso
    rw [ite_eq_left t1] at hk; rw [hty_eq, hk, sndPair] at hjt
    exact noImpossibleM hC hlc hjt.symm
  rw [ite_eq_right t1] at hk hp hd
  by_cases t2 : fieldM j 0 = lit 2
  · -- kSym (quiet)
    rw [ite_eq_left t2] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    have hls := lineCheck_sym d C hlc
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hls.1, hj, by
      rw [hls.2, ← hjt, fstPair, sndPair, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t2] at hnext_ev hk hp hd
  by_cases t3 : fieldM j 0 = lit 3
  · -- kSucc (quiet)
    rw [ite_eq_left t3] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj; obtain ⟨ht_ok, hl_s, hr_s⟩ := hj
    have hls := lineCheck_succ d C hlc
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hls.1, ht_ok, by
      rw [hls.2, ← hjt, fstPair, sndPair, ← hl_s, ← hr_s, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t3] at hnext_ev hk hp hd
  by_cases t4 : fieldM j 0 = lit 4
  · -- kInj (quiet)
    rw [ite_eq_left t4] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    have hli := lineCheck_inj (Aperture.PRA.F (kontTyM B (fieldM j 1) C))
      (G (kontTyM B (fieldM j 1) C)) d C hlc hjt.symm
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hli.1, hj, by rw [hli.2, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t4] at hnext_ev hk hp hd
  by_cases t5 : fieldM j 0 = lit 5
  · -- kTransL (quiet)
    rw [ite_eq_left t5] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj; obtain ⟨hd2, hg3, hgt3, ht4, hmid⟩ := hj
    have htr := kontCheck_transR B d (fieldM j 4)
      (Aperture.PRA.F (kontTyM B (fieldM j 4) C)) (Aperture.PRA.F (lineEndsM (fieldM j 1)))
      (G (kontTyM B (fieldM j 4) C)) C hlc hjt.symm ht4 (StockPairRaw.pair_eta _).symm
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hp, hd, kontPriceM_transR, kontDebtM_transR]
    exact ⟨⟨hC, hd2, hg3, hgt3, htr.1, by rw [htr.2, ← hmid, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit2_S_right _ _⟩
  rw [ite_eq_right t5] at hnext_ev hk hp hd
  by_cases t6 : fieldM j 0 = lit 6
  · -- kTransR (quiet)
    rw [ite_eq_left t6] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj; obtain ⟨hd1, ht2, hfl⟩ := hj
    have hlt := lineCheck_trans (fieldM j 1) d C hd1 hlc (by rw [← hjt, fstPair])
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hlt.1, ht2, by rw [hlt.2, hfl, ← hjt, sndPair, StockPairRaw.pair_eta]⟩, rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t6] at hnext_ev hk hp hd
  by_cases t7 : fieldM j 0 = lit 7
  · -- kAddL (quiet)
    rw [ite_eq_left t7] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj
    obtain ⟨hd2, hg3, hgt3, ht4, hl_a, hr_a, hl2, hr2⟩ := hj
    let l := Aperture.PRA.F (kontTyM B (fieldM j 4) C)
    let r := G (kontTyM B (fieldM j 4) C)
    have htt : kontTyM B (fieldM j 4) C = pairN (eAddM (fieldM l 1) (fieldM l 2)) (eAddM (fieldM r 1) (fieldM r 2)) := by
      rw [← hl_a, ← hr_a, StockPairRaw.pair_eta]
    have har := kontCheck_addR B d (fieldM j 4) (fieldM l 1) (fieldM r 1) (fieldM l 2) (fieldM r 2) C
      hlc hjt.symm ht4 htt
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hp, hd, kontPriceM_addR, kontDebtM_addR]
    exact ⟨⟨hC, hd2, hg3, hgt3, har.1, by rw [har.2, hl2, hr2, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit2_S_right _ _⟩
  rw [ite_eq_right t7] at hnext_ev hk hp hd
  by_cases t8 : fieldM j 0 = lit 8
  · -- kAddR (quiet)
    rw [ite_eq_left t8] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj
    obtain ⟨hd1, ht2, hl_a, hr_a, hl1, hr1⟩ := hj
    have hla := lineCheck_add (fieldM j 1) d C hd1 hlc
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hla.1, ht2, by
      rw [hla.2, ← hl1, ← hr1, ← hjt, fstPair, sndPair, ← hl_a, ← hr_a, StockPairRaw.pair_eta]⟩,
      rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t8] at hnext_ev hk hp hd
  by_cases t9 : fieldM j 0 = lit 9
  · -- kMulL (quiet)
    rw [ite_eq_left t9] at hnext_ev hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj
    obtain ⟨hd2, hg3, hgt3, ht4, hl_m, hr_m, hl2, hr2⟩ := hj
    let l := Aperture.PRA.F (kontTyM B (fieldM j 4) C)
    let r := G (kontTyM B (fieldM j 4) C)
    have htt : kontTyM B (fieldM j 4) C = pairN (eMulM (fieldM l 1) (fieldM l 2)) (eMulM (fieldM r 1) (fieldM r 2)) := by
      rw [← hl_m, ← hr_m, StockPairRaw.pair_eta]
    have hmr := kontCheck_mulR B d (fieldM j 4) (fieldM l 1) (fieldM r 1) (fieldM l 2) (fieldM r 2) C
      hlc hjt.symm ht4 htt
    rw [hnext_ev, walletOk_arith, walletPrice_arith, walletDebt_arith, hp, hd, kontPriceM_mulR, kontDebtM_mulR]
    exact ⟨⟨hC, hd2, hg3, hgt3, hmr.1, by rw [hmr.2, hl2, hr2, StockPairRaw.pair_eta]⟩, rfl,
      fun _ => lt_add_lit2_S_right _ _⟩
  rw [ite_eq_right t9] at hnext_ev hk hp hd
  by_cases t10 : fieldM j 0 = lit 10
  · -- kMulR (quiet)
    rw [ite_eq_left t10] at hk hp hd
    rw [hok_eq, hk, fstPair] at hj; rw [hty_eq, hk, sndPair] at hjt
    simp only [ite_one_iff] at hj
    obtain ⟨hd1, ht2, hl_m, hr_m, hl1, hr1⟩ := hj
    have hlm := lineCheck_mul (fieldM j 1) d C hd1 hlc
    rw [hnext_ev, walletOk_retLine, walletPrice_retLine, walletDebt_retLine, hp, hd]
    exact ⟨⟨hC, hlm.1, ht2, by
      rw [hlm.2, ← hl1, ← hr1, ← hjt, fstPair, sndPair, ← hl_m, ← hr_m, StockPairRaw.pair_eta]⟩,
      rfl, fun _ => lt_S_self _⟩
  rw [ite_eq_right t10] at hk
  rw [hok_eq, hk, fstPair] at hj; exact False.elim (zeroNeOne hj)

/-! ### Main runtime assembly: `CodeBackend.Laws M → (runtimeWallet B).Local M` -/

private theorem runtime_step_all (hB : B.Laws M) (st : M)
    (hok : at1 (walletOkPR B) st = O) :
    at1 (walletOkPR B) (at1 (walletNextPR B) st) = O ∧
    withdrawM (at1 walletChargePR st) (at1 (walletPricePR B) st) =
      S (at1 (walletPricePR B) (at1 (walletNextPR B) st)) ∧
    (at1 walletChargePR st = Z →
      at1 walletDebtPR (at1 (walletNextPR B) st) <ₚ at1 walletDebtPR st) := by
  let C := Aperture.PRA.F st
  let cmd := G st
  have hok_ev : at1 (walletOkPR B) st =
      if badRoofM C = O ∧
        (if fieldM cmd 0 = lit 0 then
          if at2 B.codeOk (fieldM cmd 2) (fieldM cmd 1) = O ∧
            (if envOkM B (fieldM cmd 3) C = O ∧
              (if envTyM B (fieldM cmd 3) C = fieldM cmd 1 then (O : M) else Z) = O then (O : M) else Z) = O
          then (O : M) else Z
        else if fieldM cmd 0 = lit 1 then
          let tp := cellTyM B (fieldM cmd 1) C; let tq := cellTyM B (fieldM cmd 2) C
          if cellOkM B (fieldM cmd 1) C = O ∧
            (if cellOkM B (fieldM cmd 2) C = O ∧
              (if (if tp = sPosM (fieldM tp 1) then (O : M) else Z) = O ∧
                (if (if tq = sNegM (fieldM tq 1) then (O : M) else Z) = O ∧
                  (if zigEndM rootBetaPR (fieldM cmd 3) (fieldM tp 1) = pairN O (fieldM tq 1) then (O : M) else Z) = O
                then (O : M) else Z) = O
              then (O : M) else Z) = O
            then (O : M) else Z) = O
          then (O : M) else Z
        else if fieldM cmd 0 = lit 2 then
          if lineCheckM (fieldM cmd 1) (fieldM cmd 2) = O ∧
            (if envOkM B (fieldM cmd 3) C = O ∧
              (if (if envTyM B (fieldM cmd 3) C = fieldM cmd 2 then (O : M) else Z) = O ∧
                (if kontOkM B (fieldM cmd 4) C = O ∧
                  (if kontTyM B (fieldM cmd 4) C = lineEndsM (fieldM cmd 1) then (O : M) else Z) = O
                then (O : M) else Z) = O
              then (O : M) else Z) = O
            then (O : M) else Z) = O
          then (O : M) else Z
        else if fieldM cmd 0 = lit 3 then
          if lineCheckM (fieldM cmd 1) C = O ∧
            (if kontOkM B (fieldM cmd 2) C = O ∧
              (if kontTyM B (fieldM cmd 2) C = lineEndsM (fieldM cmd 1) then (O : M) else Z) = O
            then (O : M) else Z) = O
          then (O : M) else Z
        else Z) = O
      then O else Z := by
    unfold at1 walletOkPR
    have hp0 : push st Fin.elim0 0 = st := rfl
    simp only [pAndE, pMatchIte, pEqE, pNode1E, pairE, twoE, oneE, fieldE, incE, Equations.proj,
      Equations.zero, hp0, fE, gE, zigEndM_exact]; rfl
  have hpr_ev : at1 (walletPricePR B) st =
      if fieldM cmd 0 = lit 0 then at2 fillPR (at1 B.codePlan (fieldM cmd 2)) (envPriceM B (fieldM cmd 3))
      else if fieldM cmd 0 = lit 1 then billApplyM (cellPriceM B (fieldM cmd 1)) (cellPriceM B (fieldM cmd 2))
      else if fieldM cmd 0 = lit 2 then
        billApplyM (pendingLinesM (envPriceM B (fieldM cmd 3)) (kontPriceM B (fieldM cmd 4))
          (lineSlotsM (fieldM cmd 1) (fieldM cmd 2))) valUnitM
      else if fieldM cmd 0 = lit 3 then billApplyM (kontPriceM B (fieldM cmd 2)) valUnitM
      else Z := by
    unfold at1 walletPricePR
    have hp0 : push st Fin.elim0 0 = st := rfl
    simp only [pMatchIte, pNode2E, threeE, twoE, oneE, fieldE, Equations.proj, Equations.zero,
      hp0, gE, pendingLinesPR_eval]; rfl
  have hdb_ev : at1 walletDebtPR st =
      if fieldM cmd 0 = lit 2 then lineDebtM (fieldM cmd 1) ⊕ₚ kontDebtM (fieldM cmd 4)
      else if fieldM cmd 0 = lit 3 then kontDebtM (fieldM cmd 2)
      else Z := by
    unfold at1 walletDebtPR
    have hp0 : push st Fin.elim0 0 = st := rfl
    simp only [pMatchIte, addE, oneE, fieldE, Equations.proj, Equations.zero, hp0, gE]; rfl
  have hch_ev : at1 walletChargePR st =
      if fieldM cmd 0 = lit 0 then O
      else if fieldM cmd 0 = lit 1 then at1 playChargePR cmd
      else if fieldM cmd 0 = lit 2 then (if fieldM (fieldM cmd 1) 0 = lit 0 then O else Z)
      else if fieldM cmd 0 = lit 3 then (if fieldM (fieldM cmd 2) 0 = lit 0 then O else Z)
      else Z := by
    unfold at1 walletChargePR
    have hp0 : push st Fin.elim0 0 = st := rfl
    simp only [pMatchIte, oneE, fieldE, incE, Equations.proj, Equations.zero, hp0, gE]; rfl
  have hnx_ev : at1 (walletNextPR B) st =
      if fieldM cmd 0 = lit 0 then at2 (execNextPR B) C cmd
      else if fieldM cmd 0 = lit 1 then at2 (playNextPR B) C cmd
      else if fieldM cmd 0 = lit 2 then at2 arithNextPR C cmd
      else if fieldM cmd 0 = lit 3 then at2 (retLineNextPR B) C cmd
      else Z := by
    unfold at1 walletNextPR
    have hp0 : push st Fin.elim0 0 = st := rfl
    simp only [pMatchIte, twoE, oneE, Equations.proj, Equations.zero, hp0, fE, gE]; rfl
  rw [hok_ev] at hok
  obtain ⟨hC, hbody⟩ := ite_one_iff.mp hok
  by_cases c0 : fieldM cmd 0 = lit 0
  · rw [c0] at hbody hpr_ev hch_ev hnx_ev; peel_tag at hbody; peel_tag at hpr_ev; peel_tag at hch_ev; peel_tag at hnx_ev
    simp only [ite_one_iff] at hbody; obtain ⟨hc, hg, hgt⟩ := hbody
    obtain ⟨r1, r2⟩ := exec_step B hB c0 hC hc hg hgt
    rw [hpr_ev, hch_ev, hnx_ev]
    exact ⟨r1, r2, fun ez => False.elim (oneNeZero ez)⟩
  by_cases c1 : fieldM cmd 0 = lit 1
  · rw [c1] at hbody hpr_ev hch_ev hnx_ev; peel_tag at hbody; peel_tag at hpr_ev; peel_tag at hch_ev; peel_tag at hnx_ev
    simp only [ite_one_iff] at hbody; obtain ⟨hp, hq, hpos, hneg, hz⟩ := hbody
    obtain ⟨hch_nz, r1, r2⟩ := play_step B hB hC hp hq hpos hneg hz
    rw [hpr_ev, hch_ev, hnx_ev]
    exact ⟨r1, r2, fun ez => False.elim (hch_nz ez)⟩
  by_cases c2 : fieldM cmd 0 = lit 2
  · rw [c2] at hbody hpr_ev hdb_ev hch_ev hnx_ev; peel_tag at hbody; peel_tag at hpr_ev; peel_tag at hdb_ev; peel_tag at hch_ev; peel_tag at hnx_ev
    simp only [ite_one_iff] at hbody; obtain ⟨hlc, hg, hgt, hj, hjt⟩ := hbody
    obtain ⟨r1, r2, r3⟩ := arith_step B hC hlc hg hgt hj hjt
    rw [hpr_ev, hdb_ev, hch_ev, hnx_ev]
    exact ⟨r1, r2, r3⟩
  by_cases c3 : fieldM cmd 0 = lit 3
  · rw [c3] at hbody hpr_ev hdb_ev hch_ev hnx_ev; peel_tag at hbody; peel_tag at hpr_ev; peel_tag at hdb_ev; peel_tag at hch_ev; peel_tag at hnx_ev
    simp only [ite_one_iff] at hbody; obtain ⟨hlc, hj, hjt⟩ := hbody
    obtain ⟨r1, r2, r3⟩ := retLine_step B hC hlc hj hjt
    rw [hpr_ev, hdb_ev, hch_ev, hnx_ev]
    exact ⟨r1, r2, r3⟩
  rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3] at hbody
  exact False.elim (zeroNeOne hbody)

/-- Any `CodeBackend` satisfying `B.Laws M` produces a valid coded Stock wallet in `M`. -/
theorem runtimeWallet_local (hB : B.Laws M) : (runtimeWallet B).Local M where
  initOk := runtime_initOk B hB
  initPrice := runtime_initPrice B hB
  stepOk := fun c hok => (runtime_step_all B hB c hok).1
  stepWithdraw := fun c hok => (runtime_step_all B hB c hok).2.1
  quietDebt := fun c hok hz => (runtime_step_all B hB c hok).2.2 hz

/-- Arbitrary-PRA-model descent theorem conditional only on the static `CodeBackend.Laws M`. -/
theorem runtime_descent_M (hB : B.Laws M) (p n : M) (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p (S n)) (at2 certifiedPR p n) = O :=
  (runtimeWallet_local B hB).descent_M p n ok

/-- Arbitrary-PRA-model two-index order embedding conditional only on `CodeBackend.Laws M`. -/
theorem runtime_order_M (hB : B.Laws M) (p i j : M) (ok : at1 provesPR p = O) :
    at2 lessPR (at2 certifiedPR p j) (at2 certifiedPR p i) = O ↔ i <ₚ j :=
  (runtimeWallet_local B hB).order_M p i j ok

end RuntimeProof

/-- Object-PRA derivation of the literal target descent formula from a universal static
    `CodeBackend.Laws` proof (zero extra object-level axioms). -/
theorem runtime_derives (B : CodeBackend)
    (hB : ∀ (M : Type) [Ops M] [Model M], B.Laws M) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix :=
  StockSponsor.PRA.Object.descent_byModels (runtimeWallet B) (fun M _ _ => runtimeWallet_local B (hB M))

/-- Object-PRA derivation of the full two-index reverse order embedding from a universal
    static `CodeBackend.Laws` proof. -/
theorem runtime_order_derives (B : CodeBackend)
    (hB : ∀ (M : Type) [Ops M] [Model M], B.Laws M) :
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  StockSponsor.PRA.Object.order_byModels (runtimeWallet B) (fun M _ _ => runtimeWallet_local B (hB M))

#print axioms runtime_initOk
#print axioms runtime_initPrice
#print axioms runtimeWallet_local
#print axioms runtime_descent_M
#print axioms runtime_order_M
#print axioms runtime_derives
#print axioms runtime_order_derives

end StockSponsor.PRA


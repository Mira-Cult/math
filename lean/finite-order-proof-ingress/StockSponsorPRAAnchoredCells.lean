import StockSponsorPRAAnchorBridge
import StockSponsorPRAPendingLineTables
import StockSponsorPRAAnchoredArithNext
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored.Run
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
/-- Exact arbitrary-PRA-model laws required of a `CodeBackend`. -/
structure Laws (M : Type) [Ops M] [Model M] (B : CodeBackend) : Prop where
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
      i <ₚ at1 lenPR F ∧ at2 checkPR d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (slotsM d F) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      at2 checkPR d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (slotsM d F) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 B.codeOk c' F = O ∧ p = planReserveM (at1 B.codePlan c'))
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
      (matchTag w 5 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two slotsPR f1 f2))
      (matchTag w 6 (kp f2)
      (matchTag w 7 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two slotsPR f1 f2))
      (matchTag w 8 (kp f2)
      (matchTag w 9 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two slotsPR f1 f2))
      (matchTag w 10 (kp f2) .zero))))))))))
  pair cVal (pair eVal kVal)

def priceInfoPR : PR 1 := appendPR (priceInfoStepPR B)
def cellPricePR : PR 1 := one Aperture.Code.first (priceInfoPR B)
def envPricePR : PR 1 := one Aperture.Code.first (one Aperture.Code.second (priceInfoPR B))
def kontPricePR : PR 1 := one Aperture.Code.second (one Aperture.Code.second (priceInfoPR B))

def cellPriceM (w : M) : M := at1 (cellPricePR B) w
def envPriceM (w : M) : M := at1 (envPricePR B) w
def kontPriceM (w : M) : M := at1 (kontPricePR B) w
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
         let ok := pAnd (two checkPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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
         let ok := pAnd (two checkPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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
         let ok := pAnd (two checkPR f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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

theorem same_price (B : CodeBackend) :
    priceInfoPR B = PendingLine.anchoredPrice B := rfl
theorem same_check (B : CodeBackend) :
    checkInfoPR B = PendingLine.anchoredCheck B := rfl
#print axioms same_price
#print axioms same_check

end StockSponsor.PRA.Anchored.Run

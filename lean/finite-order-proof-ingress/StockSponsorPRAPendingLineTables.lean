import StockSponsorPRARuntime
import StockSponsorPRAAnchoredLine

/-! Parameterization of the pending arithmetic components of the
existing d4 proof-word tables. Completed proof values still use the
same ordinary ambient membership check. Draft. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.PendingLine
open Aperture.Bridge (PR)
open Aperture.Code (one two pair chooseZero hd tl inc)
open Aperture.PRA
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawPlug (plugPR)
open StockIndexedUnifiedPRTable (priorPR appendPR)
open StockIndexedUnifiedPRTableAt (appendAt)

def priceStep (B : CodeBackend) (scheduledSlots : PR 2) : PR 2 :=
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
      (matchTag w 5 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two scheduledSlots f1 f2))
      (matchTag w 6 (kp f2)
      (matchTag w 7 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two scheduledSlots f1 f2))
      (matchTag w 8 (kp f2)
      (matchTag w 9 (StockIndexedUnifiedPRTableAt.three pendingLinesPR (ep f3) (kp f4) (two scheduledSlots f1 f2))
      (matchTag w 10 (kp f2) .zero))))))))))
  pair cVal (pair eVal kVal)

def checkStep (B : CodeBackend) (scheduledCheck : PR 2) : PR 3 :=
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
         let ok := pAnd (two scheduledCheck f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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
         let ok := pAnd (two scheduledCheck f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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
         let ok := pAnd (two scheduledCheck f1 f2) (pAnd (eOk f3) (pAnd (pEq (eTy f3) f2)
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


theorem legacyPrice (B : CodeBackend) :
    priceStep B lineSlotsPR = priceInfoStepPR B := rfl
theorem legacyCheck (B : CodeBackend) :
    checkStep B lineCheckPR = checkInfoStepPR B := rfl

def priceInfo (B : CodeBackend) (slots : PR 2) : PR 1 :=
  appendPR (priceStep B slots)
def cellPrice (B : CodeBackend) (slots : PR 2) : PR 1 :=
  one Aperture.Code.first (priceInfo B slots)
def envPrice (B : CodeBackend) (slots : PR 2) : PR 1 :=
  one Aperture.Code.first (one Aperture.Code.second (priceInfo B slots))
def kontPrice (B : CodeBackend) (slots : PR 2) : PR 1 :=
  one Aperture.Code.second (one Aperture.Code.second (priceInfo B slots))

def checkInfo (B : CodeBackend) (pending : PR 2) : PR 2 := appendAt (checkStep B pending)
def cellOk (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.first (one Aperture.Code.first (checkInfo B pending))
def cellTy (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.second (one Aperture.Code.first (checkInfo B pending))
def envOk (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.first (one Aperture.Code.first (one Aperture.Code.second (checkInfo B pending)))
def envTy (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.second (one Aperture.Code.first (one Aperture.Code.second (checkInfo B pending)))
def kontOk (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.first (one Aperture.Code.second (one Aperture.Code.second (checkInfo B pending)))
def kontTy (B : CodeBackend) (pending : PR 2) :=
  one Aperture.Code.second (one Aperture.Code.second (one Aperture.Code.second (checkInfo B pending)))

def anchoredPrice (B : CodeBackend) := priceInfo B Anchored.slotsPR
def anchoredCheck (B : CodeBackend) := checkInfo B Anchored.checkPR

end StockSponsor.PRA.PendingLine
#print axioms StockSponsor.PRA.PendingLine.legacyPrice
#print axioms StockSponsor.PRA.PendingLine.legacyCheck


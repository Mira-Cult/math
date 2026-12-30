import FiniteOrderCollapsing.Numeric.LazyShadowNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant

def positionCode (p : Position) : Nat := node 0 [prefixCode p.1,receiptCode p.2]
def posPR {k : Nat} (p r : PR k) := mkPR 0 [p,r]
def slotAt {k : Nat} (p : PR k) (i : Nat) := slotPR p (numPR i) zeroReceiptPR

def markerEvalPR : PR 1 :=
  let e := field 1 (.proj 0 : PR 1)
  let p := field 3 (.proj 0 : PR 1)
  posPR (eqIf (field 0 e) (numPR 2) (slotAt p 5) p) zeroReceiptPR

def markerCallPR : PR 1 :=
  let f := field 1 (.proj 0 : PR 1)
  let x := field 2 (.proj 0 : PR 1)
  let p := field 3 (.proj 0 : PR 1)
  let r := field 4 (.proj 0 : PR 1)
  let o := three openPR f (one majorPR x) r
  let f' := field 1 o
  let r' := field 3 o
  let p' := two appendPR p (field 4 o)
  let n := field 1 f'
  dispatch (field 0 f') 0 [
    posPR p' r',
    posPR (slotPR p' (numPR 1) r') zeroReceiptPR,
    posPR (slotPR p' (inc (add n n)) r') zeroReceiptPR]

def markerRetPR : PR 1 :=
  let k := field 2 (.proj 0 : PR 1)
  let total := field 1 k
  let j := field 2 k
  let rem := sub total j
  posPR (dispatch (field 0 k) 0 [
    slotAt .zero 0,slotAt (field 3 k) 3,slotAt (field 2 k) 1,
    slotPR (field 4 k) (add rem rem) (field 5 k)]) zeroReceiptPR

def markerPR : PR 1 := dispatch (field 0 (.proj 0)) 0 [markerEvalPR,markerCallPR,markerRetPR]

theorem markerDispatch (s : Shadow) :
    unary markerPR (shadowCode s) =
    unary (match s with | .eval .. => markerEvalPR | .call .. => markerCallPR | .ret .. => markerRetPR) (shadowCode s) := by
  cases s <;> simp [unary,markerPR,dispatchRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack]

theorem slotZeroTest (p : Prefix) (i : Nat) :
    test appendPR (prefixCode p) (pack [pack [0,i,pack [0,0,0]]]) = prefixCode (slot p i emptyReceipt) :=
  slotZeroEval p i

theorem appendPrefixTest (p q : Prefix) : test appendPR (prefixCode p) (prefixCode q) = prefixCode (p++q) :=
  appendPrefixEval p q

theorem slotRawTest (p : Prefix) (i : Nat) (r : Receipt) :
    test appendPR (prefixCode p) (pack [pack [0,i,pack [0,r.left,r.right]]]) = prefixCode (slot p i r) :=
  slotRawFields p i r

theorem markerEvalParity (e : Aperture.Pure.S) (env : EnvW) (p : Prefix) (post : List Finish) (k : K) :
    unary markerEvalPR (shadowCode (.eval e env p post k)) = positionCode (marker (.eval e env p post k)) := by
  cases e <;> simp [unary,markerEvalPR,posPR,runEq,numPRRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,
    StructuralMajorant.emit,exprCode,slotAt,slotPR,zeroReceiptPR,mkPRRun,runTwo,packPRRun,slotZeroTest,positionCode,marker,receiptCode,emptyReceipt]

set_option linter.unusedSimpArgs false in
theorem markerCallParity (f x : Witness) (p : Prefix) (r : Receipt) (post : List Finish) (k : K) :
    unary markerCallPR (shadowCode (.call f x p r post k)) =
      positionCode (marker (.call f x p r post k)) := by
  generalize eq : openCall f x.major r = o
  have hopen := openPRParity f x.major r
  rw [eq] at hopen
  have hopen' : openPR.eval (cons (witnessCode f) (cons (valueCode x.major) (cons (pack [0,r.left,r.right]) Fin.elim0))) =
      pack [0,witnessCode o.fn,valueCode x.major,receiptCode o.receipt,prefixCode o.suffix,pack (o.returns.map joinReturnCode)] := by
    simpa [receiptCode,openCode,node] using hopen
  cases hh : o.fn with
  | joined h i steps child => exact False.elim (openCallNonjoin f x.major r _ _ _ _ (eq ▸ hh))
  | num i | clos b env | iter i fw =>
    simp [unary,markerCallPR,dispatchRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,
      runThree,runOne,majorEval,hopen',hh,witnessCode,runTwo,appendPrefixTest,posPR,mkPRRun,runInc,runAdd,
      zeroReceiptPR,slotPR,packPRRun,numPRRun,slotRawTest,positionCode,marker,eq,receiptCode,emptyReceipt]
    <;> rw [show i+i+1=2*i+1 by omega]

set_option linter.unusedSimpArgs false in
theorem markerRetParity (a : Answer) (k : K) (hkd : k≠.done) :
    unary markerRetPR (shadowCode (.ret a k)) = positionCode (marker (.ret a k)) := by
  cases k with
  | done => contradiction
  | arg _ _ _ _ _ | fn _ _ _ _ =>
    simp [unary,markerRetPR,posPR,dispatchRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,
      kCode,mkPRRun,zeroReceiptPR,slotAt,slotPR,runTwo,packPRRun,numPRRun,slotZeroTest,
      positionCode,marker,receiptCode,emptyReceipt]
  | more n j f p r post k =>
    simp [unary,markerRetPR,posPR,dispatchRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,
      kCode,mkPRRun,zeroReceiptPR,slotAt,slotPR,runTwo,packPRRun,numPRRun,runSub,runAdd,
      positionCode,marker,receiptCode,emptyReceipt]
    rw [show n-j+(n-j)=2*(n-j) by omega,slotRawTest]

def finalPosition : Position := (slot [] 0,emptyReceipt)

def markerWithStopPR : PR 2 :=
  let s : PR 2 := .proj 0
  let stop : PR 2 := .proj 1
  let code := one markerPR s
  eqIf (field 0 s) (numPR 2)
    (eqIf (field 0 (field 2 s)) (numPR 0) stop code) code

theorem markerSelect (s : Shadow) (z : Nat) :
    test markerWithStopPR (shadowCode s) z =
      match s with
      | .ret _ .done => z
      | _ => unary markerPR (shadowCode s) := by
  cases s with
  | eval _ _ _ _ _ | call _ _ _ _ _ _ =>
    simp [test,markerWithStopPR,runEq,numPRRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,runOne]
  | ret a k =>
    cases k <;> simp [test,markerWithStopPR,runEq,numPRRun,fieldAll,shadowCode,node,PR.eval,cons,unpack_pack,runOne,kCode,casesOne]

theorem markerParity (s : Shadow) :
    test markerWithStopPR (shadowCode s) (positionCode finalPosition) = positionCode (marker s) := by
  rw [markerSelect]
  cases s with
  | eval e env p post k => rw [markerDispatch]; exact markerEvalParity e env p post k
  | call f x p r post k => rw [markerDispatch]; exact markerCallParity f x p r post k
  | ret a k =>
    cases k with
    | done => exact congrArg positionCode (show finalPosition = marker (.ret a .done) from rfl)
    | arg _ _ _ _ _ | fn _ _ _ _ | more _ _ _ _ _ _ _ =>
      rw [markerDispatch]
      exact markerRetParity _ _ (by intro h; contradiction)

def tagPR : PR 1 := field 1 (.proj 0)
def tagsPR : PR 1 := one (mapAllPR tagPR) (field 1 (.proj 0))

theorem tagsPRParity (p : Position) :
    unary tagsPR (positionCode p) = pack (pathTags p.1) := by
  unfold unary tagsPR
  rw [runOne]
  have h := fieldAll 1 (.proj 0 : PR 1) (cons (positionCode p) Fin.elim0)
  simp [positionCode,node,PR.eval,cons,unpack_pack] at h
  change (field 1 (PR.proj 0 : PR 1)).eval (cons (positionCode p) Fin.elim0) = prefixCode p.1 at h
  rw [h]
  unfold prefixCode pathTags
  rw [mapAllRun,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [unary,tagPR,fieldAll,node,PR.eval,cons,unpack_pack]


theorem singletonPosRun {k : Nat} (i r : PR k) (xs : Fin k → Nat) (a : Receipt)
    (hr : r.eval xs=receiptCode a) :
    (posPR (packPR [mkPR 0 [i,r]]) r).eval xs = positionCode (slot [] (i.eval xs) a,a) := by
  simp [posPR,mkPRRun,packPRRun,hr,positionCode,prefixCode,slot,node]

def finalCodePR {k : Nat} : PR k :=
  posPR (packPR [mkPR 0 [.zero,zeroReceiptPR]]) zeroReceiptPR

theorem finalCodeCorrect {k : Nat} (xs : Fin k → Nat) :
    (finalCodePR : PR k).eval xs = positionCode finalPosition := by
  exact singletonPosRun (.zero : PR k) zeroReceiptPR xs emptyReceipt
    (by simp [zeroReceiptPR,mkPRRun,receiptCode,PR.eval,emptyReceipt])

def literalMarkerPR : PR 1 := two markerWithStopPR (.proj 0) finalCodePR

theorem literalMarkerParity (s : Shadow) :
    unary literalMarkerPR (shadowCode s) = positionCode (marker s) := by
  unfold literalMarkerPR unary
  rw [runTwo,finalCodeCorrect]
  change test markerWithStopPR (shadowCode s) (positionCode finalPosition) = _
  exact markerParity s

def literalTagsPR : PR 1 := one tagsPR literalMarkerPR

theorem literalTagsParity (s : Shadow) :
  unary literalTagsPR (shadowCode s) = pack (pathTags (marker s).1) := by
  unfold literalTagsPR unary
  rw [runOne]
  have h := literalMarkerParity s
  change literalMarkerPR.eval (cons (shadowCode s) Fin.elim0)=_ at h
  rw [h,tagsPRParity]


def initialShadowPR : PR 1 :=
  inc (mkPR 0 [.proj 0,envNilPR,packPR [mkPR 0 [numPR 1,zeroReceiptPR]],.zero,mkPR 0 []])

theorem singletonPrefixRun {k : Nat} (i r : PR k) (xs : Fin k → Nat) (a : Receipt)
    (hr : r.eval xs = receiptCode a) :
    (packPR [mkPR 0 [i,r]]).eval xs = prefixCode (slot [] (i.eval xs) a) := by
  simp [mkPRRun,packPRRun,hr,prefixCode,node,slot]

theorem initialShadowParity (e : Aperture.Pure.S) :
    unary initialShadowPR (exprCode (StructuralMajorant.emit e)) = shadowOption (some (Shadow.start e)) := by
  unfold unary initialShadowPR
  rw [runInc,mkPRRun]
  simp only [List.map_cons,List.map_nil,PR.eval,cons,Fin.cases_zero]
  have hr : (zeroReceiptPR : PR 1).eval (cons (exprCode (StructuralMajorant.emit e)) Fin.elim0) = receiptCode emptyReceipt := by
    simp [zeroReceiptPR,mkPRRun,receiptCode,PR.eval,emptyReceipt]
  rw [singletonPrefixRun _ _ _ _ hr]
  simp only [numPRRun]
  change node 0 [exprCode (StructuralMajorant.emit e),_,prefixCode (slot [] 1),0,_]+1 = _
  simp [envNilPR,mkPRRun,shadowOption,Shadow.start,shadowCode,envCode,postCode,kCode]

def repliesStepPR : PR 1 :=
  let rs := one first (.proj 0)
  let s := one second (.proj 0)
  chooseZero rs (.proj 0)
    (pair (tl rs) (chooseZero s .zero (two shadowStepPR (hd rs) (one pred s))))

theorem repliesStepRun (rs : Word) (s : Option Shadow) :
    unary repliesStepPR (encode (pack rs) (shadowOption s)) =
    match rs with
    | [] => encode 0 (shadowOption s)
    | n::rest => encode (pack rest) (shadowOption (s.bind (sourceStep n))) := by
  unfold unary
  cases rs <;> cases s <;>
    simp [repliesStepPR,runChoose,runOne,runFirst,runSecond,runPair,runTwo,runTl,runHd,runPred,
      decoded,PR.eval,cons,shadowOption,shadowStepParity]

def runReplies (rs : Word) (s : Option Shadow) : Option Shadow :=
  match rs with
  | [] => s
  | n::rest => runReplies rest (s.bind (sourceStep n))

theorem repliesLoop (rs : Word) (s : Option Shadow) (fuel : Nat) (h : rs.length≤fuel) :
    loop (unary repliesStepPR) fuel (encode (pack rs) (shadowOption s)) =
      encode 0 (shadowOption (runReplies rs s)) := by
  induction rs generalizing s fuel with
  | nil => exact frozen (repliesStepRun [] s) fuel
  | cons n rs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [loopStep,repliesStepRun]
      exact ih _ _ (by simp at h; omega)

def replyPrefixPR : PR 2 :=
  let rs : PR 2 := .proj 1
  one second (two (iterate repliesStepPR) rs (pair rs (one initialShadowPR (.proj 0))))

theorem replyPrefixParity (e : Aperture.Pure.S) (rs : Word) :
    test replyPrefixPR (exprCode (StructuralMajorant.emit e)) (pack rs) =
      shadowOption (runReplies rs (some (Shadow.start e))) := by
  unfold replyPrefixPR test
  rw [runOne,runTwo,runPair,runOne]
  change unary second (Aperture.Bridge.test (iterate repliesStepPR) (pack rs)
       (encode (pack rs) (unary initialShadowPR (exprCode (StructuralMajorant.emit e))))) = _
  rw [initialShadowParity,runIterate,repliesLoop _ _ _ (lengthPackLe rs),runSecond,decoded]

theorem runRepliesNone (rs : Word) : runReplies rs none = none := by
  induction rs <;> simp_all [runReplies]

theorem replyTrace {e : Aperture.Pure.S} {s t : Shadow} {rs : Word}
    (h : Trace e s) (hs : runReplies rs (some s)=some t) : Trace e t := by
  induction rs generalizing s with
  | nil => simp [runReplies] at hs; subst t; exact h
  | cons n rs ih =>
    cases e' : sourceStep n s with
    | none =>
      simp only [runReplies,Option.bind_some,e'] at hs
      rw [runRepliesNone] at hs
      contradiction
    | some w =>
      exact ih (.step n h e') (by simpa [runReplies,e'] using hs)

#print axioms replyPrefixParity
#print axioms replyTrace
#print axioms literalMarkerParity
#print axioms literalTagsParity
#print axioms markerParity
#print axioms tagsPRParity
end FiniteTrace.LazyNumeric

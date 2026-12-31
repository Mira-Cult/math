import OrdinalAnalysisAdaptersAggregate436.HistoryAddress
import OrdinalAnalysisAdaptersAggregate436.AddressCodes
import GradedClocks.HistoryTrace
import GradedClocks.GraphMarker
import GradedClocks.Internal.ApertureGradedRecognizer
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded encoded)

/-- One pass builds the reversed chronological prefix list using the
actual Cantor-word snoc operation, rather than a bound on ordinal ranks. -/
def historyPrefixStep (s : Nat) : Nat :=
  let r := (decode s).1
  let p := (decode (decode s).2).1
  let q := (decode (decode s).2).2
  if r=0 then s else
    let u:=test Aperture.MarkerAddress.Graph.snocPR p (decode (r-1)).1
    encode (decode (r-1)).2 (encode u (encode u q+1))

def historyPrefixStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let r := one first s
  let p := one first (one second s)
  let q := one second (one second s)
  let u := two Aperture.MarkerAddress.Graph.snocPR p (hd r)
  chooseZero r s (pair (tl r) (pair u (inc (pair u q))))

theorem historyPrefixStepExact (s : Nat) : unary historyPrefixStepPR s=historyPrefixStep s := by
  unfold unary historyPrefixStepPR historyPrefixStep
  simp only [runChoose,runOne,runTwo,runFirst,runSecond,runHd,runTl,runPair,runInc,PR.eval,cons]
  rfl

theorem historyPrefixLoop (p w q : Word) (fuel : Nat) (h : w.length≤fuel) :
    loop historyPrefixStep fuel (encode (pack w) (encode (pack p) (pack q))) =
    encode 0 (encode (pack (p++w)) (pack ((prefixTail p w).reverse++q))) := by
  induction w generalizing fuel p q with
  | nil =>
    have e : historyPrefixStep (encode (pack []) (encode (pack p) (pack q))) =
      encode (pack []) (encode (pack p) (pack q)) := by simp [historyPrefixStep,decoded,pack]
    rw [frozen e]
    simp [prefixTail,pack]
  | cons a w ih =>
    cases fuel with
    | zero=>simp at h
    | succ fuel =>
      rw [loopStep]
      have e : historyPrefixStep (encode (pack (a::w)) (encode (pack p) (pack q))) =
          encode (pack w) (encode (pack (p++[a])) (pack (pack (p++[a])::q))) := by
        simp [historyPrefixStep,decoded,pack,Aperture.MarkerAddress.Graph.snocExact]
      rw [e,ih _ _ _ (by simp at h;omega)]
      simp [prefixTail,List.reverse_cons,List.append_assoc]

def reversedTracePR : PR 1 :=
  one second (one second (two (iterate historyPrefixStepPR) (.proj 0)
    (pair (.proj 0) (pair .zero (constant (pack [0]))))))

theorem reversedTraceExact (w : Word) : unary reversedTracePR (pack w)=pack (prefixTrace w).reverse := by
  unfold unary reversedTracePR
  simp only [runOne,runTwo,runSecond,runPair,runConstant,PR.eval,cons]
  change (decode (decode (test (iterate historyPrefixStepPR) (pack w) (encode (pack w) (encode 0 (pack [0]))))).2).2 = _
  rw [runIterate,show unary historyPrefixStepPR=historyPrefixStep from funext historyPrefixStepExact]
  change (decode (decode (loop historyPrefixStep (pack w) (encode (pack w) (encode (pack []) (pack [0]))))).2).2 = _
  rw [historyPrefixLoop [] w [0] (pack w) (Aperture.MarkerAddress.wordLength w)]
  simp [decoded,prefixTrace,List.reverse_cons]

def historyWrap (n : Nat) (a : Address) : Address := .left (.indexed n a)

def historyFrom (xs : Word) (a : Address) : Address := xs.foldr historyWrap a

theorem historyFromAppend (xs ys : Word) (a : Address) :
    historyFrom (xs++ys) a=historyFrom xs (historyFrom ys a) := by
  induction xs with
  | nil=>rfl
  | cons n xs ih=>simp [historyFrom,List.foldr]

theorem historyFromMarker (xs : Word) : historyFrom xs (.right .unit)=historyAddress xs := by
  induction xs with
  | nil=>rfl
  | cons n xs ih=>change historyWrap n (historyFrom xs (.right .unit))=historyAddress (n::xs);rw [ih];rfl

def historyAddressStep (s : Nat) : Nat :=
  let r := (decode s).1
  let a := (decode s).2
  if r=0 then s else encode (decode (r-1)).2 (encode 0 (encode 5 (encode (decode (r-1)).1 a)+1)+1)

def historyAddressStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let r := one first s
  let a := one second s
  chooseZero r s (pair (tl r) (inc (pair .zero (inc (pair (constant 5) (pair (hd r) a))))))

theorem historyAddressStepExact (s : Nat) : unary historyAddressStepPR s=historyAddressStep s := by
  unfold unary historyAddressStepPR historyAddressStep
  simp only [runChoose,runOne,runFirst,runSecond,runHd,runTl,runPair,runInc,runConstant,PR.eval,cons]
  rfl

theorem historyAddressLoop (xs : Word) (a : Address) (fuel : Nat) (h : xs.length≤fuel) :
    loop historyAddressStep fuel (encode (pack xs) a.code)=encode 0 (historyFrom xs.reverse a).code := by
  induction xs generalizing a fuel with
  | nil =>
    have e : historyAddressStep (encode (pack []) a.code)=encode (pack []) a.code := by simp [historyAddressStep,decoded,pack]
    rw [frozen e]
    rfl
  | cons n xs ih =>
    cases fuel with
    | zero=>simp at h
    | succ fuel =>
      rw [loopStep]
      have e : historyAddressStep (encode (pack (n::xs)) a.code)=encode (pack xs) (historyWrap n a).code := by
        simp [historyAddressStep,decoded,pack,historyWrap,Address.code]
      rw [e,ih _ _ (by simp at h;omega)]
      simp [List.reverse_cons,historyFrom]

def traceAddressCodePR : PR 1 :=
  one second (two (iterate historyAddressStepPR) (.proj 0)
    (pair (.proj 0) (constant ((Address.right .unit).code))))

theorem traceAddressCodeExact (xs : Word) :
    unary traceAddressCodePR (pack xs)= (historyAddress xs.reverse).code := by
  unfold unary traceAddressCodePR
  simp only [runOne,runTwo,runSecond,runPair,runConstant,PR.eval,cons]
  change (decode (test (iterate historyAddressStepPR) (pack xs) (encode (pack xs) ((Address.right .unit).code)))).2=_
  rw [runIterate,show unary historyAddressStepPR=historyAddressStep from funext historyAddressStepExact,
    historyAddressLoop _ _ _ (Aperture.MarkerAddress.wordLength xs),decoded,historyFromMarker]

/-- Literal PR numeric map for all legal history inputs, padding
invalid source codes by the actual published PR legality guard. -/
def fixedHistoryAddressPR (g d : Nat) : PR 1 :=
  let n : PR 1 := .proj 0
  chooseZero (Aperture.Graded.Code.legalCode g d)
    (inc (pair .zero (inc (pair (constant 5) (pair n .zero)))))
    (inc (pair (constant 1) (one traceAddressCodePR reversedTracePR)))

theorem fixedHistoryAddressPRExact (g d n : Nat) :
    unary (fixedHistoryAddressPR g d) n =
      (if valid (Aperture.Graded.cap g d true) (unpack n) then
        Address.right (historyAddress (prefixTrace (unpack n))) else Address.left (.indexed n .unit)).code := by
  unfold unary fixedHistoryAddressPR
  simp only [runChoose,runOne,runPair,runInc,runConstant,PR.eval,cons]
  simp only [Fin.cases_zero]
  change (if unary (Aperture.Graded.Code.legalCode g d) n=0 then
    (Address.left (.indexed n .unit)).code else
      (encode 1 (unary traceAddressCodePR (unary reversedTracePR n))+1))=_
  rw [Aperture.Graded.Code.legalCodeExact,Aperture.Graded.Code.legalExact g d Aperture.Graded.start
    (Aperture.Graded.accessible (Aperture.Graded.clockStops g d))]
  change (if (if valid (Aperture.Graded.cap g d true) (unpack n) then 1 else 0)=0 then _ else _)=_
  have h : unary reversedTracePR n=pack (prefixTrace (unpack n)).reverse := by
    simpa only [pack_unpack] using reversedTraceExact (unpack n)
  rw [h,traceAddressCodeExact,List.reverse_reverse]
  by_cases e : valid (Aperture.Graded.cap g d true) (unpack n)=true
  · simp [e,Address.code]
  · simp [e]

#print axioms fixedHistoryAddressPRExact
end NativeLongAsk.OrderSemantic
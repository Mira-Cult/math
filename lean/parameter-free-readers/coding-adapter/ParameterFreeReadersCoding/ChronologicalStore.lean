
import ParameterFreeReaders.ChronologicalService
import ParameterFreeReadersCoding.HistoryPR

namespace ParameterFreeReaders.CPS
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

/-- Store is a length and a packed reversed prefix. New replies append
to the chronological prefix while adding one packed head. -/
def storeCode (xs : List Nat) : Nat := encode xs.length (pack xs.reverse)

theorem emptyStore : storeCode []=0 := rfl

def neededPR : PR 2 :=
  sub (inc (.proj 0)) (one first (.proj 1))

def appendPR : PR 2 :=
  pair (inc (one first (.proj 0))) (inc (pair (.proj 1) (one second (.proj 0))))

def lookupPR : PR 2 :=
  hd (two (iterate tails) (sub (one pred (one first (.proj 0))) (.proj 1))
    (one second (.proj 0)))

def failurePR (p : PR 2) : PR 2 :=
  chooseZero (one first (.proj 0)) .zero
    (eqIf (two p (.proj 1) (hd (one second (.proj 0)))) (inc .zero) .zero (inc .zero))

def failIndexPR : PR 2 := one pred (one first (.proj 0))

def successorPR : PR 2 := inc (.proj 0)

theorem neededExact (j : Nat) (xs : List Nat) :
    test neededPR j (storeCode xs)=j+1-xs.length := by
  unfold test neededPR
  simp only [runSub,runInc,runOne,runFirst]
  change j+1-(Aperture.Batch.decode (storeCode xs)).1=j+1-xs.length
  simp [storeCode,decoded]

theorem appendExact (xs : List Nat) (a : Nat) :
    test appendPR (storeCode xs) a=storeCode (xs++[a]) := by
  unfold test appendPR
  simp only [runPair,runInc,runOne,runFirst,runSecond]
  change encode ((Aperture.Batch.decode (storeCode xs)).1+1)
    (encode a (Aperture.Batch.decode (storeCode xs)).2+1) = _
  simp [storeCode,decoded,List.reverse_append,pack]

theorem lookupExact (xs : List Nat) (j : Nat) (h : j<xs.length) :
    test lookupPR (storeCode xs) j=(xs[j]?).getD 0 := by
  unfold test lookupPR
  simp only [runHd,runTwo,runSub,runOne,runPred,runFirst,runSecond]
  change (Aperture.Batch.decode (test (iterate tails)
    ((Aperture.Batch.decode (storeCode xs)).1-1-j)
    (Aperture.Batch.decode (storeCode xs)).2-1)).1=_
  simp only [storeCode,decoded,dropCode]
  have head (l : List Nat) :
      (Aperture.Batch.decode (pack l-1)).1=l.headD 0 := by
    cases l <;> simp [pack,decoded,Aperture.Batch.decode]
  rw [head]
  have he (l : List Nat) (i : Nat) : (l.drop i).headD 0=(l[i]?).getD 0 := by
    induction i generalizing l with
    | zero => cases l <;> rfl
    | succ i ih => cases l with | nil => rfl | cons a l => exact ih l
  rw [he,List.getElem?_reverse' (l := xs) (i := xs.length-1-j) (j := j) (by omega)]

theorem failureExact (p : PR 2) (xs : List Nat) (a : Nat) :
    test (failurePR p) (storeCode xs) a =
      match xs.getLast? with
      | none => 0
      | some b => if test p a b=1 then 0 else 1 := by
  unfold test failurePR
  simp only [runChoose,runOne,runFirst,runEq,runTwo,runHd,runSecond,runInc]
  change (if (Aperture.Batch.decode (storeCode xs)).1=0 then 0 else
    if test p a (Aperture.Batch.decode ((Aperture.Batch.decode (storeCode xs)).2-1)).1=1 then 0 else 1) = _
  simp only [storeCode,decoded]
  have head (l : List Nat) :
      (Aperture.Batch.decode (pack l-1)).1=l.headD 0 := by
    cases l <;> simp [pack,decoded,Aperture.Batch.decode]
  rw [head]
  have e : xs.reverse.headD 0=xs.getLast?.getD 0 := by
    rw [← List.head?_reverse]
    cases xs.reverse <;> rfl
  rw [e]
  cases xs with
  | nil => rfl
  | cons b xs =>
    simp only [List.length_cons,Nat.add_one_ne_zero,ite_false]
    cases h : (b::xs).getLast? with
    | none => simp at h
    | some b => rfl

theorem failIndexExact (xs : List Nat) (a : Nat) :
    test failIndexPR (storeCode xs) a=xs.length-1 := by
  unfold test failIndexPR
  simp only [runOne,runPred,runFirst]
  change (Aperture.Batch.decode (storeCode xs)).1-1=_
  simp [storeCode,decoded]

theorem successorExact (n a : Nat) : test successorPR n a=n+1 := rfl

/-- Six fresh operations appended to the source roster. Source
primitive indices below the roster length are unchanged. -/
def serviceRoster (p : PR 2) : List (PR 2) :=
  [neededPR,appendPR,lookupPR,failurePR p,failIndexPR,successorPR]

def codesAt (n : Nat) : ServiceCodes :=
  ⟨n,n+1,n+2,n+3,n+4,n+5⟩

def combinedDispatcher (source : List (PR 2)) (p : PR 2) : PR 3 :=
  Numeric.dispatcher (source ++ serviceRoster p)

theorem dispatcherSource (source : List (PR 2)) (p : PR 2) (i a b : Nat) (hi : i<source.length) :
    Numeric.dispatch (combinedDispatcher source p) i a b=
      ((source[i]?).map (fun q => test q a b)).getD 0 := by
  unfold combinedDispatcher
  rw [Numeric.dispatcherExact,List.getElem?_append_left hi]

theorem dispatcherService (source : List (PR 2)) (p : PR 2) (i a b : Nat) :
    Numeric.dispatch (combinedDispatcher source p) (source.length+i) a b=
      (((serviceRoster p)[i]?).map (fun q => test q a b)).getD 0 := by
  unfold combinedDispatcher
  rw [Numeric.dispatcherExact,List.getElem?_append_right (by omega)]
  rw [Nat.add_sub_cancel_left]

#print axioms lookupExact
#print axioms failureExact
#print axioms dispatcherService

end ParameterFreeReaders.CPS


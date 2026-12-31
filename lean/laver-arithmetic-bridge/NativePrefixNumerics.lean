import NativeChronologicalOracle
import GradedClocks.Internal.ApertureCachePR

/-! Exact numerical state equations for the chronological oracle's
actual PR helper programs, using the original shared cache encoding. -/
namespace NativeQuery.NativePrefixNumerics
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeChronologicalOracle
open Aperture.Pure.Online (saved lenOK dataOK headOK)
open Aperture.Cache
open Aperture.Pure.Online (ok)

theorem sizeOK (p : List Nat) : unary prefixSize (saved p) = p.length := by
  rw [prefixSize,runFirst,saved,decoded]

theorem appendOK (p : List Nat) (y : Nat) : test prefixAppend y (saved p) = saved (p++[y]) := by
  unfold test prefixAppend
  rw [runPair,runInc,runInc,runPair,runOne,runFirst,runOne,runSecond]
  change encode ((decode (saved p)).1+1)
      (encode y (decode (saved p)).2 + 1) = saved (p++[y])
  simp [saved,decoded,pack]

theorem missingOK (p : List Nat) (l : Nat) : test missing l (saved p) = l-p.length := by
  unfold test missing
  rw [runSub,runOne,runFirst]
  change l - (decode (saved p)).1 = l - p.length
  rw [saved,decoded]

theorem lookupOK (p : List Nat) (i : Nat) (h : i < p.length) :
    test prefixLookup i (saved p) = Aperture.Cache.lookup p i := by
  unfold test prefixLookup
  rw [runHd,runTwo,runSub,runOne,runPred,runOne,runFirst,runOne,runSecond]
  change (decode (test (Aperture.Code.iterate tails) ((decode (saved p)).1-1-i)
      (decode (saved p)).2 - 1)).1 = _
  rw [saved,decoded,dropCode,headOK]
  have r := List.getElem?_reverse' (l:=p) (i := p.length-1-i) (j := i) (by omega)
  have e : p.length-1-i+0 = p.length-1-i := by omega
  simp [Aperture.Cache.lookup,List.getElem?_drop,e,r]

theorem lastOK (p : List Nat) :
    unary prefixLast (saved p) = Aperture.Cache.lookup p (p.length-1) := by
  unfold unary prefixLast
  rw [runHd,runOne,runSecond]
  change (decode ((decode (saved p)).2 - 1)).1 = _
  rw [saved,decoded,headOK]
  by_cases e : p.length = 0
  · have hp : p=[] := List.length_eq_zero_iff.mp e
    subst p; rfl
  · have r := List.getElem?_reverse' (l:=p) (i:=0) (j:=p.length-1) (by omega)
    simp [Aperture.Cache.lookup,r]

theorem failedIndexOK (p : List Nat) :
    unary failedIndex (saved p) = p.length-1 := by
  unfold failedIndex unary
  rw [runOne,runPred]
  exact congrArg (·-1) (sizeOK p)

theorem failureOK (e : PR 2) (p : List Nat) (y : Nat) :
    test (NativeChronologicalOracle.failure e) y (saved p) = if ok (test e) p y then 0 else 1 := by
  unfold test NativeChronologicalOracle.failure
  rw [runChoose,runOne,runFirst,runEq,runTwo,runOne,runConstant]
  change (if (decode (saved p)).1 = 0 then 0 else
    if test e y (unary prefixLast (saved p)) = 1 then 0 else 1) = _
  rw [lastOK,saved,decoded]
  unfold ok
  by_cases h : p.length=0 <;> simp [h,test]
  split <;> simp_all

#print axioms appendOK
#print axioms lookupOK
#print axioms failureOK
end NativeQuery.NativePrefixNumerics

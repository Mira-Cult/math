import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.PairingOrder
set_option autoImplicit false
namespace Aperture.Code
open Bridge KB
open Aperture.Batch (encode decode decoded encode_leRight)

def lengthStep : PR 2 :=
  chooseZero (.proj 0) .zero (inc (lookupPrev (.proj 1) (.proj 0) (tl (.proj 0))))

def wordLengthPR : PR 1 := coursePR lengthStep

theorem lengthStepExact (n st : Nat) :
    test lengthStep n st =
      if n=0 then 0 else ((unpack st)[n-1-(decode (n-1)).2]?).getD 0+1 := by
  unfold test lengthStep
  rw [runChoose,runInc,lookupPrevExact,runTl]
  rfl

theorem wordLengthExact (xs : List Nat) : unary wordLengthPR (pack xs)=xs.length := by
  induction xs with
  | nil=>rw [wordLengthPR,coursePRExact,lengthStepExact];rfl
  | cons a xs ih =>
    let n:=pack (a::xs)
    let t:=pack xs
    have h : t<n := by
      have he := encode_leRight a t
      change t<encode a t+1
      omega
    have hn : n≠0 := by omega
    rw [wordLengthPR,coursePRExact,lengthStepExact]
    change (if n=0 then 0 else _)=_
    rw [ite_eq_right hn]
    have e : (decode (n-1)).2=t := by simp [n,t,pack,decoded]
    rw [e,unpack_pack,valueTableLookup _ _ _ h]
    change test lengthStep t (pack (valueTable lengthStep t))+1=_
    rw [←coursePRExact]
    exact congrArg (·+1) ih

def wordGetDPR : PR 2 := hd (two (iterate tails) (.proj 0) (.proj 1))
theorem wordGetDExact (i : Nat) (xs : List Nat) :
    test wordGetDPR i (pack xs)=(xs[i]?).getD 0 := by
  unfold test wordGetDPR
  rw [runHd,runTwo]
  change (decode (test (iterate tails) i (pack xs)-1)).1=_
  rw [dropCode,headPack]
  have h : (xs.drop i).headD 0=((xs.drop i)[0]?).getD 0 := by cases xs.drop i <;> rfl
  rw [h]
  simp [List.getElem?_drop]

def reverseGetPR : PR 2 :=
  two wordGetDPR (sub (one wordLengthPR (.proj 0)) (inc (.proj 1))) (.proj 0)

theorem reverseGetExact (xs : List Nat) (i : Nat) (h : i<xs.length) :
    test reverseGetPR (pack xs) i=(xs.reverse[i]?).getD 0 := by
  unfold test reverseGetPR
  rw [runTwo,runSub,runOne,runInc]
  change test wordGetDPR (unary wordLengthPR (pack xs)-(i+1)) (pack xs)=_
  rw [wordLengthExact,wordGetDExact,List.getElem?_reverse h]
  congr 2
  omega

#print axioms wordLengthExact
#print axioms reverseGetExact
end Aperture.Code

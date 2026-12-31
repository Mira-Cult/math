import ParameterFreeReadersCoding.Numeric

/-! Packed word comparison by a bounded two-tail scan, using the
shared arithmetic-coded PR language. The loop pattern is from
GradedClocks.MarkerAddress, here factored for arbitrary words. -/
namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

def scanState (a b k : Nat) := encode a (encode b k)

def scanResult (s : Nat) := (Aperture.Batch.decode (Aperture.Batch.decode s).2).2

def scanStep (s : Nat) : Nat :=
  let a := (Aperture.Batch.decode s).1
  let b := (Aperture.Batch.decode (Aperture.Batch.decode s).2).1
  let k := scanResult s
  let i := (Aperture.Batch.decode (a-1)).1
  let j := (Aperture.Batch.decode (b-1)).1
  if k ≠ 0 then s
  else if a = 0 then scanState a b 2
  else if b = 0 then scanState a b 1
  else if i < j then scanState a b 1
  else if j < i then scanState a b 2
  else scanState (Aperture.Batch.decode (a-1)).2 (Aperture.Batch.decode (b-1)).2 0

def scanStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let a := one first s
  let b := one first (one second s)
  let k := one second (one second s)
  let i := hd a
  let j := hd b
  let yes := pair a (pair b (inc .zero))
  let no := pair a (pair b (inc (inc .zero)))
  chooseZero k
    (chooseZero a no (chooseZero b yes
      (ltIf i j yes (ltIf j i no (pair (tl a) (pair (tl b) .zero)))))) s

theorem scanStepExact (s : Nat) : unary scanStepPR s = scanStep s := by
  change scanStepPR.eval (cons s Fin.elim0) = scanStep s
  unfold scanStepPR scanStep scanResult
  simp only [runChoose,runPair,runLt,runOne,runFirst,runSecond,runInc,runHd,runTl,
    scanState]
  simp only [PR.eval,cons]
  by_cases h : (Aperture.Batch.decode (Aperture.Batch.decode s).2).2 = 0 <;> simp [h]

theorem scanFrozen (a b k : Nat) (hk : k ≠ 0) :
    scanStep (scanState a b k)=scanState a b k := by
  simp [scanStep,scanState,scanResult,decoded,hk]

theorem packedLength (p : List Nat) : p.length ≤ pack p := by
  induction p with
  | nil => simp [pack]
  | cons r rs ih =>
    simp only [List.length_cons,pack,encode] at *
    omega

theorem scanLoopCorrect (p s : List Nat) (fuel : Nat) (hf : p.length < fuel) :
    scanResult (loop scanStep fuel (scanState (pack p) (pack s) 0)) =
      if ParameterFreeReaders.KB.lt p s then 1 else 2 := by
  induction p generalizing s fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      simp only [pack,scanStep,scanState,scanResult,decoded,ne_eq,not_true_eq_false,
        ite_false,ite_true]
      change scanResult (loop scanStep fuel (scanState 0 (pack s) 2)) = 2
      rw [frozen (scanFrozen 0 (pack s) 2 (by decide))]
      simp [scanResult,scanState,decoded]
  | cons r p ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      cases s with
      | nil =>
        have h : scanStep (scanState (pack (r::p)) (pack []) 0) =
            scanState (pack (r::p)) 0 1 := by
          simp [scanStep,scanState,scanResult,decoded,pack]
        rw [h,frozen (scanFrozen _ _ 1 (by decide))]
        simp [scanResult,scanState,decoded,ParameterFreeReaders.KB.lt]
      | cons v s =>
        have e : scanStep (scanState (pack (r::p)) (pack (v::s)) 0) =
            if r<v then scanState (pack (r::p)) (pack (v::s)) 1
            else if v<r then scanState (pack (r::p)) (pack (v::s)) 2
            else scanState (pack p) (pack s) 0 := by
          simp [scanStep,scanState,scanResult,decoded,pack]
        rw [e]
        by_cases h : r<v
        · rw [ite_eq_left h,frozen (scanFrozen _ _ 1 (by decide))]
          simp [scanResult,scanState,decoded,ParameterFreeReaders.KB.lt,h]
        · rw [ite_eq_right h]
          by_cases k : v<r
          · rw [ite_eq_left k,frozen (scanFrozen _ _ 2 (by decide))]
            have ne : r≠v := by omega
            simp [scanResult,scanState,decoded,ParameterFreeReaders.KB.lt,h,ne]
          · rw [ite_eq_right k]
            have eq : r=v := by omega
            rw [ih s fuel (by simp at hf; omega)]
            simp [ParameterFreeReaders.KB.lt,eq]

def wordComparePR : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let out := two (iterate scanStepPR) (inc a) (pair a (pair b .zero))
  eqIf (one second (one second out)) (inc .zero) (inc .zero) .zero

theorem wordCompareExact (p s : List Nat) :
    test wordComparePR (pack p) (pack s) =
      if ParameterFreeReaders.KB.lt p s then 1 else 0 := by
  unfold test wordComparePR
  simp only [runEq,runOne,runSecond,runTwo,runInc,runPair]
  change (if scanResult (test (iterate scanStepPR) (pack p+1)
    (scanState (pack p) (pack s) 0)) = 1 then 1 else 0) = _
  rw [runIterate,show unary scanStepPR = scanStep from funext scanStepExact]
  rw [scanLoopCorrect p s _ (by have := packedLength p; omega)]
  cases ParameterFreeReaders.KB.lt p s <;> rfl

theorem wordCompareAll (n m : Nat) : test wordComparePR n m=1 ↔
    ParameterFreeReaders.KB (unpack n) (unpack m) := by
  have h := wordCompareExact (unpack n) (unpack m)
  rw [pack_unpack,pack_unpack] at h
  rw [h,← ParameterFreeReaders.KB.lt_iff]
  cases ParameterFreeReaders.KB.lt (unpack n) (unpack m) <;> simp

#print axioms wordCompareExact
#print axioms wordCompareAll

end ParameterFreeReaders.Numeric

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB

/-- Padding using a supplied literal PR validity test. Correctness
below explicitly requires this test to decide the actual reader's
history language; the current module does not construct that test. -/
def paddedComparePR (v : PR 1) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  chooseZero (one v a)
    (chooseZero (one v b) (ltIf a b (inc .zero) .zero) (inc .zero))
    (chooseZero (one v b) .zero (two wordComparePR a b))

theorem paddedCompareExact (op : Op) (t : Term) (v : PR 1)
    (hv : ∀ n, unary v n=0 ↔ decode op t n=none) (n m : Nat) :
    test (paddedComparePR v) n m=1 ↔ compare op t n m=true := by
  unfold test paddedComparePR
  simp only [runChoose,runOne,runLt,runInc,runTwo]
  change (if unary v n=0 then
    (if unary v m=0 then (if n<m then 1 else 0) else 1)
    else if unary v m=0 then 0 else test wordComparePR n m)=1 ↔ _
  simp only [hv]
  cases hn : decode op t n <;> cases hm : decode op t m <;>
    simp [compare,hn,hm]
  · rename_i x y
    rw [wordCompareAll,← ParameterFreeReaders.KB.lt_iff]
    have hx := decodeLegal_some hn
    have hy := decodeLegal_some hm
    rw [hx,hy]

#print axioms paddedCompareExact

end ParameterFreeReaders.Numeric

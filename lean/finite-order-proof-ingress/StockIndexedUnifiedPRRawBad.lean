import SourceProofTransport.Indexed.StockIndexedUnifiedPRBadTest
import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawBad
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen
open StockArithmeticTerminal (bad value)
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRBadTest (times runTimes neqBit orBit)

def badStep : PR 2 :=
  let n := PR.proj 0
  let t := PR.proj 1
  let L := priorPR n (field n 1) t
  let R := priorPR n (field n 2) t
  let x := one first L
  let y := one first R
  let a := one second L
  let b := one second R
  matchTag n 3 (pair (inc x) .zero)
    (matchTag n 4 (pair (two plus y x) .zero)
    (matchTag n 5 (pair (two times x y) .zero)
    (matchTag n 7 (pair .zero (inc .zero))
    (matchTag n 8 (pair .zero (eqIf x y .zero (inc .zero)))
    (matchTag n 11 (pair .zero (chooseZero a b (inc .zero))) .zero)))))

def model (w t : Nat) : Nat :=
  let f := inspectWord w
  let L := decode (inspectWord t (w-(f 1+1)))
  let R := decode (inspectWord t (w-(f 2+1)))
  if f 0 = 3 then encode (L.1+1) 0
  else if f 0 = 4 then encode (L.1+R.1) 0
  else if f 0 = 5 then encode (L.1*R.1) 0
  else if f 0 = 7 then encode 0 1
  else if f 0 = 8 then encode 0 (if L.1 = R.1 then 0 else 1)
  else if f 0 = 11 then encode 0 (if L.2 = 0 then R.2 else 1)
  else 0

theorem modelExact (w t : Nat) : test badStep w t = model w t := by
  unfold test badStep model
  simp only [matchTagRun,runPair,runInc,runOne,runFirst,runSecond,runTwo,runEq,runChoose,runTimes,
    runPlus,fieldRun,priorEval,PR.eval]
  rfl

def BadRel (w v : Nat) : Prop := ∀ a : E, termWord a = w → v = encode (value a) (bad a).toNat

set_option linter.unusedSimpArgs false in
theorem badLocal (w t : Nat) (sub : OnTable BadRel w t) : BadRel w (test badStep w t) := by
  intro a same
  subst w
  rw [modelExact]
  have q (child : E) (h : termWord child < termWord a) := sub (termWord child) h child rfl
  cases a
  case succ a =>
    have h := q a (inNodeStrict 3 _ _ (by simp))
    simp only [termWord] at h
    simp [model,termWord,inspectNode,h,decoded,bad,value]
  case add a b =>
    have h := q a (inNodeStrict 4 _ _ (by simp))
    have j := q b (inNodeStrict 4 _ _ (by simp))
    simp only [termWord] at h j
    simp [model,termWord,inspectNode,h,j,decoded,bad,value]
  case mul a b =>
    have h := q a (inNodeStrict 5 _ _ (by simp))
    have j := q b (inNodeStrict 5 _ _ (by simp))
    simp only [termWord] at h j
    simp [model,termWord,inspectNode,h,j,decoded,bad,value]
  case eq a b =>
    have h := q a (inNodeStrict 8 _ _ (by simp))
    have j := q b (inNodeStrict 8 _ _ (by simp))
    simp only [termWord] at h j
    simp [model,termWord,inspectNode,h,j,decoded,bad,value,neqBit]
  case conj a b =>
    have h := q a (inNodeStrict 11 _ _ (by simp))
    have j := q b (inNodeStrict 11 _ _ (by simp))
    simp only [termWord] at h j
    cases e : bad a <;> simp [model,termWord,inspectNode,h,j,decoded,bad,value,e]
  all_goals simp [model,termWord,inspectNode,value,bad,encode,tri]

def rawBadPR : PR 1 := one second (appendPR badStep)

theorem badFromWord (a : E) :
    Aperture.Code.unary rawBadPR (termWord a) = (bad a).toNat := by
  have hit := courseCorrect badStep BadRel badLocal (termWord a) a rfl
  have h : (appendPR badStep).eval (cons (termWord a) Fin.elim0) = encode (value a) (bad a).toNat := hit
  unfold Aperture.Code.unary rawBadPR
  rw [runOne,h,runSecond,decoded]

#print axioms badFromWord
end StockIndexedUnifiedPRRawBad

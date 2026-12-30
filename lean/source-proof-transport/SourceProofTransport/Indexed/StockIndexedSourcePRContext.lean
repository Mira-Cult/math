import SourceProofTransport.Indexed.StockIndexedSourcePRScope
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRContext
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedSourcePRScope (srcTag srcField tagRun fieldRunSource testTag testTagRun packVec)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRRawPlug (triGap)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node proof decodeNode)
open Aperture.KB (pack)

def pushStep : PR 2 :=
  let key := PR.proj 0
  let tab := PR.proj 1
  let w := one first key
  let j := one second key
  let c := one pred w
  let a := one first c
  let t := one second c
  chooseZero w .zero
    (chooseZero j (StockIndexedUnifiedPRPaint.pushPR (inc a) t) (StockIndexedUnifiedPRPaint.pushPR a (priorPR key (pair t (one pred j)) tab)))

def pushModel (key tab : Nat) : Nat :=
  let z := decode key
  let w := z.1
  let j := z.2
  let c := decode (w-1)
  if w=0 then 0 else if j=0 then encode (c.1+1) c.2+1
  else encode c.1 (inspectWord tab (key-(encode c.2 (j-1)+1)))+1

theorem pushRun (key t : Nat) : test pushStep key t = pushModel key t := by
  unfold test pushStep pushModel
  simp only [runChoose,runPush,runInc,runOne,runFirst,runSecond,runPair,runPred,priorEval,PR.eval]
  rfl

theorem pairShrink (a b i j : Nat) (h : a<b) (d : i≤j) : encode a i < encode b j := by
  have gap := triGap (a+i) (b+j) (by omega)
  unfold encode
  omega

def PushRel (w r : Nat) : Prop := ∀ (c : Ctx) (j : Nat), encode (vec c) j=w → r=vec (incAt j c)

theorem pushLocal (w t : Nat) (prior : OnTable PushRel w t) : PushRel w (test pushStep w t) := by
  intro c j same
  subst w
  rw [pushRun]
  cases c with
  | nil => simp [pushModel,decoded,vec,incAt]
  | cons x xs =>
    cases j with
    | zero => simp [pushModel,decoded,vec,incAt]
    | succ j =>
      have small : encode (vec xs) j < encode (vec (x::xs)) (j+1) :=
        pairShrink _ _ _ _ (Nat.lt_succ_of_le (leEncodeRight x (vec xs))) (by omega)
      have h := prior _ small xs j rfl
      change inspectWord t (encode (encode x (vec xs)+1) (j+1)-(encode (vec xs) j+1)) = _ at h
      simp [pushModel,decoded,vec,incAt,h]

def pushPR : PR 1 := appendPR pushStep

theorem pushExact (c : Ctx) (j : Nat) :
    Aperture.Code.unary pushPR (encode (vec c) j) = vec (incAt j c) :=
  courseCorrect pushStep PushRel pushLocal _ c j rfl

#print axioms pushExact
end StockIndexedSourcePRContext

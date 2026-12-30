import SourceProofTransport.Indexed.StockIndexedSourcePRScope
import SourceProofTransport.Indexed.StockIndexedSourceSubstCounters

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRNumTransform
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun packVec)
open StockIndexedSourceSubstCounters (shiftN shiftTm)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node number term decodeNode)
open Aperture.KB (pack)

def buildNode {n : Nat} (tag : Nat) (payload : PR n) : PR n :=
  inc (pair (constant tag) payload)

def src1 {n : Nat} (tag : Nat) (a : PR n) : PR n := buildNode tag (pushPR a .zero)
def src2 {n : Nat} (tag : Nat) (a b : PR n) : PR n := buildNode tag (pushPR a (pushPR b .zero))

theorem src1Run {n : Nat} (tag : Nat) (a : PR n) (args : Fin n → Nat) :
    (src1 tag a).eval args = node tag [a.eval args] := by
  rw [src1,buildNode,runInc,runPair,constantExact,runPush]
  simp [node,packVec,vec,PR.eval]

theorem src2Run {n : Nat} (tag : Nat) (a b : PR n) (args : Fin n → Nat) :
    (src2 tag a b).eval args = node tag [a.eval args,b.eval args] := by
  rw [src2,buildNode,runInc,runPair,constantExact,runPush,runPush]
  simp [node,packVec,vec,PR.eval]

def walk (atVar : Nat→NumTm) : NumTm→NumTm
  | .var i => atVar i
  | .zero => .zero
  | .succ n => .succ (walk atVar n)
  | .add l r => .add (walk atVar l) (walk atVar r)
  | .mul l r => .mul (walk atVar l) (walk atVar r)

def numStep (atVar : PR 2) : PR 3 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let cfg := PR.proj 2
  let a := srcField w 0
  let b := srcField w 1
  let h := priorPR w a tab
  let g := priorPR w b tab
  testTag w 0 (two atVar a cfg) (testTag w 1 w (testTag w 2 (src1 2 h)
    (testTag w 3 (src2 3 h g) (src2 4 h g))))

def numModel (atVar : PR 2) (w t cfg : Nat) : Nat :=
  let p := decode (w-1)
  let a := inspectWord p.2 0
  let h := inspectWord t (w-(a+1))
  let g := inspectWord t (w-(inspectWord p.2 1+1))
  if p.1=0 then test atVar a cfg else
  if p.1=1 then w else if p.1=2 then node 2 [h] else
  if p.1=3 then node 3 [h,g] else node 4 [h,g]

theorem numRun (v : PR 2) (w t cfg : Nat) : run3 (numStep v) w t cfg=numModel v w t cfg := by
  unfold run3 numStep numModel
  simp only [testTagRun,runTwo,fieldRunSource,priorEval,src1Run,src2Run,PR.eval]
  rfl

def NRel (v : Nat→NumTm) (w r : Nat) : Prop :=
  ∀ a : NumTm, number a=w → r=number (walk v a)

set_option linter.unusedSimpArgs false in
theorem numLocal (op : PR 2) (cfg : Nat) (v : Nat→NumTm)
    (atom : ∀ i, test op i cfg=number (v i)) (w t : Nat) (sub : OnTable (NRel v) w t) :
    NRel v w (run3 (numStep op) w t cfg) := by
  intro a e
  subst w
  rw [numRun]
  have below (tag : Nat) (xs : List Nat) (q : NumTm) (p : number a=node tag xs)
      (h : number q ∈ xs) := by
    have lt : number q < number a := by rw [p]; exact Aperture.Tier.RigidLazyCompiler.SourceCodes.nodeArgSmaller h
    simpa only [p] using sub _ lt q rfl
  cases a
  case succ q =>
    have h := below 2 [number q] q rfl (by simp)
    simp [numModel,number,decodeNode,packVec,inspectVec,walk,h]
  case add a b =>
    have h := below 3 [number a,number b] a rfl (by simp)
    have g := below 3 [number a,number b] b rfl (by simp)
    simp [numModel,number,decodeNode,packVec,inspectVec,walk,h,g]
  case mul a b =>
    have h := below 4 [number a,number b] a rfl (by simp)
    have g := below 4 [number a,number b] b rfl (by simp)
    simp [numModel,number,decodeNode,packVec,inspectVec,walk,h,g]
  all_goals simp [numModel,number,decodeNode,packVec,inspectVec,walk,atom]

def numPR (op : PR 2) : PR 2 := appendAt (numStep op)

theorem numTransExact (op : PR 2) (cfg : Nat) (v : Nat→NumTm)
    (atom : ∀ i, test op i cfg=number (v i)) (a : NumTm) :
    test (numPR op) (number a) cfg=number (walk v a) :=
  courseAtExact (numStep op) cfg (NRel v) (numLocal op cfg v atom) _ a rfl

def shiftNPR : PR 2 := numPR (src1 0 (add (.proj 0) (.proj 1)))

theorem shiftNExact (a : NumTm) (m : Nat) :
    test shiftNPR (number a) m = number (shiftN m a) := by
  have e : walk (fun i => NumTm.var (i+m)) a=shiftN m a := by induction a <;> simp_all [walk,shiftN]
  rw [← e,shiftNPR]
  refine numTransExact _ m _ ?_ a
  intro i
  unfold test
  rw [src1Run,runAdd]
  rfl

def shiftTmPR : PR 2 :=
  let t := PR.proj 0
  let m := PR.proj 1
  testTag t 0 (src1 0 (two shiftNPR (srcField t 0) m))
    (src2 1 (srcField t 0) (add (srcField t 1) m))

theorem shiftTmExact (t : Tm) (m : Nat) :
    test shiftTmPR (term t) m=term (shiftTm m t) := by
  cases t with
  | num a =>
    unfold test shiftTmPR
    rw [testTagRun]
    change (if (decode (term (.num a)-1)).1=0 then _ else _) = _
    rw [term,decodeNode,ite_eq_left rfl,src1Run,runTwo,fieldRunSource]
    change node 0 [test shiftNPR (inspectWord (decode (node 0 [number a]-1)).2 0) m] =
      node 0 [number (shiftN m a)]
    rw [decodeNode,packVec,inspectVec]
    exact congrArg (fun z => node 0 [z]) (shiftNExact a m)
  | setVar s i =>
    unfold test shiftTmPR
    rw [testTagRun]
    change (if (decode (term (.setVar s i)-1)).1=0 then _ else _) = _
    rw [term,decodeNode,ite_eq_right (show (1 : Nat) ≠ 0 from Nat.one_ne_zero),src2Run,runAdd,fieldRunSource,fieldRunSource]
    change node 1 [inspectWord (decode (node 1 [s.level,i]-1)).2 0,
      inspectWord (decode (node 1 [s.level,i]-1)).2 1 + m] = node 1 [s.level,i+m]
    rw [decodeNode,packVec,inspectVec,inspectVec]
    rfl

def substNVar : PR 2 :=
  let i := PR.proj 0
  let cfg := PR.proj 1
  let k := one first cfg
  eqIf i k (one second cfg)
    (chooseZero (sub i k) (src1 0 i) (src1 0 (one pred i)))

def substNPR : PR 2 := numPR substNVar

theorem substNExact (a w : NumTm) (k : Nat) :
    test substNPR (number a) (encode k (number w))=number (NumTm.subst k w a) := by
  let v := fun i => if i=k then w else if k<i then .var (i-1) else .var i
  have e : walk v a = NumTm.subst k w a := by induction a <;> simp_all [walk,NumTm.subst,v]
  rw [← e,substNPR]
  refine numTransExact _ _ _ ?_ a
  intro i
  unfold test substNVar
  rw [runEq,runOne,runFirst]
  change (if i=(decode (encode k (number w))).1 then _ else _) = _
  rw [decoded]
  by_cases eq : i=k
  · rw [ite_eq_left eq,runOne,runSecond]
    change (decode (encode k (number w))).2 = number (v i)
    simp [decoded,v,eq]
  · rw [ite_eq_right eq,runChoose,runSub,runOne,runFirst]
    change (if i-(decode (encode k (number w))).1=0 then _ else _) = _
    rw [decoded]
    by_cases less : k<i
    · have nz : ¬i-k=0 := by omega
      rw [ite_eq_right nz,src1Run,runOne,runPred]
      change node 0 [i-1] = number (v i)
      simp [v,eq,less,number]
    · have zero : i-k=0 := by omega
      rw [ite_eq_left zero,src1Run]
      change node 0 [i] = number (v i)
      simp [v,eq,less,number]

#print axioms shiftTmExact
#print axioms substNExact
end StockIndexedSourcePRNumTransform

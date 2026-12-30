import SourceProofTransport.Indexed.StockIndexedSourcePRBounds
import SourceProofTransport.Indexed.StockIndexedSourcePRContext
import GuardedSequentEditor.Occurrence.ScopedRoute

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRRoute
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor seek)
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRBounds (srcTag srcField tagRun fieldRunSource testTagRun testTag matchGroup matchGroupRun packVec)
open StockIndexedSourcePRContext (pushExact)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope lookupExact)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof root decodeNode proofPositive)

def childWord (v : Option (Option SortTy × Pf)) : Nat :=
  match v with | none => 0 | some d => proof d.2

def childPtr : PR 2 :=
  let p := PR.proj 0
  let a := PR.proj 1
  let t := srcTag p
  let f := srcField p
  let left := matchGroup t [2,3,6,7,8,13,14,17,18] (f 1)
    (matchGroup t [4,5,9,10,11,12,15,16] (f 0)
        (matchGroup t [19,20,21,22] (f 3) .zero))
  let right := testTag p 8 (f 2) (matchGroup t [11,15,16] (f 1) .zero)
  eqIf a .zero left (eqIf a (inc .zero) right .zero)

def ptrModel (p arm : Nat) : Nat :=
  let node := decode (p-1)
  let f := inspectWord node.2
  if arm=0 then
    if node.1∈[2,3,6,7,8,13,14,17,18] then f 1 else
    if node.1∈[4,5,9,10,11,12,15,16] then f 0 else
    if node.1∈[19,20,21,22] then f 3 else 0
  else if arm=1 then
    if node.1=8 then f 2 else if node.1∈[11,15,16] then f 1 else 0
  else 0

theorem ptrRun (p arm : Nat) : test childPtr p arm=ptrModel p arm := by
  unfold test childPtr ptrModel
  simp only [runEq,runInc,matchGroupRun,tagRun,fieldRunSource,testTagRun,PR.eval]
  rfl

theorem ptrExact (p : Pf) (a : Nat) : test childPtr (proof p) a=childWord (child p a) := by
  rw [ptrRun]
  cases a with
  | zero => cases p <;> simp [ptrModel,proof,decodeNode,packVec,inspectVec,childWord,child]
  | succ a =>
    cases a with
    | zero => cases p <;> simp [ptrModel,proof,decodeNode,packVec,inspectVec,childWord,child]
    | succ a => cases p <;> simp [ptrModel,childWord,child]

def scopeWord (v : Ctx × Pf) : Nat := encode (vec v.1) (proof v.2)

def stateCode : Option (Ctx × Pf) → Nat
  | none => 0
  | some v => scopeWord v + 1

def nextCtx : PR 2 :=
  let p := PR.proj 0
  let ctx := PR.proj 1
  matchGroup (srcTag p) [20,22]
    (one StockIndexedSourcePRContext.pushPR (pair ctx (srcField p 0))) ctx

def stateChildPR : PR 2 :=
  let s := PR.proj 0
  let a := PR.proj 1
  let p := one second s
  let c := one first s
  let b := two childPtr p a
  chooseZero b .zero (inc (pair (two nextCtx p c) b))

theorem ctxUnaffected (p : Pf) (c : Ctx) (arm : Nat) (s : Option SortTy) (q : Pf)
    (selected : child p arm=some (s,q)) :
    test nextCtx (proof p) (vec c) = vec (s.elim c c.push) := by
  unfold test nextCtx
  rw [matchGroupRun,tagRun,runOne,runPair,fieldRunSource]
  change (if (decode (proof p-1)).1 ∈ [20,22] then
    Aperture.Code.unary StockIndexedSourcePRContext.pushPR
       (encode (vec c) (inspectWord (decode (proof p-1)).2 0)) else vec c) = _
  cases arm with
  | zero =>
    cases p <;> simp [child] at selected <;> rcases selected with ⟨rfl,rfl⟩ <;>
      simp [proof,decodeNode,packVec,inspectVec,pushExact,Ctx.push]
  | succ arm =>
    cases arm <;> cases p <;> simp [child] at selected <;> rcases selected with ⟨rfl,rfl⟩ <;>
      simp [proof,decodeNode]

theorem stateChildRun (w a : Nat) :
    test stateChildPR w a =
      let p := decode w
      let b := test childPtr p.2 a
      if b=0 then 0 else encode (test nextCtx p.2 p.1) b+1 := by
  unfold test stateChildPR
  simp only [runChoose,runTwo,runInc,runPair,runOne,runFirst,runSecond,PR.eval]
  rfl

theorem stateChildExact (p : Pf) (c : Ctx) (a : Nat) :
    test stateChildPR (scopeWord (c,p)) a = stateCode (scopedChild (c,p) a) := by
  rw [stateChildRun,scopeWord,decoded]
  change (let b := test childPtr (proof p) a; if b=0 then 0 else encode (test nextCtx (proof p) (vec c)) b+1) = _
  rw [ptrExact,scopedChild]
  cases m : child p a with
  | none => rfl
  | some r =>
    rcases r with ⟨b,q⟩
    change (if proof q=0 then 0 else encode (test nextCtx (proof p) (vec c)) (proof q)+1) = _
    rw [ite_eq_right (Nat.ne_of_gt (proofPositive q)),ctxUnaffected p c a b q m]
    rfl

def pathStep : PR 3 :=
  let old := PR.proj 0
  let i := PR.proj 1
  let path := PR.proj 2
  chooseZero old .zero (two stateChildPR (one pred old) (valuePR i path))

def pathLoop : PR 3 := .recN (.proj 0) (three pathStep (.proj 0) (.proj 1) (.proj 3))

theorem pathStepRun (w i : Nat) (p : List Nat) :
    run3 pathStep w i (vec p) =
      if w=0 then 0 else test stateChildPR (w-1) ((p[i]?).getD 0) := by
  unfold run3 pathStep
  rw [runChoose,runTwo,runOne,runPred,valueExact _ _ _ p rfl]
  rfl

theorem pathLoopRun (n w p : Nat) :
    run3 pathLoop (n+1) w p=run3 pathStep (run3 pathLoop n w p) n p := by
  let old := run3 pathLoop n w p
  change (three pathStep (.proj 0) (.proj 1) (.proj 3)).eval
    (cons old (cons n (cons w (cons p Fin.elim0)))) = _
  rw [runThree]
  rfl

theorem pathPrefix (p : List Nat) (n : Nat) (c : Ctx) (pr : Pf) (fits : n≤p.length) :
    run3 pathLoop n (scopeWord (c,pr)+1) (vec p) =
      stateCode (List.foldlM scopedChild (c,pr) (p.take n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let old := run3 pathLoop n (scopeWord (c,pr)+1) (vec p)
    have e : old=stateCode (List.foldlM scopedChild (c,pr) (p.take n)) := ih (by omega)
    rw [pathLoopRun,pathStepRun]
    change (if old=0 then 0 else test stateChildPR (old-1) ((p[n]?).getD 0)) = _
    rw [e]
    have bound : n<p.length := by omega
    rw [List.getElem?_eq_getElem bound,List.take_succ_eq_append_getElem bound,List.foldlM_append]
    cases m : List.foldlM scopedChild (c,pr) (p.take n) with
    | none => rfl
    | some b =>
      rcases b with ⟨C,q⟩
      change (if scopeWord (C,q)+1=0 then 0 else
        test stateChildPR ((scopeWord (C,q)+1)-1) p[n]) = _
      rw [ite_eq_right (by omega),Nat.add_sub_cancel,stateChildExact]
      cases h : scopedChild (C,q) p[n] <;> simp [List.foldlM,Option.bind,h]

def pathPR : PR 2 :=
  let r := PR.proj 0
  let p := PR.proj 1
  let q := pair (field r 0) (field r 1)
  three pathLoop (one lenPR p) (inc q) p

theorem numericLookupScope (R : Root) (p : Site) :
    test pathPR (root R) (vec p)=stateCode (lookupScope R p) := by
  unfold test pathPR
  rw [runThree,runOne,runInc,runPair,fieldRun,fieldRun]
  change run3 pathLoop (Aperture.Code.unary lenPR (vec p)) (encode (inspectWord (root R) 0)
    (inspectWord (root R) 1)+1) (vec p) = _
  have on : inspectWord (root R) 0=vec R.context := by simp [root,packVec,inspectVec]
  have pr : inspectWord (root R) 1=proof R.original := by simp [root,packVec,inspectVec]
  rw [lenExact,on,pr]
  change run3 pathLoop p.length (scopeWord (R.context,R.original)+1) (vec p)=_
  rw [pathPrefix _ _ _ _ (Nat.le_refl _),List.take_length]
  rfl

theorem numericSeekScope {R : Root} {p : Site} {c : Cursor} (h : seek R p=some c) :
    test pathPR (root R) (vec p)=scopeWord (c.ctx,c.proof)+1 := by
  rw [numericLookupScope,lookupExact h]
  rfl

#print axioms stateChildExact
#print axioms numericSeekScope
end StockIndexedSourcePRRoute

import SourceProofTransport.Indexed.StockIndexedSourcePRSubst
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaintRows

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRLift
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedPRRawPlug (combinedKey)
open StockIndexedUnifiedPRRawPaintRows (mapVec mapVecExact)
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun packVec)
open StockIndexedSourcePRNumTransform (src1 src2 src1Run src2Run numPR numTransExact walk)
open StockIndexedSourcePRSubst (src3 src3Run sourceSlack c4a c4b c4c c4d)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node number term form seq decodeNode)

def numLiftVar : PR 2 :=
  let i := PR.proj 0
  let k := PR.proj 1
  src1 0 (chooseZero (sub k i) (inc i) i)

def numLiftPR : PR 2 := numPR numLiftVar

theorem numLiftExact (a : NumTm) (j : Nat) :
    test numLiftPR (number a) j=number (a.lift j) := by
  let v := fun i => if j≤i then NumTm.var (i+1) else .var i
  have e : walk v a=a.lift j := by induction a <;> simp_all [walk,NumTm.lift,v]
  rw [← e,numLiftPR]
  refine numTransExact _ _ _ ?_ a
  intro i
  unfold test numLiftVar
  rw [src1Run,runChoose,runSub,runInc]
  change node 0 [if j-i=0 then i+1 else i] = number (v i)
  by_cases h : j≤i <;> simp [Nat.sub_eq_zero_iff_le,number,v,h]

def tmLiftPR : PR 3 :=
  let a := PR.proj 0
  let s := PR.proj 1
  let k := PR.proj 2
  let e := srcField a 0
  let i := srcField a 1
  testTag a 0 (chooseZero s (src1 0 (two numLiftPR e k)) a)
    (eqIf s (inc e) (chooseZero (sub k i) (src2 1 e (inc i)) a) a)

theorem arg3a (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) (0 : Fin 3)=a := rfl
theorem arg3b (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) (1 : Fin 3)=b := rfl
theorem arg3c (a b c : Nat) : cons a (cons b (cons c Fin.elim0)) (2 : Fin 3)=c := rfl

set_option linter.unusedSimpArgs false in
theorem tmLiftExact (a : Tm) (s : SortTy) (j : Nat) :
    run3 tmLiftPR (term a) s.level j=term (a.lift s j) := by
  cases a with
  | num n =>
    cases s <;> simp [run3,tmLiftPR,testTagRun,runChoose,src1Run,runTwo,fieldRunSource,PR.eval,
      arg3a,arg3b,arg3c,term,decodeNode,packVec,inspectVec,SortTy.level,numLiftExact,Tm.lift]
  | setVar t i =>
    have eq : s.level=t.level+1 ↔ s=.set t :=
      ⟨fun h => SortTy.level_injective h,fun h => h ▸ rfl⟩
    by_cases same : s=.set t <;> by_cases le : j≤i <;>
      simp [run3,tmLiftPR,testTagRun,runEq,runInc,runChoose,runSub,src2Run,fieldRunSource,PR.eval,
        arg3a,arg3b,arg3c,term,decodeNode,packVec,inspectVec,eq,same,le,Nat.sub_eq_zero_iff_le,Tm.lift,SortTy.level]

def lstep : PR 3 :=
  let key := PR.proj 0
  let tab := PR.proj 1
  let s := PR.proj 2
  let a := one first key
  let j := one second key
  let f := srcField a
  let touch := fun i => three tmLiftPR (f i) s j
  let old := fun i => priorPR key (pair (f i) j) tab
  let under := priorPR key (pair (f 1) (eqIf s (f 0) (inc j) j)) tab
  testTag a 0 a (testTag a 1 (src3 1 (f 0) (touch 1) (touch 2))
    (testTag a 2 (src3 2 (f 0) (touch 1) (touch 2))
    (testTag a 3 (src1 3 (old 0))
    (testTag a 4 (src2 4 (old 0) (old 1))
    (testTag a 5 (src2 5 (old 0) (old 1))
    (testTag a 6 (src2 6 (old 0) (old 1))
    (testTag a 7 (src2 7 (f 0) under) (src2 8 (f 0) under))))))))

def lmodel (key tab s : Nat) : Nat :=
  let y := decode key
  let a := y.1
  let j := y.2
  let p := decode (a-1)
  let f := inspectWord p.2
  let touch := fun i => run3 tmLiftPR (f i) s j
  let old := fun i => inspectWord tab (key-(encode (f i) j+1))
  let under := inspectWord tab (key-(encode (f 1) (if s=f 0 then j+1 else j)+1))
  if p.1=0 then a else if p.1=1 then node 1 [f 0,touch 1,touch 2]
  else if p.1=2 then node 2 [f 0,touch 1,touch 2]
  else if p.1=3 then node 3 [old 0]
  else if p.1=4 then node 4 [old 0,old 1]
  else if p.1=5 then node 5 [old 0,old 1]
  else if p.1=6 then node 6 [old 0,old 1]
  else if p.1=7 then node 7 [f 0,under] else node 8 [f 0,under]

theorem lrun (key tab s : Nat) : run3 lstep key tab s=lmodel key tab s := by
  unfold run3 lstep lmodel
  simp only [testTagRun,fieldRunSource,runOne,runFirst,runSecond,runThree,priorEval,runPair,
    runEq,runInc,src1Run,src2Run,src3Run,PR.eval]
  rfl

def LRel (s : SortTy) (key result : Nat) : Prop :=
  ∀ (a : Fm) (j : Nat), encode (form a) j=key → result=form (a.lift s j)

set_option linter.unusedSimpArgs false in
theorem liftLocal (s : SortTy) (key tab : Nat) (prior : OnTable (LRel s) key tab) :
    LRel s key (run3 lstep key tab s.level) := by
  intro a j eq
  subst key
  rw [lrun]
  have below (tag : Nat) (xs : List Nat) (b : Fm) (e : Nat)
      (parent : form a=node tag xs) (inRow : form b∈xs) (he : e≤1) :=
    prior _ (combinedKey _ _ j e (by rw [parent]; exact sourceSlack inRow) he) b (j+e) rfl
  have sortEq (x y : SortTy) : x.level=y.level ↔ x=y :=
    ⟨SortTy.level_injective,fun h => h ▸ rfl⟩
  cases a
  case all t a =>
    have p := below 7 [t.level,form a] a (if s=t then 1 else 0) rfl (by simp) (by split <;> omega)
    by_cases e : s=t <;> simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,sortEq,Fm.lift,under]
  case ex t a =>
    have p := below 8 [t.level,form a] a (if s=t then 1 else 0) rfl (by simp) (by split <;> omega)
    by_cases e : s=t <;> simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,sortEq,Fm.lift,under]
  case neg a =>
    have p := below 3 [form a] a 0 rfl (by simp) (by omega)
    simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,Fm.lift]
  case imp a b =>
    have p := below 4 [form a,form b] a 0 rfl (by simp) (by omega)
    have q := below 4 [form a,form b] b 0 rfl (by simp) (by omega)
    simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,Fm.lift]
  case and a b =>
    have p := below 5 [form a,form b] a 0 rfl (by simp) (by omega)
    have q := below 5 [form a,form b] b 0 rfl (by simp) (by omega)
    simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,Fm.lift]
  case or a b =>
    have p := below 6 [form a,form b] a 0 rfl (by simp) (by omega)
    have q := below 6 [form a,form b] b 0 rfl (by simp) (by omega)
    simp_all [lmodel,form,decodeNode,packVec,inspectVec,decoded,Fm.lift]
  all_goals simp [lmodel,form,decodeNode,packVec,inspectVec,decoded,Fm.lift,tmLiftExact]

def fullLiftPR : PR 3 := two (appendAt lstep) (pair (.proj 0) (.proj 2)) (.proj 1)

theorem fullLiftExact (a : Fm) (s : SortTy) (j : Nat) :
    run3 fullLiftPR (form a) s.level j = form (a.lift s j) := by
  unfold run3 fullLiftPR
  rw [runTwo,runPair]
  exact courseAtExact lstep s.level (LRel s) (liftLocal s) _ a j rfl

def liftVectorPR : PR 2 :=
  mapVec (three fullLiftPR (.proj 0) (.proj 1) .zero)

def seqLiftPR : PR 2 :=
  let frame := PR.proj 0
  let s := PR.proj 1
  pushPR (two liftVectorPR (field frame 0) s)
    (pushPR (two liftVectorPR (field frame 1) s) .zero)

theorem vecLiftExact (a : List Fm) (s : SortTy) :
    test liftVectorPR (vec (a.map form)) s.level = vec ((a.map (Fm.lift s 0)).map form) := by
  rw [liftVectorPR,mapVecExact,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a h
  change test (three fullLiftPR (.proj 0) (.proj 1) .zero) (form a) s.level = _
  unfold test
  rw [runThree]
  exact fullLiftExact a s 0

theorem seqLiftExact (q : Seq) (s : SortTy) :
    test seqLiftPR (seq q) s.level=seq (q.lift s 0) := by
  unfold test seqLiftPR
  rw [runPush,runPush,runTwo,runTwo,fieldRun,fieldRun]
  change encode (test liftVectorPR (inspectWord (seq q) 0) s.level)
    (encode (test liftVectorPR (inspectWord (seq q) 1) s.level) 0+1)+1 = _
  simp only [seq,packVec,inspectVec,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    vecLiftExact,Seq.lift]
  rfl

#print axioms fullLiftExact
#print axioms seqLiftExact
end StockIndexedSourcePRLift

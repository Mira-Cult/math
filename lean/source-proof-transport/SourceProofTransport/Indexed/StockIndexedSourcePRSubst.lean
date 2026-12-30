import SourceProofTransport.Indexed.StockIndexedSourcePRNumTransform
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRSubst
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedPRRawPlug (triGap combinedKey)
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun packVec levelPR levelExact)
open StockIndexedSourcePRNumTransform (buildNode src1 src2 src1Run src2Run shiftTmPR shiftTmExact substNPR substNExact)
open StockIndexedSourceSubstCounters (subst shiftTm bump witnessExact)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node number term form decodeNode encodedArgSmaller)
open Aperture.KB (pack)

def termStep (operand sort k w : PR 4) : PR 4 :=
  let id := srcField operand 1
  let q := srcField operand 0
  let returned :=
    chooseZero sort
      (testTag w 0 (src1 0 (two substNPR q (pair k (srcField w 0)))) operand) operand
  let chosen :=
    eqIf id k w
      (chooseZero (sub id k) operand (src2 1 q (one pred id)))
  testTag operand 0 returned (eqIf (inc q) sort chosen operand)

def termSubPR : PR 4 := termStep (.proj 0) (.proj 1) (.proj 2) (.proj 3)

def run4 (p : PR 4) (a b c d : Nat) := p.eval (cons a (cons b (cons c (cons d Fin.elim0))))

def four {n : Nat} (p : PR 4) (a b c d : PR n) : PR n :=
  .comp p (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))))

theorem runFour {n : Nat} (p : PR 4) (a b c d : PR n) (args : Fin n → Nat) :
    (four p a b c d).eval args = run4 p (a.eval args) (b.eval args) (c.eval args) (d.eval args) := by
  unfold four run4
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro m
  refine Fin.cases rfl ?_ m
  intro p
  exact Fin.cases rfl (fun v => Fin.elim0 v) p

theorem c4a (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (0 : Fin 4)=a := rfl
theorem c4b (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (1 : Fin 4)=b := rfl
theorem c4c (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (2 : Fin 4)=c := rfl
theorem c4d (a b c d : Nat) : cons a (cons b (cons c (cons d Fin.elim0))) (3 : Fin 4)=d := rfl

set_option linter.unusedSimpArgs false in
theorem termSubExact (a w : Tm) (s : SortTy) (k : Nat) :
    run4 termSubPR (term a) s.level k (term w)=term (Tm.subst s k w a) := by
  cases a with
  | num a =>
    cases s <;> cases w <;> simp [run4,termSubPR,termStep,testTagRun,fieldRunSource,runChoose,
      src1Run,runEq,runTwo,runPair,term,decodeNode,packVec,inspectVec,PR.eval,c4a,c4b,c4c,c4d,substNExact,Tm.subst,SortTy.level]
  | setVar el i =>
    have cmp : el.level+1=s.level ↔ s = .set el := by
      constructor
      · intro h; exact SortTy.level_injective h.symm
      · rintro rfl; rfl
    by_cases whole : s = .set el
    · subst s
      by_cases eq : i=k <;> by_cases less : k<i <;>
        simp [run4,termSubPR,termStep,testTagRun,fieldRunSource,runChoose,runSub,runOne,runPred,runInc,
          src2Run,runEq,term,decodeNode,packVec,inspectVec,PR.eval,c4a,c4b,c4c,c4d,Tm.subst,SortTy.level,eq,less,
          Nat.sub_eq_zero_iff_le,Nat.not_le.mpr,Nat.le_of_not_gt] <;> try (have more : ¬i≤k := by omega; simp [more])
    · simp [run4,termSubPR,termStep,testTagRun,fieldRunSource,runInc,runEq,term,decodeNode,packVec,
        inspectVec,PR.eval,c4a,c4b,c4c,c4d,Tm.subst,cmp,whole]

def src3 {n : Nat} (tag : Nat) (a b c : PR n) : PR n :=
  buildNode tag (pushPR a (pushPR b (pushPR c .zero)))

theorem src3Run {n : Nat} (tag : Nat) (a b c : PR n) (args : Fin n → Nat) :
    (src3 tag a b c).eval args=node tag [a.eval args,b.eval args,c.eval args] := by
  rw [src3,buildNode,runInc,runPair,constantExact,runPush,runPush,runPush]
  simp [node,packVec,vec,PR.eval]

def codeKey (a k m : Nat) : Nat := encode (encode a k) m

theorem innerSlack (a b k e : Nat) (small : a+1<b) (off : e≤1) (positive : 0<a) :
    encode a (k+e)+1<encode b k := by
  have q := triGap (a+(k+e)) (b+k) (by omega)
  unfold encode
  omega

theorem keyDescent (a b k m e f : Nat) (small : a+1<b) (he : e≤1) (hf : f≤1) (positive : 0<a) :
    codeKey a (k+e) (m+f) < codeKey b k m :=
  combinedKey _ _ m f (innerSlack a b k e small he positive) hf

theorem sourceSlack {tag : Nat} {xs : List Nat} {x : Nat} (m : x ∈ xs) :
    x+1<node tag xs := by
  have small := encodedArgSmaller m
  have wide := leEncodeRight tag (pack xs)
  unfold node
  omega

def fstep : PR 3 :=
  let ky := PR.proj 0
  let tab := PR.proj 1
  let cfg := PR.proj 2
  let km := one first ky
  let a := one first km
  let k := one second km
  let m := one second ky
  let s := one first cfg
  let w := one second cfg
  let w' := two shiftTmPR w m
  let f := srcField a
  let touch := fun i => four termSubPR (f i) s k w'
  let old := fun i => priorPR ky (pair (pair (f i) k) m) tab
  let next := fun x t n => eqIf x t (inc n) n
  let under := priorPR ky (pair (pair (f 1) (next s (f 0) k)) (next (levelPR w) (f 0) m)) tab
  testTag a 0 a (testTag a 1 (src3 1 (f 0) (touch 1) (touch 2))
    (testTag a 2 (src3 2 (f 0) (touch 1) (touch 2))
    (testTag a 3 (src1 3 (old 0))
    (testTag a 4 (src2 4 (old 0) (old 1))
    (testTag a 5 (src2 5 (old 0) (old 1))
    (testTag a 6 (src2 6 (old 0) (old 1))
    (testTag a 7 (src2 7 (f 0) under) (src2 8 (f 0) under))))))))

def fmodel (key tab cfg : Nat) : Nat :=
  let x := decode key
  let y := decode x.1
  let a := y.1
  let k := y.2
  let m := x.2
  let par := decode cfg
  let s := par.1
  let w := par.2
  let w' := test shiftTmPR w m
  let p := decode (a-1)
  let f := inspectWord p.2
  let touch := fun i => run4 termSubPR (f i) s k w'
  let old := fun i => inspectWord tab (key-(codeKey (f i) k m+1))
  let next := fun x t n => if x=t then n+1 else n
  let under := inspectWord tab (key-(codeKey (f 1) (next s (f 0) k)
    (next (Aperture.Code.unary (levelPR (.proj 0)) w) (f 0) m)+1))
  if p.1=0 then a else if p.1=1 then node 1 [f 0,touch 1,touch 2]
  else if p.1=2 then node 2 [f 0,touch 1,touch 2]
  else if p.1=3 then node 3 [old 0]
  else if p.1=4 then node 4 [old 0,old 1]
  else if p.1=5 then node 5 [old 0,old 1]
  else if p.1=6 then node 6 [old 0,old 1]
  else if p.1=7 then node 7 [f 0,under] else node 8 [f 0,under]

theorem model (key tab cfg : Nat) : run3 fstep key tab cfg=fmodel key tab cfg := by
  unfold run3 fstep fmodel codeKey Aperture.Code.unary
  simp only [testTagRun,fieldRunSource,runOne,runFirst,runSecond,runTwo,runFour,priorEval,runPair,
    runEq,runInc,src1Run,src2Run,src3Run,StockIndexedSourcePRScope.levelRun,PR.eval]
  rfl

def FRel (s : SortTy) (w : Tm) (key r : Nat) : Prop :=
  ∀ (a : Fm) (k m : Nat), codeKey (form a) k m=key → r=form (subst s w k m a)

set_option linter.unusedSimpArgs false in
theorem fLocal (s : SortTy) (w : Tm) (key tab : Nat) (prior : OnTable (FRel s w) key tab) :
    FRel s w key (run3 fstep key tab (encode s.level (term w))) := by
  intro a k m same
  subst key
  rw [model]
  have below (tag : Nat) (xs : List Nat) (b : Fm) (e f : Nat)
      (parent : form a=node tag xs) (inRow : form b∈xs) (he : e≤1) (hf : f≤1) :=
    prior _ (keyDescent (form b) (form a) k m e f
      (by rw [parent]; exact sourceSlack inRow) he hf
      (by cases b <;> exact Nat.succ_pos _)) b (k+e) (m+f) rfl
  have wl : Aperture.Code.unary (levelPR (.proj 0)) (term w)=w.ty.level :=
    levelExact (.proj 0) (cons (term w) Fin.elim0) w rfl
  have sortEq (x y : SortTy) : x.level=y.level ↔ x=y :=
    ⟨SortTy.level_injective,fun h => h ▸ rfl⟩
  cases a
  case all t a =>
    have p := below 7 [t.level,form a] a (if s=t then 1 else 0) (if w.ty=t then 1 else 0)
      rfl (by simp) (by split <;> omega) (by split <;> omega)
    by_cases e : s=t <;> by_cases f : w.ty=t <;>
      simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,wl,sortEq,subst,bump]
  case ex t a =>
    have p := below 8 [t.level,form a] a (if s=t then 1 else 0) (if w.ty=t then 1 else 0)
      rfl (by simp) (by split <;> omega) (by split <;> omega)
    by_cases e : s=t <;> by_cases f : w.ty=t <;>
      simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,wl,sortEq,subst,bump]
  case neg a =>
    have p := below 3 [form a] a 0 0 rfl (by simp) (by omega) (by omega)
    simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,subst]
  case imp a b =>
    have p := below 4 [form a,form b] a 0 0 rfl (by simp) (by omega) (by omega)
    have q := below 4 [form a,form b] b 0 0 rfl (by simp) (by omega) (by omega)
    simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,subst]
  case and a b =>
    have p := below 5 [form a,form b] a 0 0 rfl (by simp) (by omega) (by omega)
    have q := below 5 [form a,form b] b 0 0 rfl (by simp) (by omega) (by omega)
    simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,subst]
  case or a b =>
    have p := below 6 [form a,form b] a 0 0 rfl (by simp) (by omega) (by omega)
    have q := below 6 [form a,form b] b 0 0 rfl (by simp) (by omega) (by omega)
    simp_all [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,subst]
  all_goals simp [fmodel,form,decodeNode,packVec,inspectVec,codeKey,decoded,subst,shiftTmExact,termSubExact]

def fullSubPR : PR 4 :=
  let a := PR.proj 0
  let s := PR.proj 1
  let k := PR.proj 2
  let w := PR.proj 3
  two (appendAt fstep) (pair (pair a k) .zero) (pair s w)

theorem fullSubExact (a : Fm) (s : SortTy) (k : Nat) (w : Tm) :
    run4 fullSubPR (form a) s.level k (term w)=form (a.subst s k w) := by
  unfold run4 fullSubPR
  rw [runTwo,runPair,runPair,runPair]
  change test (appendAt fstep) (codeKey (form a) k 0) (encode s.level (term w)) = _
  rw [courseAtExact fstep (encode s.level (term w)) (FRel s w) (fLocal s w) _ a k 0 rfl,
    StockIndexedSourceSubstCounters.substExact,StockIndexedSourceSubstCounters.shiftTmZero]

#print axioms fullSubExact
end StockIndexedSourcePRSubst

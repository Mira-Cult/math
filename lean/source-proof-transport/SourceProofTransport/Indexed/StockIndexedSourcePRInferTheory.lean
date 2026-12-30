import SourceProofTransport.Indexed.StockIndexedSourcePRTermCheck
import SourceProofTransport.Indexed.StockIndexedSourcePRNumTransform
import SourceProofTransport.Indexed.StockIndexedSourcePREquality
import SourceProofTransport.Indexed.StockIndexedSourcePRContext

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRInferTheory
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun packVec)
open StockIndexedSourcePRContext (pushExact)
open StockIndexedSourcePRWell (wfPR wfFromWord)
open StockIndexedSourcePRTermCheck (allowed allowedExact termHasPR termHasExact)
open StockIndexedSourcePRNumTransform (buildNode src1 src2 src1Run src2Run)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof form term number node seq decodeNode ax)

def four {n : Nat} (q : PR 4) (a b c d : PR n) : PR n :=
  .comp q (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))))

def run4 (q : PR 4) (a b c d : Nat) : Nat := q.eval (cons a (cons b (cons c (cons d Fin.elim0))))

theorem runFour {n : Nat} (q : PR 4) (a b c d : PR n) (args : Fin n → Nat) :
    (four q a b c d).eval args = run4 q (a.eval args) (b.eval args) (c.eval args) (d.eval args) := by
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

def src3 {n : Nat} (tag : Nat) (a b c : PR n) : PR n :=
  buildNode tag (pushPR a (pushPR b (pushPR c .zero)))

theorem src3Run {n : Nat} (tag : Nat) (a b c : PR n) (args : Fin n → Nat) :
    (src3 tag a b c).eval args=node tag [a.eval args,b.eval args,c.eval args] := by
  rw [src3,buildNode,runInc,runPair,constantExact,runPush,runPush,runPush]
  simp [node,packVec,vec,PR.eval]

def seqPR {n : Nat} (a b : PR n) : PR n :=
  pushPR a (pushPR b .zero)
def right {n : Nat} (f : PR n) : PR n := seqPR .zero (pushPR f .zero)

theorem seqRun {n : Nat} (a b : PR n) (args : Fin n → Nat) :
    (seqPR a b).eval args=vec [a.eval args,b.eval args] := by rw [seqPR,runPush,runPush]; rfl

theorem rightRun {n : Nat} (f : PR n) (args : Fin n → Nat) :
    (right f).eval args=vec [0,vec [f.eval args]] := by rw [right,seqRun,runPush]; rfl


-- Closed constants use a typed syntax circuit, not a unary PR term
-- of size equal to the (very large) raw paired code.
def litNode {n : Nat} (t : Nat) (args : List (PR n)) : PR n :=
  buildNode t (args.foldr pushPR .zero)

theorem litArgsExact {n : Nat} (args : List (PR n)) (g : Fin n → Nat) :
    (args.foldr pushPR .zero).eval g=vec (args.map (fun p => p.eval g)) := by
  induction args with
  | nil => rfl
  | cons a r ih => simp [List.foldr,runPush,ih,vec]

theorem litNodeExact {n : Nat} (t : Nat) (args : List (PR n)) (g : Fin n → Nat) :
    (litNode t args).eval g=node t (args.map (fun p => p.eval g)) := by
  rw [litNode,buildNode,runInc,runPair,constantExact,litArgsExact]
  simp [node,packVec]

def numConst {n : Nat} : NumTm → PR n
  | .var i => litNode 0 [constant i]
  | .zero => litNode 1 []
  | .succ a => litNode 2 [numConst a]
  | .add a b => litNode 3 [numConst a,numConst b]
  | .mul a b => litNode 4 [numConst a,numConst b]

theorem numConstExact {n : Nat} (a : NumTm) (g : Fin n → Nat) :
    (numConst a).eval g=number a := by
  induction a <;> simp_all [numConst,number,litNodeExact,constantExact]

def tmConst {n : Nat} : Tm → PR n
  | .num a => litNode 0 [numConst a]
  | .setVar s i => litNode 1 [constant s.level,constant i]

theorem tmConstExact {n : Nat} (a : Tm) (g : Fin n → Nat) :
    (tmConst a).eval g=term a := by
  cases a <;> simp [tmConst,term,litNodeExact,constantExact,numConstExact]

def fmConst {n : Nat} : Fm → PR n
  | .bot => litNode 0 []
  | .eq s a b => litNode 1 [constant s.level,tmConst a,tmConst b]
  | .mem s a b => litNode 2 [constant s.level,tmConst a,tmConst b]
  | .neg a => litNode 3 [fmConst a]
  | .imp a b => litNode 4 [fmConst a,fmConst b]
  | .and a b => litNode 5 [fmConst a,fmConst b]
  | .or a b => litNode 6 [fmConst a,fmConst b]
  | .all s a => litNode 7 [constant s.level,fmConst a]
  | .ex s a => litNode 8 [constant s.level,fmConst a]

theorem fmConstExact {n : Nat} (a : Fm) (g : Fin n → Nat) :
    (fmConst a).eval g=form a := by
  induction a <;> simp_all [fmConst,form,litNodeExact,constantExact,tmConstExact]

def var0PR {n : Nat} (s : PR n) : PR n :=
  chooseZero s (tmConst (.num (.var 0))) (src2 1 (one pred s) .zero)

theorem var0Exact {n : Nat} (s : PR n) (args : Fin n → Nat) (sort : SortTy)
    (h : s.eval args=sort.level) : (var0PR s).eval args=term (Tm.var0 sort) := by
  cases sort <;> simp [var0PR,runChoose,h,SortTy.level,tmConstExact,src2Run,runOne,runPred,
    Tm.var0,term,PR.eval]

def iffPR {n : Nat} (a b : PR n) : PR n :=
  src2 5 (src2 4 a b) (src2 4 b a)

def extPR {n : Nat} (s : PR n) : PR n :=
  let Set := inc s
  let X := src2 1 s (inc .zero)
  let Y := src2 1 s .zero
  let u := var0PR s
  let members := src2 7 s (iffPR (src3 2 s u X) (src3 2 s u Y))
  src2 7 Set (src2 7 Set (src2 4 members (src3 1 Set X Y)))

theorem extExact {n : Nat} (s : PR n) (args : Fin n → Nat) (S : SortTy) (h : s.eval args=S.level) :
    (extPR s).eval args=form (extFormula S) := by
  have v := var0Exact s args S h
  simp [extPR,iffPR,src2Run,src3Run,runInc,PR.eval,h,v,form,term,Fm.iff,extFormula,SortTy.level]

def paPR {n : Nat} (a : PR n) : PR n :=
  eqIf a .zero (fmConst (PAAxiom.succNeZero.formula))
    (eqIf a (constant 1) (fmConst (PAAxiom.succInj.formula))
    (eqIf a (constant 2) (fmConst (PAAxiom.addZero.formula))
    (eqIf a (constant 3) (fmConst (PAAxiom.addSucc.formula))
    (eqIf a (constant 4) (fmConst (PAAxiom.mulZero.formula))
      (fmConst (PAAxiom.mulSucc.formula))))))

theorem paExact {n : Nat} (v : PR n) (args : Fin n → Nat) (a : PAAxiom)
    (h : v.eval args=ax a) : (paPR v).eval args=form a.formula := by
  cases a <;> simp [paPR,runEq,constantExact,fmConstExact,h,ax,PR.eval]

def strict {n : Nat} (condition output : PR n) : PR n :=
  eqIf condition (inc .zero) output .zero

def theoryPR (liftFm : PR 3) (substFm : PR 4) : PR 2 :=
  let p := PR.proj 0
  let c := PR.proj 1
  let a := srcField p 0
  let b := srcField p 1
  let d := srcField p 2
  let e := srcField p 3
  let push := fun s => one StockIndexedSourcePRContext.pushPR (pair c s)
  let wf := fun f s => two wfPR f (push s)
  let has := fun t s => three termHasPR t s c
  let comp := strict (allowed (inc a) c) (strict (wf b a)
    (right (src2 8 (inc a) (src2 7 a (iffPR (src3 2 a (var0PR a) (src2 1 a .zero))
      (three liftFm b (inc a) .zero))))))
  let ext := strict (allowed (inc a) c) (right (extPR a))
  let ind := strict (allowed .zero c) (strict (wf a .zero)
    (right (src2 4
      (four substFm a .zero .zero (tmConst (.num .zero)))
      (src2 4
        (src2 7 .zero (src2 4 a (four substFm (three liftFm a .zero (inc .zero)) .zero .zero
          (tmConst (.num (.succ (.var 0)))))))
        (src2 7 .zero a)))))
  let refl := strict (allowed a c) (strict (has b a) (right (src3 1 a b b)))
  let move := strict (allowed a c) (strict (has b a) (strict (has d a) (strict (wf e a)
    (seqPR (pushPR (src3 1 a b d) (pushPR (four substFm e a .zero b) .zero))
      (pushPR (four substFm e a .zero d) .zero)))))
  let pa := strict (allowed .zero c) (right (paPR a))
  testTag p 23 comp (testTag p 24 ext (testTag p 25 ind (testTag p 26 refl
    (testTag p 27 move (testTag p 28 pa .zero)))))

def wordSeq : Option Seq → Nat
  | none => 0
  | some q => seq q

def Theoretical : Pf → Prop
  | .comp .. | .ext .. | .ind .. | .eqRefl .. | .eqSubst .. | .pa .. => True
  | _ => False

def LiftCode (p : PR 3) : Prop :=
  ∀ (a : Fm) (s : SortTy) (j : Nat), run3 p (form a) s.level j = form (a.lift s j)

def SubstCode (p : PR 4) : Prop :=
  ∀ (a : Fm) (s : SortTy) (j : Nat) (w : Tm), run4 p (form a) s.level j (term w) = form (a.subst s j w)

theorem arg2a (a b : Nat) : cons a (cons b Fin.elim0) (0 : Fin 2)=a := rfl
theorem arg2b (a b : Nat) : cons a (cons b Fin.elim0) (1 : Fin 2)=b := rfl

def rawAllow (s c : Nat) : Nat :=
  if s+1 ≤ Aperture.Code.unary StockIndexedUnifiedPRRawRoles.lenPR c then 1 else 0

theorem allowRun {n : Nat} (s c : PR n) (args : Fin n → Nat) :
    (allowed s c).eval args=rawAllow (s.eval args) (c.eval args) := by
  rw [allowed,runChoose,runSub,runInc,runOne]
  change (if s.eval args+1-Aperture.Code.unary StockIndexedUnifiedPRRawRoles.lenPR (c.eval args)=0 then _ else _) = _
  simp [rawAllow,Nat.sub_eq_zero_iff_le,runInc,PR.eval]

theorem rawAllowExact (s : SortTy) (c : Ctx) : rawAllow s.level (vec c)=(c.allows s).toNat := by
  rw [rawAllow,StockIndexedUnifiedPRRawRoles.lenExact]
  by_cases h : s.level<c.length <;> simp [Ctx.allows,h,Nat.succ_le_iff]

def vcode (s : Nat) := Aperture.Code.unary (var0PR (.proj 0)) s
def excode (s : Nat) := Aperture.Code.unary (extPR (.proj 0)) s
def pacode (a : Nat) := Aperture.Code.unary (paPR (.proj 0)) a

theorem vcodeExact (s : SortTy) : vcode s.level=term (Tm.var0 s) := var0Exact (.proj 0) _ _ rfl
theorem excodeExact (s : SortTy) : excode s.level=form (extFormula s) := extExact (.proj 0) _ _ rfl
theorem pacodeExact (a : PAAxiom) : pacode (ax a)=form a.formula := paExact (.proj 0) _ _ rfl

theorem var0Run {n : Nat} (s : PR n) (g : Fin n → Nat) :
    (var0PR s).eval g=vcode (s.eval g) := by
  unfold vcode Aperture.Code.unary var0PR
  simp only [runChoose,tmConstExact,src2Run,runOne,runPred,PR.eval]
  rfl

theorem extRun {n : Nat} (s : PR n) (g : Fin n → Nat) :
    (extPR s).eval g=excode (s.eval g) := by
  unfold excode Aperture.Code.unary extPR iffPR
  simp only [src2Run,src3Run,runInc,var0Run,PR.eval]
  rfl

theorem paRun {n : Nat} (s : PR n) (g : Fin n → Nat) :
    (paPR s).eval g=pacode (s.eval g) := by
  unfold pacode Aperture.Code.unary paPR
  simp only [runEq,constantExact,fmConstExact,PR.eval]
  rfl

def cseq (a b : List Nat) : Nat := vec [vec a,vec b]

def model (liftFm : PR 3) (substFm : PR 4) (p c : Nat) : Nat :=
  let d := decode (p-1)
  let f := inspectWord d.2
  let a := f 0
  let b := f 1
  let q := f 2
  let e := f 3
  let allow := fun s => rawAllow s c=1
  let wf := fun body s => test wfPR body (Aperture.Code.unary StockIndexedSourcePRContext.pushPR (encode c s))=1
  let has := fun t s => run3 termHasPR t s c=1
  let bs := fun t s j w => run4 substFm t s j w
  let xif := fun a b => node 5 [node 4 [a,b],node 4 [b,a]]
  let next := term (.num (.succ (.var 0)))
  if d.1=23 then
    if allow (a+1) then if wf b a then
      cseq [] [node 8 [a+1,node 7 [a,xif (node 2 [a,vcode a,node 1 [a,0]]) (run3 liftFm b (a+1) 0)]]]
    else 0 else 0
  else if d.1=24 then if allow (a+1) then cseq [] [excode a] else 0
  else if d.1=25 then
    if allow 0 then if wf a 0 then
      cseq [] [node 4 [bs a 0 0 (term (.num .zero)),node 4
        [node 7 [0,node 4 [a,bs (run3 liftFm a 0 1) 0 0 next]],node 7 [0,a]]]]
    else 0 else 0
  else if d.1=26 then if allow a then if has b a then cseq [] [node 1 [a,b,b]] else 0 else 0
  else if d.1=27 then if allow a then if has b a then if has q a then if wf e a then
    cseq [node 1 [a,b,q],bs e a 0 b] [bs e a 0 q] else 0 else 0 else 0 else 0
  else if d.1=28 then if allow 0 then cseq [] [pacode a] else 0 else 0

set_option maxHeartbeats 1200000 in
theorem modelExact (lift : PR 3) (subst : PR 4) (p c : Nat) :
    test (theoryPR lift subst) p c=model lift subst p c := by
  unfold test theoryPR model iffPR strict cseq
  simp only [testTagRun,fieldRunSource,runEq,runInc,runTwo,runOne,runPair,runThree,runFour,
    rightRun,seqRun,runPush,src2Run,src3Run,tmConstExact,allowRun,var0Run,extRun,paRun,PR.eval,arg2a,arg2b]
  rfl

set_option linter.unusedSimpArgs false in
theorem theoryExact (liftFm : PR 3) (substFm : PR 4) (lift : LiftCode liftFm) (subst : SubstCode substFm)
    (c : Ctx) (p : Pf) (h : Theoretical p) :
    test (theoryPR liftFm substFm) (proof p) (vec c)=wordSeq (infer c p) := by
  rw [modelExact]
  have aw (s : SortTy) : Aperture.Code.unary StockIndexedSourcePRContext.pushPR (encode (vec c) s.level)=
      vec (c.push s) := pushExact c s.level
  have awNat : Aperture.Code.unary StockIndexedSourcePRContext.pushPR (encode (vec c) 0)=
      vec (c.push .nat) := aw .nat
  have cmp (s : SortTy) : rawAllow s.level (vec c)=1 ↔ c.allows s=true := by
    rw [rawAllowExact]
    cases c.allows s <;> decide
  have cmpSet (s : SortTy) : rawAllow (s.level+1) (vec c)=1 ↔ c.allows (.set s)=true := cmp (.set s)
  have cmpNat : rawAllow 0 (vec c)=1 ↔ c.allows .nat=true := cmp .nat
  have liftSet (a : Fm) (s : SortTy) :
      run3 liftFm (form a) (s.level+1) 0=form (a.lift (.set s) 0) := lift a (.set s) 0
  have liftNat (a : Fm) : run3 liftFm (form a) 0 1=form (a.lift .nat 1) := lift a .nat 1
  have subNat (a : Fm) (t : Tm) : run4 substFm (form a) 0 0 (term t)=form (a.subst .nat 0 t) :=
    subst a .nat 0 t
  unfold LiftCode at lift
  unfold SubstCode at subst
  have eqs (q : Seq) : seq q=cseq (q.ant.map form) (q.suc.map form) := by
    simp [seq,cseq,packVec]
  cases p <;> try contradiction
  all_goals
    simp only [model,proof,decodeNode,packVec,inspectVec,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some]
  all_goals
    simp [model,proof,decodeNode,packVec,inspectVec,wordSeq,infer,eqs,cseq,compFormula,specFormula,
      indFormula,Fm.substSucc,cmp,cmpSet,cmpNat,aw,awNat,wfFromWord,termHasExact,lift,liftSet,liftNat,subst,subNat,
      vcodeExact,excodeExact,pacodeExact,form,Fm.iff,SortTy.level]
  all_goals
    try (split <;> simp_all [wordSeq,seq,packVec,cseq,form,term,indFormula,compFormula,SortTy.level])
  all_goals try (split <;> simp_all [wordSeq,seq,packVec,cseq,form,term,indFormula,compFormula,SortTy.level])
  all_goals try (split <;> simp_all [wordSeq,seq,packVec,cseq,form,term,indFormula,compFormula,SortTy.level])
  all_goals split <;> simp_all [wordSeq,seq,packVec,cseq,form,term,indFormula,compFormula,SortTy.level]

#print axioms extExact
#print axioms theoryExact
end StockIndexedSourcePRInferTheory

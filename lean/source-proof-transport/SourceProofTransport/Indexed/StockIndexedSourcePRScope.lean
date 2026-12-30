import SourceProofTransport.Indexed.StockIndexedSourceScopeDemand
import SourceProofTransport.Calculus.GentzenRigidSourceCodes
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles
import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRScope
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedSourceScopeDemand
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRRawRoles (big bigEval lenPR lenExact)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node number term form decodeNode)
open Aperture.KB (pack)

theorem packVec (xs : List Nat) : pack xs = vec xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change encode x (pack xs)+1 = encode x (vec xs)+1
    rw [ih]

def srcTag {n : Nat} (c : PR n) : PR n := one first (one pred c)
def srcField {n : Nat} (c : PR n) (j : Nat) : PR n := field (one second (one pred c)) j

theorem tagRun {n : Nat} (c : PR n) (args : Fin n → Nat) :
    (srcTag c).eval args = (decode (c.eval args-1)).1 := by rw [srcTag,runOne,runFirst,runOne,runPred]

theorem fieldRunSource {n : Nat} (c : PR n) (j : Nat) (args : Fin n → Nat) :
    (srcField c j).eval args = inspectWord (decode (c.eval args-1)).2 j := by
  rw [srcField,fieldRun,runOne,runSecond,runOne,runPred]

def testTag {n : Nat} (c : PR n) (tag : Nat) (yes no : PR n) : PR n :=
  eqIf (srcTag c) (StockIndexedUnifiedPRPaintThin.constant tag) yes no

theorem testTagRun {n : Nat} (c : PR n) (tag : Nat) (yes no : PR n) (args : Fin n → Nat) :
    (testTag c tag yes no).eval args =
      if (decode (c.eval args-1)).1=tag then yes.eval args else no.eval args := by
  rw [testTag,runEq,tagRun,StockIndexedUnifiedPRPaintThin.constantExact]

def natStep : PR 2 :=
  let c := PR.proj 0
  let t := PR.proj 1
  let a := srcField c 0
  let b := srcField c 1
  let h := priorPR c a t
  testTag c 0 (inc a) (testTag c 1 .zero (testTag c 2 h (big h (priorPR c b t))))

def NatRel (w v : Nat) : Prop := ∀ a : NumTm, number a = w → v=(num a).depth 0

theorem natModel (c t : Nat) :
    test natStep c t =
      let pair := decode (c-1)
      let a := inspectWord pair.2 0
      let x := inspectWord t (c-(a+1))
      if pair.1=0 then a+1 else if pair.1=1 then 0 else if pair.1=2 then x else
      max x (inspectWord t (c-(inspectWord pair.2 1+1))) := by
  unfold test natStep
  simp only [testTagRun,runInc,fieldRunSource,PR.eval,priorEval,bigEval]
  rfl

set_option linter.unusedSimpArgs false in
theorem natLocal (w t : Nat) (sub : OnTable NatRel w t) : NatRel w (test natStep w t) := by
  intro a e
  subst w
  rw [natModel]
  have below (j : Nat) (xs : List Nat) (c : NumTm)
      (eq : number a = node j xs) (inA : number c ∈ xs) := by
    have lt : number c < number a := by rw [eq]; exact Aperture.Tier.RigidLazyCompiler.SourceCodes.nodeArgSmaller inA
    simpa only [eq] using sub _ lt c rfl
  cases a
  case succ u =>
    have h := below 2 [number u] u rfl (by simp)
    simpa [number,decodeNode,packVec,inspectVec,num] using h
  case add a b =>
    have ha := below 3 [number a,number b] a rfl (by simp)
    have hb := below 3 [number a,number b] b rfl (by simp)
    simp [number,decodeNode,packVec,inspectVec,num,both,ha,hb]
  case mul a b =>
    have ha := below 4 [number a,number b] a rfl (by simp)
    have hb := below 4 [number a,number b] b rfl (by simp)
    simp [number,decodeNode,packVec,inspectVec,num,both,ha,hb]
  all_goals simp [number,decodeNode,packVec,inspectVec,num,sort,var,SortTy.level]

def natPR : PR 1 := appendPR natStep

theorem natFromWord (a : NumTm) : Aperture.Code.unary natPR (number a) = (num a).depth 0 :=
  courseCorrect natStep NatRel natLocal _ a rfl

def levelPR {n : Nat} (m : PR n) : PR n :=
  testTag m 0 .zero (inc (srcField m 0))

theorem levelExact {n : Nat} (w : PR n) (args : Fin n → Nat) (a : Tm)
    (word : w.eval args=term a) : (levelPR w).eval args=a.ty.level := by
  cases a <;> simp [levelPR,testTagRun,word,term,decodeNode,runInc,fieldRunSource,packVec,inspectVec,Tm.ty,SortTy.level,PR.eval]

def coord (mode : Nat) (req : Need) : Nat :=
  if mode=0 then req.tagged.toNat else if mode=1 then req.width else req.depth (mode-2)

def termPR {n : Nat} (w mode : PR n) : PR n :=
  let lev := levelPR w
  let defDepth := testTag w 0 (one natPR (srcField w 0)) (inc (srcField w 1))
  eqIf mode .zero (inc .zero)
    (eqIf mode (inc .zero) (inc lev)
      (eqIf mode (inc (inc lev)) defDepth .zero))

theorem numProfile (a : NumTm) :
    (num a).tagged=true ∧ (num a).width=1 ∧ ∀ j, j≠0 → (num a).depth j=0 := by
  induction a <;> simp_all [num,var,sort,both,SortTy.level]

set_option linter.unusedSimpArgs false in
theorem termExact {n : Nat} (w mode : PR n) (args : Fin n → Nat) (a : Tm)
    (word : w.eval args=term a) : (termPR w mode).eval args=coord (mode.eval args) (tm a) := by
  have lev := levelExact w args a word
  simp only [termPR,runEq,runInc,lev,PR.eval]
  cases a
  case num a =>
    obtain ⟨ok,width,support⟩ := numProfile a
    by_cases h0 : mode.eval args=0 <;> by_cases h1 : mode.eval args=1 <;>
      by_cases h2 : mode.eval args=2 <;>
      simp [h0,h1,h2,Tm.ty,SortTy.level,coord,tm,ok,width,testTagRun,word,
        term,decodeNode,packVec,inspectVec,runOne,fieldRunSource,natFromWord,PR.eval] <;>
      first | omega | exact (support _ (by omega)).symm
  case setVar s i =>
    by_cases h0 : mode.eval args=0 <;> by_cases h1 : mode.eval args=1 <;>
      by_cases h2 : mode.eval args=s.level+3 <;>
      simp [h0,h1,h2,Tm.ty,SortTy.level,coord,tm,var,testTagRun,word,term,decodeNode,
        packVec,inspectVec,runInc,fieldRunSource,Nat.add_assoc,PR.eval] <;>
      (have L : mode.eval args - 2 ≠ s.level + 1 := by omega
       simp [L])

theorem tmTag (a : Tm) : (tm a).tagged=true := by
  have n (a : NumTm) : (num a).tagged=true := by induction a <;> simp_all [num,var, sort,both]
  cases a <;> simp [tm,n,var]

def compareCoord {n : Nat} (a b m : PR n) : PR n :=
  chooseZero m (chooseZero a .zero b) (big a b)

def formStep : PR 3 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let m := PR.proj 2
  let a := srcField w 0
  let b := srcField w 1
  let c := srcField w 2
  let child := fun z => priorPR w z t
  let way := fun s l r =>
    chooseZero m
      (eqIf (levelPR b) l (eqIf (levelPR c) r (inc .zero) .zero) .zero)
      (eqIf m (inc .zero)
        (big (inc s) (big (termPR b m) (termPR c m)))
        (big (termPR b m) (termPR c m)))
  let scopeGate := chooseZero m (child b)
    (eqIf m (inc .zero) (big (inc a) (child b))
      (eqIf m (inc (inc a)) (one pred (child b)) (child b)))
  let join := compareCoord (child a) (child b) m
  testTag w 0 (chooseZero m (inc .zero) .zero)
    (testTag w 1 (way a a a) (testTag w 2 (way (inc a) a (inc a))
    (testTag w 3 (child a) (testTag w 4 join (testTag w 5 join (testTag w 6 join scopeGate))))))

def bits (a b : Nat) : Nat := if a=0 then 0 else b
def measureJoin (x y m : Nat) : Nat := if m=0 then bits x y else max x y

theorem compareCoordRun {n : Nat} (a b m : PR n) (args : Fin n → Nat) :
    (compareCoord a b m).eval args = measureJoin (a.eval args) (b.eval args) (m.eval args) := by
  rw [compareCoord,runChoose,runChoose,bigEval]
  rfl

theorem termRun {n : Nat} (w m : PR n) (args : Fin n → Nat) :
    (termPR w m).eval args = test (termPR (.proj 0) (.proj 1)) (w.eval args) (m.eval args) := by
  unfold test termPR levelPR
  simp only [testTagRun,runEq,runInc,runOne,fieldRunSource,PR.eval]
  rfl

def formModel (w t m : Nat) : Nat :=
  let p := decode (w-1)
  let f := inspectWord p.2
  let a := f 0
  let b := f 1
  let c := f 2
  let rd := fun x => inspectWord t (w-(x+1))
  let sx := fun x => Aperture.Code.unary (levelPR (.proj 0)) x
  let term := fun x => test (termPR (.proj 0) (.proj 1)) x m
  let way := fun s l r =>
    if m=0 then if sx b=l then if sx c=r then 1 else 0 else 0
    else if m=1 then max (s+1) (max (term b) (term c)) else max (term b) (term c)
  let scope := if m=0 then rd b else if m=1 then max (a+1) (rd b)
    else if m=a+2 then rd b-1 else rd b
  let join := measureJoin (rd a) (rd b) m
  if p.1=0 then if m=0 then 1 else 0
  else if p.1=1 then way a a a
  else if p.1=2 then way (a+1) a (a+1)
  else if p.1=3 then rd a
  else if p.1=4 then join else if p.1=5 then join else if p.1=6 then join else scope

theorem levelRun {n : Nat} (w : PR n) (args : Fin n → Nat) :
    (levelPR w).eval args = Aperture.Code.unary (levelPR (.proj 0)) (w.eval args) := by
  unfold levelPR Aperture.Code.unary
  simp only [testTagRun,runInc,fieldRunSource,PR.eval]
  rfl

set_option maxHeartbeats 1000000 in
theorem formRun (w t m : Nat) : StockIndexedUnifiedPRTableAt.run3 formStep w t m = formModel w t m := by
  unfold StockIndexedUnifiedPRTableAt.run3 formStep formModel
  simp only [testTagRun,runChoose,runEq,runInc,runOne,runPred,fieldRunSource,priorEval,
    levelRun,termRun,compareCoordRun,bigEval,PR.eval]
  rfl

theorem coordBoth (a b : Need) (m : Nat) :
    coord m (both a b) = measureJoin (coord m a) (coord m b) m := by
  by_cases h0 : m=0
  · subst m
    cases x : a.tagged <;> cases y : b.tagged <;> simp [coord,measureJoin,bits,both,x,y]
  · by_cases h1 : m=1 <;> simp [coord,measureJoin,both,h0,h1]

def FormRel (m w r : Nat) : Prop := ∀ a : Fm, form a=w → r=coord m (formula a)

set_option linter.unusedSimpArgs false in
theorem formLocal (m w t : Nat) (sub : OnTable (FormRel m) w t) :
    FormRel m w (StockIndexedUnifiedPRTableAt.run3 formStep w t m) := by
  intro a same
  subst w
  rw [formRun]
  have below (tag : Nat) (xs : List Nat) (b : Fm)
      (eq : form a=node tag xs) (seen : form b ∈ xs) := by
    have lt : form b < form a := by rw [eq]; exact Aperture.Tier.RigidLazyCompiler.SourceCodes.nodeArgSmaller seen
    simpa only [eq] using sub _ lt b rfl
  have level (a : Tm) : Aperture.Code.unary (levelPR (.proj 0)) (term a) = a.ty.level :=
    levelExact (.proj 0) (cons (term a) Fin.elim0) a rfl
  have te (a : Tm) (d : Nat) : test (termPR (.proj 0) (.proj 1)) (term a) d=coord d (tm a) :=
    termExact (.proj 0) (.proj 1) (cons (term a) (cons d Fin.elim0)) a rfl
  have compare (s z : SortTy) : s.level=z.level ↔ s=z := by
    constructor
    · intro h
      exact SortTy.level_injective h
    · intro h; rw [h]
  cases a
  case bot =>
    by_cases e : m=0 <;> by_cases e' : m=1 <;> simp [formModel,form,decodeNode,coord,formula,empty,e,e']
  case eq s x y =>
    by_cases hx : x.ty=s <;> by_cases hy : y.ty=s <;>
      by_cases e : m=0 <;> by_cases e' : m=1 <;>
      simp [formModel,form,decodeNode,packVec,inspectVec,formula,both,coord,sort,member,tag,
        e,e',level,te,tmTag,compare,hx,hy]
  case mem s x y =>
    have cmp : y.ty.level=s.level+1 ↔ y.ty=.set s := compare _ (.set s)
    by_cases hx : x.ty=s <;> by_cases hy : y.ty=.set s <;>
      by_cases e : m=0 <;> by_cases e' : m=1 <;>
      simp [formModel,form,decodeNode,packVec,inspectVec,formula,both,coord,sort,member,tag,
        e,e',level,te,tmTag,compare,cmp,hx,hy,SortTy.level]
  case neg b =>
    have h := below 3 [form b] b rfl (by simp)
    simpa [formModel,form,decodeNode,packVec,inspectVec,formula] using h
  case imp a b =>
    have h := below 4 [form a,form b] a rfl (by simp)
    have hh := below 4 [form a,form b] b rfl (by simp)
    simp [formModel,form,decodeNode,packVec,inspectVec,formula,coordBoth,h,hh]
  case and a b =>
    have h := below 5 [form a,form b] a rfl (by simp)
    have hh := below 5 [form a,form b] b rfl (by simp)
    simp [formModel,form,decodeNode,packVec,inspectVec,formula,coordBoth,h,hh]
  case or a b =>
    have h := below 6 [form a,form b] a rfl (by simp)
    have hh := below 6 [form a,form b] b rfl (by simp)
    simp [formModel,form,decodeNode,packVec,inspectVec,formula,coordBoth,h,hh]
  case all s a =>
    have h := below 7 [s.level,form a] a rfl (by simp)
    by_cases e : m=0 <;> by_cases e' : m=1 <;> by_cases e'' : m=s.level+2 <;>
      simp [formModel,form,decodeNode,packVec,inspectVec,formula,StockIndexedSourceScopeDemand.under,coord,e,e',e'',h] <;> omega
  case ex s a =>
    have h := below 8 [s.level,form a] a rfl (by simp)
    by_cases e : m=0 <;> by_cases e' : m=1 <;> by_cases e'' : m=s.level+2 <;>
      simp [formModel,form,decodeNode,packVec,inspectVec,formula,StockIndexedSourceScopeDemand.under,coord,e,e',e'',h] <;> omega

def formPR : PR 2 := StockIndexedUnifiedPRTableAt.appendAt formStep

theorem formFromWord (m : Nat) (a : Fm) :
    test formPR (form a) m = coord m (formula a) :=
  StockIndexedUnifiedPRTableAt.courseAtExact formStep m (FormRel m) (formLocal m) _ a rfl

#print axioms formFromWord
#print axioms natFromWord
#print axioms termExact
end StockIndexedSourcePRScope

import ArithmeticCoding.ReceiptGuard
import OrdinalAnalysisAdaptersAggregate436.RuntimeCodes
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded encoded)

namespace ReceiptSyntax
abbrev E := PR 1
abbrev G := ReceiptGuard
def num (n : Nat) : E := constant n
def root : E := .proj 0
def fst (x : E) : E := one first x
def snd (x : E) : E := one second x
def predE (x : E) : E := one pred x
def incE (x : E) : E := inc x
def tag (x : E) : E := fst (predE x)
def pay (x : E) : E := snd (predE x)
def mkTag (t p : E) : E := incE (pair t p)
def tagN (t : Nat) (p : E) : E := mkTag (num t) p
def envLookup (e i : E) : E := hd (two (iterate tails) i e)
def qOf (r : E) := fst (predE r)
def vOf (r : E) := fst (snd (predE r))
def aOf (r : E) := fst (snd (snd (predE r)))
def bOf (r : E) := fst (snd (snd (snd (predE r))))
def cOf (r : E) := snd (snd (snd (snd (predE r))))
def evalE (t e : E) := tagN 0 (pair t e)
def appE (f a : E) := tagN 1 (pair f a)
def specE (f : E) := tagN 2 f

def all : List G → G
  | []=>.yes
  | x::xs=>.both x (all xs)
def any : List G → G
  | []=>.no
  | x::xs=>.either x (any xs)

def is (x : E) (n : Nat) : G := .equal x (num n)
def child (r q : E) : G := .both (.prior r) (.equal (qOf r) q)
def zeroChildren (a b c : E) : G := all [is a 0,is b 0,is c 0]

@[simp] theorem runNum (n i : Nat) : unary (num n) i=n := by
  unfold num unary;rw [runConstant]
@[simp] theorem runRoot (i : Nat) : unary root i=i := rfl
@[simp] theorem runFst (x : E) (i : Nat) : unary (fst x) i=(decode (unary x i)).1 := by
  unfold fst unary;rw [runOne,runFirst]
@[simp] theorem runSnd (x : E) (i : Nat) : unary (snd x) i=(decode (unary x i)).2 := by
  unfold snd unary;rw [runOne,runSecond]
@[simp] theorem runPredE (x : E) (i : Nat) : unary (predE x) i=unary x i-1 := by
  unfold predE unary;rw [runOne,runPred]
@[simp] theorem runIncE (x : E) (i : Nat) : unary (incE x) i=unary x i+1 := by
  unfold incE unary;rw [runInc]
@[simp] theorem runPairE (a b : E) (i : Nat) :
    unary (pair a b) i=encode (unary a i) (unary b i) := by
  unfold unary;rw [runPair]
@[simp] theorem runTag (x : E) (i : Nat) : unary (tag x) i=tagOf (unary x i) := by
  simp [tag,tagOf]
@[simp] theorem runPay (x : E) (i : Nat) : unary (pay x) i=payloadOf (unary x i) := by
  simp [pay,payloadOf]
@[simp] theorem runTagN (t : Nat) (p : E) (i : Nat) : unary (tagN t p) i=tagged t (unary p i) := by
  simp [tagN,mkTag,tagged]
@[simp] theorem runQOf (r : E) (i : Nat) : unary (qOf r) i=receiptTask (unary r i) := by simp [qOf,receiptTask]
@[simp] theorem runVOf (r : E) (i : Nat) : unary (vOf r) i=receiptValue (unary r i) := by simp [vOf,receiptValue]
@[simp] theorem runAOf (r : E) (i : Nat) : unary (aOf r) i=receiptA (unary r i) := by simp [aOf,receiptA]
@[simp] theorem runBOf (r : E) (i : Nat) : unary (bOf r) i=receiptB (unary r i) := by simp [bOf,receiptB]
@[simp] theorem runCOf (r : E) (i : Nat) : unary (cOf r) i=receiptC (unary r i) := by simp [cOf,receiptC]
@[simp] theorem runEvalE (t e : E) (i : Nat) : unary (evalE t e) i=evalCode (unary t i) (unary e i) := by simp [evalE,evalCode]
@[simp] theorem runAppE (f a : E) (i : Nat) : unary (appE f a) i=appCode (unary f i) (unary a i) := by simp [appE,appCode]
@[simp] theorem runSpecE (f : E) (i : Nat) : unary (specE f) i=specCode (unary f i) := by simp [specE,specCode]

@[simp] theorem runEnvLookup (e i : E) (n : Nat) :
    unary (envLookup e i) n=numericEnvLookup (unary e n) (unary i n) := by
  unfold unary envLookup
  rw [runHd,runTwo]
  change (decode (test (iterate tails) (i.eval (cons n Fin.elim0)) (e.eval (cons n Fin.elim0))-1)).1=_
  have e' := dropCode (unary i n) (unpack (unary e n))
  rw [pack_unpack] at e'
  change test (iterate tails) (unary i n) (unary e n)=_ at e'
  change (decode (test (iterate tails) (unary i n) (unary e n)-1)).1=numericEnvLookup (unary e n) (unary i n)
  rw [e',headPack]
  simp [numericEnvLookup]
end ReceiptSyntax
open ReceiptSyntax

/-- Evaluation receipt guard has precisely the thirteen actual Run
rules. Every input is numerical, every child certified strictly
earlier, and all outputs are tied to the exact local constructor. -/
def evalReceiptGuard : ReceiptGuard :=
  let q := qOf root
  let v := vOf root
  let a := aOf root
  let b := bOf root
  let c := cOf root
  let t := fst (pay q)
  let e := snd (pay q)
  let f := fst (pay q)
  let x := snd (pay q)
  let ret := fun z=>ReceiptGuard.equal v z
  let leaf := fun z=>all [zeroChildren a b c,ret z]
  let evalRules := all [is (tag q) 0,any [
    all [is (tag t) 0,.less (num 0) v,leaf (envLookup e (pay t))],
    all [is (tag t) 1,leaf (tagN 0 (pair (pay t) e))],
    all [is (tag t) 3,leaf (tagN 1 (pair (pay t) e))],
    all [is (tag t) 2,child a (evalE (fst (pay t)) e),
      child b (evalE (snd (pay t)) e),child c (appE (vOf a) (vOf b)),ret (vOf c)],
    all [is (tag t) 4,child a (evalE (pay t) e),child b (specE (vOf a)),is c 0,ret (vOf b)]
  ]]
  let appRules := all [is (tag q) 1,any [
    all [is (tag f) 0,child a (evalE (fst (pay f)) (incE (pair x (snd (pay f))))),
      is b 0,is c 0,ret (vOf a)],
    all [is (tag f) 4, leaf (tagN 5 x)],
    all [is (tag f) 5, leaf (tagN 10 (pair (pay f) x))],
    all [is (tag f) 6, leaf (tagN 7 x)],
    all [is (tag f) 7, leaf (tagN 11 (pair (pay f) x))],
    all [is (tag f) 8, leaf (tagN 12 x)],
    all [is (tag f) 9, leaf (tagN 13 x)]
  ]]
  let specRules := all [is (tag q) 2,is (tag (pay q)) 1,
    child a (evalE (fst (pay (pay q))) (snd (pay (pay q)))),is b 0,is c 0,ret (vOf a)]
  all [.less (num 0) root,any [evalRules,appRules,specRules]]

def evalReceiptPR : PR 1 := evalReceiptGuard.accepts

/-- A precise local fixed-point equation for this actual literal PR
checker. It is computationally independent of any host evaluation. -/
theorem evalReceiptLocal (r : Nat) :
    unary evalReceiptPR r=1 ↔ evalReceiptGuard.sat (fun s=>unary evalReceiptPR s=1) r :=
  evalReceiptGuard.acceptsLocal r

theorem evalReceiptAt (q : STask) (v a b c : Nat) :
    unary evalReceiptPR (receipt (taskCode q) v a b c)=1 ↔
      let r := receipt (taskCode q) v a b c
      let child := fun k q=>k<r ∧ unary evalReceiptPR k=1 ∧ receiptTask k=q
      let leaf := fun z=>a=0 ∧ b=0 ∧ c=0 ∧ v=z
      match q with
      | .eval (.var i) e => v>0 ∧ leaf (numericEnvLookup (envCode e) i)
      | .eval (.lam t) e => leaf (valueCode (.closure t e))
      | .eval (.gen t) e => leaf (valueCode (.poly t e))
      | .eval (.app f x) e => child a (taskCode (.eval f e)) ∧ child b (taskCode (.eval x e)) ∧
          child c (appCode (receiptValue a) (receiptValue b)) ∧ v=receiptValue c
      | .eval (.spec f) e => child a (taskCode (.eval f e)) ∧ child b (specCode (receiptValue a)) ∧ c=0 ∧ v=receiptValue b
      | .eval (.ask _) _=>False
      | .app (.closure t e) x => child a (taskCode (.eval t (x::e))) ∧ b=0 ∧ c=0 ∧ v=receiptValue a
      | .app .plus x => leaf (valueCode (.plusLeft x))
      | .app (.plusLeft f) x => leaf (valueCode (.add f x))
      | .app .times x=>leaf (valueCode (.timesLeft x))
      | .app (.timesLeft f) x=>leaf (valueCode (.product f x))
      | .app .power x=>leaf (valueCode (.exp x))
      | .app .sum x=>leaf (valueCode (.indexed x))
      | .app _ _=>False
      | .spec (.poly t e)=>child a (taskCode (.eval t e)) ∧ b=0 ∧ c=0 ∧ v=receiptValue a
      | .spec _=>False := by
  cases q with
  | eval t e => cases t <;> rw [evalReceiptLocal] <;> simp [evalReceiptGuard,ReceiptGuard.sat,ReceiptSyntax.all,ReceiptSyntax.any,ReceiptSyntax.is,
    ReceiptSyntax.zeroChildren,ReceiptSyntax.child,taskCode,shapeCode,valueCode,decoded,receiptPositive,
    evalCode,appCode,specCode,and_assoc]
  | app f x=>cases f <;> rw [evalReceiptLocal] <;> simp [evalReceiptGuard,ReceiptGuard.sat,ReceiptSyntax.all,ReceiptSyntax.any,ReceiptSyntax.is,
    ReceiptSyntax.zeroChildren,ReceiptSyntax.child,taskCode,valueCode,envCode,decoded,receiptPositive,
    evalCode,appCode,specCode,and_assoc]
  | spec f=>cases f <;> rw [evalReceiptLocal] <;> simp [evalReceiptGuard,ReceiptGuard.sat,ReceiptSyntax.all,ReceiptSyntax.any,ReceiptSyntax.is,
    ReceiptSyntax.zeroChildren,ReceiptSyntax.child,taskCode,valueCode,decoded,receiptPositive,
    evalCode,appCode,specCode,and_assoc]

theorem evalReceiptPositive {r : Nat} (h : unary evalReceiptPR r=1) : r>0 := by
  have hr := (evalReceiptLocal r).mp h
  exact hr.1

theorem evalReceiptSound (r : Nat) (q : STask)
    (h : unary evalReceiptPR r=1) (hq : receiptTask r=taskCode q) :
    ∃ v, SRun q v ∧ receiptValue r=valueCode v := by
  induction r using Nat.strongRecOn generalizing q with
  | ind r ih =>
    have he := receiptEta r (evalReceiptPositive h)
    rw [hq] at he
    have hh := (evalReceiptAt q (receiptValue r) (receiptA r) (receiptB r) (receiptC r)).mp (he.symm ▸ h)
    rw [he] at hh
    cases q with
    | eval t e =>
      cases t with
      | var i =>
        obtain ⟨hp,_,_,_,hv⟩ := hh
        rw [numericEnvLookupExact] at hv
        cases he : e[i]? with
        | none => simp [he] at hv; omega
        | some v => exact ⟨v,.var he,by simpa [he] using hv⟩
      | lam b => exact ⟨.closure b e,.lam _ _,hh.2.2.2⟩
      | gen b => exact ⟨.poly b e,.gen _ _,hh.2.2.2⟩
      | app f x =>
        obtain ⟨⟨hb₁,hb₂,hb₃⟩,⟨hc₁,hc₂,hc₃⟩,⟨hd₁,hd₂,hd₃⟩,hv⟩ := hh
        obtain ⟨p,hp,ep⟩ := ih _ hb₁ (.eval f e) hb₂ hb₃
        obtain ⟨q,hq,eq⟩ := ih _ hc₁ (.eval x e) hc₂ hc₃
        rw [ep,eq] at hd₃
        obtain ⟨v,hv',ev⟩ := ih _ hd₁ (.app p q) hd₂ hd₃
        exact ⟨v,.app hp hq hv',hv.trans ev⟩
      | spec f =>
        obtain ⟨⟨ha₁,ha₂,ha₃⟩,⟨hb₁,hb₂,hb₃⟩,_,hv⟩ := hh
        obtain ⟨p,hp,ep⟩ := ih _ ha₁ (.eval f e) ha₂ ha₃
        rw [ep] at hb₃
        obtain ⟨v,hv',ev⟩ := ih _ hb₁ (.spec p) hb₂ hb₃
        exact ⟨v,.spec hp hv',hv.trans ev⟩
      | ask f => exact False.elim hh
    | app f x =>
      cases f with
      | closure b e =>
        obtain ⟨⟨ha₁,ha₂,ha₃⟩,_,_,hv⟩ := hh
        obtain ⟨v,hv',ev⟩ := ih _ ha₁ (.eval b (x::e)) ha₂ ha₃
        exact ⟨v,.closure hv',hv.trans ev⟩
      | plus=>exact ⟨.plusLeft x,.plus _,hh.2.2.2⟩
      | plusLeft f=>exact ⟨.add f x,.plusLeft _ _,hh.2.2.2⟩
      | times=>exact ⟨.timesLeft x,.times _,hh.2.2.2⟩
      | timesLeft f=>exact ⟨.product f x,.timesLeft _ _,hh.2.2.2⟩
      | power=>exact ⟨.exp x,.power _,hh.2.2.2⟩
      | sum=>exact ⟨.indexed x,.sum _,hh.2.2.2⟩
      | _=>exact False.elim hh
    | spec f =>
      cases f with
      | poly b e =>
        obtain ⟨⟨ha₁,ha₂,ha₃⟩,_,_,hv⟩ := hh
        obtain ⟨v,hv',ev⟩ := ih _ ha₁ (.eval b e) ha₂ ha₃
        exact ⟨v,.poly hv',hv.trans ev⟩
      | _=>exact False.elim hh

theorem SRun.receiptComplete {q : STask} {v : SValue} (h : SRun q v) :
    ∃ r, unary evalReceiptPR r=1 ∧ receiptTask r=taskCode q ∧ receiptValue r=valueCode v := by
  induction h with
  | @var i e v h =>
    refine ⟨receipt (taskCode (.eval (.var i) e)) (valueCode v) 0 0 0,(evalReceiptAt (.eval (.var i) e) _ 0 0 0).mpr ?_,by simp,by simp⟩
    exact ⟨valueCodePositive _,rfl,rfl,rfl,by rw [numericEnvLookupExact,h];rfl⟩
  | lam b e =>
    exact ⟨receipt (taskCode (.eval (.lam b) e)) (valueCode (.closure b e)) 0 0 0,(evalReceiptAt (.eval (.lam b) e) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | gen b e =>
    exact ⟨receipt (taskCode (.eval (.gen b) e)) (valueCode (.poly b e)) 0 0 0,(evalReceiptAt (.eval (.gen b) e) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | plus x =>
    exact ⟨receipt (taskCode (.app .plus x)) (valueCode (.plusLeft x)) 0 0 0,(evalReceiptAt (.app .plus x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | plusLeft f x =>
    exact ⟨receipt (taskCode (.app (.plusLeft f) x)) (valueCode (.add f x)) 0 0 0,(evalReceiptAt (.app (.plusLeft f) x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | times x =>
    exact ⟨receipt (taskCode (.app .times x)) (valueCode (.timesLeft x)) 0 0 0,(evalReceiptAt (.app .times x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | timesLeft f x =>
    exact ⟨receipt (taskCode (.app (.timesLeft f) x)) (valueCode (.product f x)) 0 0 0,(evalReceiptAt (.app (.timesLeft f) x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | power x =>
    exact ⟨receipt (taskCode (.app .power x)) (valueCode (.exp x)) 0 0 0,(evalReceiptAt (.app .power x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | sum x =>
    exact ⟨receipt (taskCode (.app .sum x)) (valueCode (.indexed x)) 0 0 0,(evalReceiptAt (.app .sum x) _ 0 0 0).mpr ⟨rfl,rfl,rfl,rfl⟩,by simp,by simp⟩
  | @app f x e p q v _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨a,ha,hqa,hva⟩ := ih₁
    obtain ⟨b,hb,hqb,hvb⟩ := ih₂
    obtain ⟨c,hc,hqc,hvc⟩ := ih₃
    refine ⟨receipt (taskCode (.eval (.app f x) e)) (valueCode v) a b c,(evalReceiptAt (.eval (.app f x) e) _ a b c).mpr ?_,by simp,by simp⟩
    refine ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,
      ⟨(receiptChildrenBound _ _ _ _ _).2.1,hb,hqb⟩,
      ⟨(receiptChildrenBound _ _ _ _ _).2.2,hc,?_⟩,hvc.symm⟩
    rw [hva,hvb]
    exact hqc
  | @spec f e p v _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,hqa,hva⟩ := ih₁
    obtain ⟨b,hb,hqb,hvb⟩ := ih₂
    refine ⟨receipt (taskCode (.eval (.spec f) e)) (valueCode v) a b 0,(evalReceiptAt (.eval (.spec f) e) _ a b 0).mpr ?_,by simp,by simp⟩
    exact ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,
        ⟨(receiptChildrenBound _ _ _ _ _).2.1,hb,by rw [hva];exact hqb⟩,rfl,hvb.symm⟩
  | @closure t e x v _ ih =>
    obtain ⟨a,ha,hqa,hva⟩ := ih
    refine ⟨receipt (taskCode (.app (.closure t e) x)) (valueCode v) a 0 0,(evalReceiptAt (.app (.closure t e) x) _ a 0 0).mpr ?_,by simp,by simp⟩
    exact ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,rfl,rfl,hva.symm⟩
  | @poly t e v _ ih =>
    obtain ⟨a,ha,hqa,hva⟩ := ih
    refine ⟨receipt (taskCode (.spec (.poly t e))) (valueCode v) a 0 0,(evalReceiptAt (.spec (.poly t e)) _ a 0 0).mpr ?_,by simp,by simp⟩
    exact ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,rfl,rfl,hva.symm⟩

#print axioms evalReceiptSound
#print axioms SRun.receiptComplete

#print axioms evalReceiptAt
#print axioms evalReceiptLocal
end NativeLongAsk.OrderSemantic
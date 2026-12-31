import OrdinalAnalysisAdaptersAggregate436.NumeralCodePR
import OrdinalAnalysisAdaptersAggregate436.ErasedAddresses
import OrdinalAnalysisAdaptersAggregate436.RuntimeCodeInjection
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded encoded)
open ReceiptSyntax

inductive ATask where
  | admits (v : SValue) (a : Address)
  | allAgainst (head tail : Address)

def aTaskCode : ATask → Nat
  | .admits v a=>tagged 0 (encode (valueCode v) a.code)
  | .allAgainst x xs=>tagged 1 (encode x.code xs.code)

def ATask.holds : ATask→Prop
  | .admits v a=>SAdmits v a
  | .allAgainst x u=>∃ xs, u=Address.exponent xs ∧ ∀ y∈xs,Address.before x y=false

def admE (v a : E) := tagN 0 (pair v a)
def allE (h t : E) := tagN 1 (pair h t)

@[simp] theorem runAdmE (v a : E) (n : Nat) : unary (admE v a) n=tagged 0 (encode (unary v n) (unary a n)) := by simp [admE]
@[simp] theorem runAllE (h t : E) (n : Nat) : unary (allE h t) n=tagged 1 (encode (unary h n) (unary t n)) := by simp [allE]

def appliedEval (r f x : E) : G :=
  all [is (one evalReceiptPR r) 1,.equal (qOf r) (appE f x)]

@[simp] theorem unaryOne (p x : PR 1) (n : Nat) : unary (one p x) n=unary p (unary x n) := by
  unfold unary;rw [runOne];rfl

@[simp] theorem unaryTwo (p : PR 2) (a b : PR 1) (n : Nat) :
    unary (two p a b) n=test p (unary a n) (unary b n) := by unfold unary test;rw [runTwo];rfl

theorem addressCompareCode (a b : Address) :
    test addressTotalComparePR a.code b.code=if a.before b then 1 else 0 := by
  rw [addressTotalCompareExact]
  simp [Address.numericBefore,Address.decodeCode]

def admissionReceiptGuard : ReceiptGuard :=
  let q:=qOf root
  let v:=fst (pay q)
  let u:=snd (pay q)
  let a:=aOf root
  let b:=bOf root
  let c:=cOf root
  let vu:=pay v
  let uu:=pay u
  let nil := zeroChildren a b c
  let rule1 := fun childQ=>all [child a childQ,is b 0,is c 0]
  let rule2 := fun q₁ q₂=>all [child a q₁,child b q₂,is c 0]
  let tagU := fun n=>all [.less (num 0) u,is (tag u) n]
  let adm := all [is (tag q) 0,any [
    all [is (tag v) 3,is u 0,nil],
    all [is (tag v) 10,tagU 0,rule1 (admE (fst vu) uu)],
    all [is (tag v) 10,tagU 1,rule1 (admE (snd vu) uu)],
    all [is (tag v) 11,tagU 2,rule2 (admE (snd vu) (fst uu)) (admE (fst vu) (snd uu))],
    all [is (tag v) 12,tagU 3,is uu 0,nil],
    all [is (tag v) 12,tagU 4,child a (admE vu (fst uu)),child b (admE v (snd uu)),child c (allE (fst uu) (snd uu))],
    all [is (tag v) 13,tagU 5,appliedEval a vu (one numeralCodePR (fst uu)),
      child b (admE (vOf a) (snd uu)),is c 0]
  ]]
  let cmp := all [is (tag q) 1,any [
    all [tagU 3,is uu 0,nil],
    all [tagU 4,is (two addressTotalComparePR v (fst uu)) 0,rule1 (allE v (snd uu))]
  ]]
  all [.less (num 0) root,is (vOf root) 0,any [adm,cmp]]

def admissionReceiptPR : PR 1 := admissionReceiptGuard.accepts

theorem admissionReceiptLocal (r : Nat) :
    unary admissionReceiptPR r=1 ↔ admissionReceiptGuard.sat (fun s=>unary admissionReceiptPR s=1) r :=
  admissionReceiptGuard.acceptsLocal r

def localAdmissionRule (q : ATask) (a b c : Nat) : Prop :=
  let r := receipt (aTaskCode q) 0 a b c
  let child := fun k q=>k<r ∧ unary admissionReceiptPR k=1 ∧ receiptTask k=q
  let leaf := a=0 ∧ b=0 ∧ c=0
  match q with
  | .admits .one .unit=>leaf
  | .admits (.add x _) (.left u)=>child a (aTaskCode (.admits x u)) ∧ b=0 ∧ c=0
  | .admits (.add _ y) (.right u)=>child a (aTaskCode (.admits y u)) ∧ b=0 ∧ c=0
  | .admits (.product x y) (.product u v)=>child a (aTaskCode (.admits y u)) ∧ child b (aTaskCode (.admits x v)) ∧ c=0
  | .admits (.exp _) .expNil=>leaf
  | .admits (.exp x) (.expCons u v)=>child a (aTaskCode (.admits x u)) ∧ child b (aTaskCode (.admits (.exp x) v)) ∧
      child c (aTaskCode (.allAgainst u v))
  | .admits (.indexed f) (.indexed n u)=>unary evalReceiptPR a=1 ∧ receiptTask a=taskCode (.app f (sNumeral n)) ∧
      child b (tagged 0 (encode (receiptValue a) u.code)) ∧ c=0
  | .admits _ _=>False
  | .allAgainst _ .expNil=>leaf
  | .allAgainst h (.expCons x xs)=>h.before x=false ∧ child a (aTaskCode (.allAgainst h xs)) ∧ b=0 ∧ c=0
  | .allAgainst _ _=>False

set_option maxHeartbeats 4000000 in
theorem admissionReceiptAt (q : ATask) (a b c : Nat) :
    unary admissionReceiptPR (receipt (aTaskCode q) 0 a b c)=1 ↔ localAdmissionRule q a b c := by
  cases q with
  | admits v u =>
    cases v <;> cases u <;> rw [admissionReceiptLocal] <;>
      simp [admissionReceiptGuard,localAdmissionRule,ReceiptGuard.sat,ReceiptSyntax.all,ReceiptSyntax.any,
        ReceiptSyntax.is,ReceiptSyntax.zeroChildren,ReceiptSyntax.child,appliedEval,aTaskCode,
        Address.code,valueCode,tagged,tagOf,payloadOf,decoded,receiptPositive,taskCode,appCode,sNumeral,numeralCodeExact,
        and_assoc]
  | allAgainst x u =>
    cases u <;> rw [admissionReceiptLocal] <;>
      simp [admissionReceiptGuard,localAdmissionRule,ReceiptGuard.sat,ReceiptSyntax.all,ReceiptSyntax.any,
        ReceiptSyntax.is,ReceiptSyntax.zeroChildren,ReceiptSyntax.child,appliedEval,aTaskCode,
        Address.code,tagged,tagOf,payloadOf,decoded,receiptPositive,addressTotalCompareExact,Address.numericBefore,
        Address.decodeCode,and_assoc]

theorem admissionReceiptHead {r : Nat} (h : unary admissionReceiptPR r=1) :
    r>0 ∧ receiptValue r=0 := by
  have h' := (admissionReceiptLocal r).mp h
  exact ⟨h'.1,by simpa [ReceiptGuard.sat,ReceiptSyntax.is] using h'.2.1⟩

theorem sAdmitsCons {v : SValue} {x tail : Address}
    (hx : SAdmits v x) (ht : SAdmits (.exp v) tail)
    (hs : (ATask.allAgainst x tail).holds) : SAdmits (.exp v) (.expCons x tail) := by
  obtain ⟨xs,rfl,hv,hp⟩ := ht.expInv
  obtain ⟨ys,he,hy⟩ := hs
  have e := Address.exponentInj he
  subst ys
  exact .exponent (fun u hu=>by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hx
    · exact hv u hu) (List.pairwise_cons.mpr ⟨hy,hp⟩)

def AReceipt (q : ATask) (r : Nat) : Prop :=
    unary admissionReceiptPR r=1 ∧ receiptTask r=aTaskCode q

theorem AReceipt.sound (r : Nat) (q : ATask) (h : AReceipt q r) : q.holds := by
  induction r using Nat.strongRecOn generalizing q with
  | ind r ih =>
    obtain ⟨h,hq⟩ := h
    obtain ⟨hp,hv⟩ := admissionReceiptHead h
    have eta := receiptEta r hp
    rw [hq,hv] at eta
    have hl := (admissionReceiptAt q (receiptA r) (receiptB r) (receiptC r)).mp (eta.symm ▸ h)
    unfold localAdmissionRule at hl
    rw [eta] at hl
    cases q with
    | admits v u =>
      cases v with
      | one =>
        cases u <;> first | exact SAdmits.one | exact False.elim hl
      | add x y =>
        cases u with
        | left u =>
          obtain ⟨⟨h₁,h₂,h₃⟩,_,_⟩ := hl
          exact SAdmits.left (ih _ h₁ (.admits x u) ⟨h₂,h₃⟩)
        | right u =>
          obtain ⟨⟨h₁,h₂,h₃⟩,_,_⟩ := hl
          exact SAdmits.right (ih _ h₁ (.admits y u) ⟨h₂,h₃⟩)
        | _=>exact False.elim hl
      | product x y =>
        cases u with
        | product a b =>
          obtain ⟨⟨h₁,h₂,h₃⟩,⟨g₁,g₂,g₃⟩,_⟩ := hl
          exact SAdmits.product (ih _ h₁ (.admits y a) ⟨h₂,h₃⟩) (ih _ g₁ (.admits x b) ⟨g₂,g₃⟩)
        | _=>exact False.elim hl
      | exp x =>
        cases u with
        | expNil => exact SAdmits.exponent (xs:=[]) (by simp) (by simp)
        | expCons a b =>
          obtain ⟨⟨h₁,h₂,h₃⟩,⟨g₁,g₂,g₃⟩,⟨k₁,k₂,k₃⟩⟩ := hl
          exact sAdmitsCons (ih _ h₁ (.admits x a) ⟨h₂,h₃⟩)
            (ih _ g₁ (.admits (.exp x) b) ⟨g₂,g₃⟩) (ih _ k₁ (.allAgainst a b) ⟨k₂,k₃⟩)
        | _=>exact False.elim hl
      | indexed f =>
        cases u with
        | indexed n u =>
          obtain ⟨hr,hq,⟨hb₁,hb₂,hb₃⟩,_⟩ := hl
          obtain ⟨w,hw,ew⟩ := evalReceiptSound _ (.app f (sNumeral n)) hr hq
          rw [ew] at hb₃
          exact SAdmits.indexed hw (ih _ hb₁ (.admits w u) ⟨hb₂,hb₃⟩)
        | _=>exact False.elim hl
      | _=>cases u <;> exact False.elim hl
    | allAgainst x u =>
      cases u with
      | expNil => exact ⟨[],rfl,by simp⟩
      | expCons a b =>
        obtain ⟨hf,⟨h₁,h₂,h₃⟩,_,_⟩ := hl
        obtain ⟨xs,rfl,hx⟩ := ih _ h₁ (.allAgainst x b) ⟨h₂,h₃⟩
        exact ⟨a::xs,rfl,fun y hy=>by rcases List.mem_cons.mp hy with rfl|hy;exact hf;exact hx y hy⟩
      | _=>exact False.elim hl

theorem mkAReceipt (q : ATask) (a b c : Nat) (h : localAdmissionRule q a b c) :
    AReceipt q (receipt (aTaskCode q) 0 a b c) :=
  ⟨(admissionReceiptAt _ _ _ _).mpr h,receiptTaskExact _ _ _ _ _⟩

theorem allAgainstComplete (h : Address) (xs : List Address)
    (hs : ∀ y∈xs,Address.before h y=false) :
    ∃ r, AReceipt (.allAgainst h (Address.exponent xs)) r := by
  induction xs with
  | nil =>
    exact ⟨_,mkAReceipt (.allAgainst h .expNil) 0 0 0 ⟨rfl,rfl,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨a,ha,hqa⟩ := ih (fun y hy=>hs y (by simp [hy]))
    refine ⟨_,mkAReceipt (.allAgainst h (.expCons x (Address.exponent xs))) a 0 0 ?_⟩
    exact ⟨hs x (by simp),⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,rfl,rfl⟩

theorem SAdmits.receiptComplete {v : SValue} {a : Address} (h : SAdmits v a) :
    ∃ r, AReceipt (.admits v a) r := by
  induction h with
  | one=>exact ⟨_,mkAReceipt (.admits .one .unit) 0 0 0 ⟨rfl,rfl,rfl⟩⟩
  | @left x y u _ ih =>
    obtain ⟨a,ha,hqa⟩ := ih
    exact ⟨_,mkAReceipt (.admits (.add x y) (.left u)) a 0 0
      ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,rfl,rfl⟩⟩
  | @right x y u _ ih =>
    obtain ⟨a,ha,hqa⟩ := ih
    exact ⟨_,mkAReceipt (.admits (.add x y) (.right u)) a 0 0
      ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,rfl,rfl⟩⟩
  | @product x y u v _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,hqa⟩ := ih₁
    obtain ⟨b,hb,hqb⟩ := ih₂
    exact ⟨_,mkAReceipt (.admits (.product x y) (.product u v)) a b 0
      ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,⟨(receiptChildrenBound _ _ _ _ _).2.1,hb,hqb⟩,rfl⟩⟩
  | @exponent x xs hv hs ih =>
    clear hv
    induction xs with
    | nil => exact ⟨_,mkAReceipt (.admits (.exp x) .expNil) 0 0 0 ⟨rfl,rfl,rfl⟩⟩
    | cons u us il =>
      rw [List.pairwise_cons] at hs
      obtain ⟨a,ha,hqa⟩ := ih u (by simp)
      obtain ⟨b,hb,hqb⟩ := il hs.2 (fun y hy=>ih y (by simp [hy]))
      obtain ⟨c,hc,hqc⟩ := allAgainstComplete u us hs.1
      exact ⟨_,mkAReceipt (.admits (.exp x) (.expCons u (Address.exponent us))) a b c
        ⟨⟨(receiptChildrenBound _ _ _ _ _).1,ha,hqa⟩,⟨(receiptChildrenBound _ _ _ _ _).2.1,hb,hqb⟩,
          ⟨(receiptChildrenBound _ _ _ _ _).2.2,hc,hqc⟩⟩⟩
  | @indexed f v n u hv _ ih =>
    obtain ⟨a,ha,hqa,hva⟩ := hv.receiptComplete
    obtain ⟨b,hb,hqb⟩ := ih
    exact ⟨_,mkAReceipt (.admits (.indexed f) (.indexed n u)) a b 0
      ⟨ha,hqa,⟨(receiptChildrenBound _ _ _ _ _).2.1,hb,by rw [hva];exact hqb⟩,rfl⟩⟩

theorem numericAdmissionExact (v : Value) (a : Address) :
    Admits v a ↔ ∃ r, AReceipt (.admits (eraseVal v) a) r := by
  rw [←sAdmitsExact]
  exact ⟨SAdmits.receiptComplete,fun ⟨r,h⟩=>AReceipt.sound r _ h⟩

#print axioms AReceipt.sound
#print axioms SAdmits.receiptComplete
#print axioms numericAdmissionExact

#print axioms admissionReceiptAt
end NativeLongAsk.OrderSemantic
import ParameterFreeReaders.BuchholzURawDecision
import ParameterFreeReadersCoding.BuchholzLegality

/-! Literal PR syntax for the actual canonical U_N raw grammar,
reusing the existing conventional term codes and course tables. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code

def nodeIndex {n : Nat} (x : PR n) : PR n := one first (one pred x)
def nodeArg {n : Nat} (x : PR n) : PR n := one first (one second (one pred x))
def nodeTail {n : Nat} (x : PR n) : PR n := one second (one second (one pred x))
def nodePR {n : Nat} (i a t : PR n) : PR n := inc (pair i (pair a t))

theorem opaqueSupport (a : Term) : Support (erase a)=F 0 a := by
  induction a with
  | zero=>rfl
  | cons i a t ia it =>
    by_cases h:i=0
    · subst i; simp [erase,Support,F,it]
    · have h':0<i:=by omega
      simp [erase,Support,F,h,h',ia,it]

def lastCode (t : Term) : Nat :=
  match lastPrincipal t with
  | none=>0
  | some (i,a)=>encode i (code a)

def lastBody : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  chooseZero n .zero (chooseZero (nodeTail n)
    (pair (nodeIndex n) (nodeArg n)) (tableLookup n (nodeTail n) w))

def lastPR : PR 1 := two lastBody (.proj 0) (one (tablePR lastBody) (.proj 0))

theorem lastBodyCode (n w : Nat) :
    test lastBody n w =
      if n=0 then 0 else
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if t=0 then encode j a else ((unpack w)[n-1-t]?).getD 0 := by
  unfold test lastBody nodeIndex nodeArg nodeTail
  simp only [runChoose,runOne,runFirst,runSecond,runPred,runPair,lookupEval]
  rfl

theorem lastTableCode (n : Nat) :
    test lastBody n (pack (table lastBody n))=lastCode (uncode n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht:uncode n=t
    have hn:n=code t:=by rw [←ht,code_uncode]
    have hr : ∀ u : Term,code u<n→((table lastBody n)[n-1-code u]?).getD 0=lastCode u:=by
      intro u hu
      rw [tableLookupExact _ _ _ hu,ih _ hu,uncode_code]
    rw [lastBodyCode,unpack_pack,hn]
    cases t with
    | zero=>rfl
    | cons i a t =>
      have ht':code t<n:=by rw [hn]; exact code_tail_lt _ _ _
      have e:=hr t ht'
      rw [hn] at e
      simp only [code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false]
      cases t with
      | zero=>rfl
      | cons j b u=>
        simp only [code,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at e ⊢
        rw [e]; rfl

theorem lastPRExact (n : Nat) : unary lastPR n=lastCode (uncode n) := by
  unfold unary lastPR
  simp only [runTwo,runOne]
  change test lastBody n (unary (tablePR lastBody) n)=_
  rw [tableEval,lastTableCode]

def opaqueBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let b : PR 4 := .proj 2
  let yes := inc (.zero : PR 4)
  let i:=nodeIndex n
  let a:=nodeArg n
  let t:=nodeTail n
  chooseZero n yes
    (chooseZero (tableLookup n t w) .zero
      (chooseZero i yes (ltIf b i .zero (tableLookup n a w))))

def opaquePR : PR 2 := four opaqueBody (.proj 1)
    (three (table2PR opaqueBody) (.proj 1) (.proj 0) .zero) (.proj 0) .zero

theorem opaqueBodyCode (n w b z : Nat) :
    eval4 opaqueBody n w b z =
      if n=0 then 1 else
      let i := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if ((unpack w)[n-1-t]?).getD 0=0 then 0 else
      if i=0 then 1 else if b<i then 0 else ((unpack w)[n-1-a]?).getD 0 := by
  unfold eval4 opaqueBody nodeIndex nodeArg nodeTail
  simp only [runChoose,runInc,runOne,runFirst,runSecond,runPred,runLt,lookupEval]
  rfl

theorem opaqueTableCode (b n : Nat) :
    eval4 opaqueBody n (pack (table2 opaqueBody b 0 n)) b 0 =
      if opaqueBounds b (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht:uncode n=t
    have hn:n=code t:=by rw [←ht,code_uncode]
    have hr:∀ a : Term, code a<n→((table2 opaqueBody b 0 n)[n-1-code a]?).getD 0=
        if opaqueBounds b a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [opaqueBodyCode,unpack_pack,hn]
    cases t with
    | zero=>rfl
    | cons i a t =>
      have ha := hr a (by rw [hn]; exact code_arg_lt _ _ _)
      have ht := hr t (by rw [hn]; exact code_tail_lt _ _ _)
      rw [hn] at ha ht
      simp only [code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at ha ht ⊢
      rw [ha,ht]
      by_cases h:i=0 <;> by_cases e:b<i <;> cases hA:opaqueBounds b a <;> cases hT:opaqueBounds b t <;>
        simp [opaqueBounds,h,e,hA,hT,show (i≤b)↔¬b<i by omega]

theorem opaquePRExact (b n : Nat) : test opaquePR b n=if opaqueBounds b (uncode n) then 1 else 0 := by
  unfold test opaquePR
  simp only [runFour,runThree]
  change eval4 opaqueBody n (eval3 (table2PR opaqueBody) n b 0) b 0=_
  rw [table2Eval,opaqueTableCode]

def appendBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let a : PR 4 := .proj 3
  let p := nodePR i a .zero
  let j := nodeIndex n
  let b := nodeArg n
  let t := nodeTail n
  chooseZero n p (chooseZero (two comparePR (nodePR j b .zero) p)
      (nodePR j b (tableLookup n t w)) p)

def appendPR : PR 3 := four appendBody (.proj 2)
    (three (table2PR appendBody) (.proj 2) (.proj 0) (.proj 1)) (.proj 0) (.proj 1)

theorem appendBodyCode (n w i a : Nat) :
    eval4 appendBody n w i a =
      let p := encode i (encode a 0)+1
      if n=0 then p else
      let j := (Aperture.Batch.decode (n-1)).1
      let b := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if test comparePR (encode j (encode b 0)+1) p=0 then
        encode j (encode b (((unpack w)[n-1-t]?).getD 0))+1
      else p := by
  unfold eval4 appendBody nodePR nodeIndex nodeArg nodeTail
  simp only [runChoose,runInc,runPair,runOne,runFirst,runSecond,runPred,runTwo,lookupEval]
  rfl

theorem appendTableCode (i a n : Nat) :
    eval4 appendBody n (pack (table2 appendBody i a n)) i a =
      code (appendPrincipal i (uncode a) (uncode n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht:uncode n=t
    have hn:n=code t:=by rw [←ht,code_uncode]
    have hr:∀ u : Term,code u<n→((table2 appendBody i a n)[n-1-code u]?).getD 0=
      code (appendPrincipal i (uncode a) u) := by
      intro u hu
      rw [table2LookupExact _ _ _ _ _ hu,ih _ hu,uncode_code]
    rw [appendBodyCode,unpack_pack,hn]
    cases t with
    | zero=>simp [code,appendPrincipal,D,code_uncode]
    | cons j b t=>
      have ht:=hr t (by rw [hn]; exact code_tail_lt _ _ _)
      rw [hn] at ht
      simp only [code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at ht ⊢
      rw [ht]
      have hp:encode j (encode (code b) 0)+1=code (D j b):=rfl
      have hq:encode i (encode a 0)+1=code (D i (uncode a)):=by simp [D,code,code_uncode]
      rw [hp,hq,comparePRExact]
      simp only [beforeCode,uncode_code,appendPrincipal]
      cases before (D j b) (D i (uncode a)) <;> simp [code]

theorem appendPRExact (i a t : Nat) :
    eval3 appendPR i a t=code (appendPrincipal i (uncode a) (uncode t)) := by
  unfold eval3 appendPR
  simp only [runFour,runThree]
  change eval4 appendBody t (eval3 (table2PR appendBody) t i a) i a=_
  rw [table2Eval,appendTableCode]

#print axioms lastPRExact
#print axioms opaquePRExact
#print axioms appendPRExact
end ParameterFreeReaders.Buchholz.Relative

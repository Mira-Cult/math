import SourceProofTransport.Indexed.StockIndexedSourcePRHeap
import SourceProofTransport.Indexed.StockIndexedSourcePRInferAllHeads

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourcePRInferRoot
open Aperture.Code Aperture.Bridge Aperture.Batch
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockLogicalBase (sourceHeight)
open StockIndexedSourceScopedRoute (child scopedChild)
open StockIndexedSourcePRRoute (scopeWord stateCode stateChildPR stateChildExact)
open StockIndexedSourcePRHeap (scopeAt scopeAtStep scopeAtChild scopePR scopeExact capPR capExact)
open StockIndexedSourcePRInferTheory (wordSeq run4 four runFour)
open StockIndexedSourcePRInferAllHeads (localAll allLocal checkedChild)
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable)
open StockIndexedUnifiedPRTableAt (appendAt courseAtExact three run3 runThree)
open StockIndexedUnifiedPRArithmetic
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root proof)

theorem heightPos (p : Pf) : 0<sourceHeight p := by cases p <;> simp [sourceHeight]

theorem childHeight {p q : Pf} {a : Nat} {s : Option SortTy} (h : child p a = some (s,q)) :
    sourceHeight q < sourceHeight p := by
  rcases a with _ | a
  · cases p <;> simp [child] at h <;> rcases h with ⟨rfl,rfl⟩ <;> simp [sourceHeight] <;> omega
  rcases a with _ | a
  · cases p <;> simp [child] at h <;> rcases h with ⟨rfl,rfl⟩ <;> simp [sourceHeight] <;> omega
  cases p <;> simp [child] at h

theorem scopedHeight {x y : Ctx × Pf} {a : Nat} (h : scopedChild x a=some y) : 
    sourceHeight y.2 < sourceHeight x.2 := by
  rcases x with ⟨c,p⟩
  unfold scopedChild at h
  cases t : child p a with
  | none => simp [t] at h
  | some d =>
    rcases d with ⟨s,q⟩
    simp [t] at h
    subst y
    exact childHeight t

def ceiling (R : Root) := 2 ^ sourceHeight R.original

theorem capValid (R : Root) {j : Nat} {v : Ctx × Pf} (h : scopeAt R j=some v) :
    ∃ d, 0<j ∧ j<2^(d+1) ∧ d+sourceHeight v.2≤sourceHeight R.original := by
  induction j using Nat.strongRecOn generalizing v with
  | ind j ih =>
    by_cases z : j=0
    · rw [scopeAtStep] at h
      simp [z] at h
    by_cases rt : j=1
    · have e : (R.context,R.original)=v := by
        rw [scopeAtStep] at h
        simpa [rt] using h
      subst v
      exact ⟨0,by omega,by omega,by simp⟩
    rw [scopeAtStep,ite_eq_right z,ite_eq_right rt] at h
    cases hp : scopeAt R (j/2) with
    | none => simp [hp] at h
    | some p =>
      have hc : scopedChild p (j%2)=some v := by simpa [hp] using h
      obtain ⟨d,pos,range,remaining⟩ := ih (j/2) (by omega) hp
      have below := scopedHeight hc
      refine ⟨d+1,by omega,?_,by omega⟩
      rw [Nat.pow_succ]
      omega

theorem capSlot (R : Root) {j : Nat} {v : Ctx × Pf} (h : scopeAt R j=some v) :
    j < ceiling R := by
  obtain ⟨d,pos,range,remaining⟩ := capValid R h
  have h := heightPos v.2
  exact Nat.lt_of_lt_of_le range (Nat.pow_le_pow_right (by decide) (by omega))

def answer (v : Option (Ctx × Pf)) : Nat :=
  match v with
  | none => 0
  | some v => wordSeq (infer v.1 v.2)

def childWord {n : Nat} (ord cap j original table arm : PR n) : PR n :=
  let target := add (add j j) arm
  let next := two stateChildPR (one pred original) arm
  chooseZero next .zero (priorPR ord (sub cap (inc target)) table)

def inferenceStep : PR 3 :=
  let ord := PR.proj 0
  let table := PR.proj 1
  let r := PR.proj 2
  let cap := one capPR r
  let j := sub cap (inc ord)
  let v := two scopePR j r
  let read := one pred v
  let left := childWord ord cap j v table .zero
  let right := childWord ord cap j v table (inc .zero)
  chooseZero v .zero (four localAll (one second read) (one first read) left right)

def readChild (ord cap j original table a : Nat) : Nat :=
  let v := test stateChildPR (original-1) a
  if v=0 then 0 else inspectWord table (ord-(cap-(j+j+a+1)+1))

theorem childRun {n : Nat} (o K j v table arm : PR n) (g : Fin n → Nat) :
    (childWord o K j v table arm).eval g=
      readChild (o.eval g) (K.eval g) (j.eval g) (v.eval g) (table.eval g) (arm.eval g) := by
  unfold childWord readChild
  simp only [runAdd,runChoose,runOne,runTwo,runPred,priorEval,runSub,runInc,PR.eval]

theorem stepRun (R : Root) (i table : Nat) :
    run3 inferenceStep i table (root R)=
      let j := ceiling R-(i+1)
      let v := stateCode (scopeAt R j)
      let w := decode (v-1)
      if v=0 then 0 else run4 localAll w.2 w.1
        (readChild i (ceiling R) j v table 0) (readChild i (ceiling R) j v table 1) := by
  unfold run3 inferenceStep
  simp only [runChoose,runFour,runTwo,runOne,runPred,runFirst,runSecond,runSub,runInc,childRun,
    PR.eval,StockIndexedSourcePRLift.arg3a,StockIndexedSourcePRLift.arg3b,StockIndexedSourcePRLift.arg3c,
    capExact,scopeExact,ceiling]
  rfl

def Predicted (R : Root) (i w : Nat) : Prop :=
  i+1 < ceiling R → w=answer (scopeAt R (ceiling R-(i+1)))

theorem readChildExact (R : Root) (i table : Nat) (fits : i+1<ceiling R)
    (ready : OnTable (Predicted R) i table) (V : Ctx × Pf)
    (own : scopeAt R (ceiling R-(i+1))=some V) (a : Nat) (arm : a<2) :
    readChild i (ceiling R) (ceiling R-(i+1)) (stateCode (some V)) table a =
      answer (scopedChild V a) := by
  let K := ceiling R
  let j := K-(i+1)
  change scopeAt R j=some V at own
  have pos : 0<j := by dsimp [j,K]; omega
  have step : test stateChildPR (scopeWord V) a=stateCode (scopedChild V a) := by
    rcases V with ⟨c,p⟩
    exact stateChildExact p c a
  unfold readChild
  change (if test stateChildPR ((scopeWord V+1)-1) a=0 then 0 else _)=_
  rw [Nat.add_sub_cancel,step]
  cases q : scopedChild V a with
  | none => rfl
  | some W =>
    have h : scopeAt R (j+j+a)=some W := by rw [scopeAtChild R pos arm,own]; exact q
    have cap : j+j+a<K := capSlot R h
    have before : K-(j+j+a+1)<i := by dsimp [j,K] at *; omega
    have legal : K-(j+j+a+1)+1<K := by omega
    have aeq : K-(K-(j+j+a+1)+1)=j+j+a := by omega
    change (if scopeWord W+1=0 then 0 else inspectWord table (i-(K-(j+j+a+1)+1))) = _
    rw [ite_eq_right (by omega)]
    have r := ready _ before legal
    change inspectWord table (i-(K-(j+j+a+1)+1))=answer (scopeAt R (K-(K-(j+j+a+1)+1))) at r
    rw [r,aeq,h]

theorem exactLocalStep (R : Root) (i table : Nat) (prior : OnTable (Predicted R) i table) :
    Predicted R i (run3 inferenceStep i table (root R)) := by
  intro fit
  rw [stepRun]
  let j := ceiling R-(i+1)
  change (let v := stateCode (scopeAt R j); let w := decode (v-1); if v=0 then 0 else
    run4 localAll w.2 w.1 (readChild i (ceiling R) j v table 0) (readChild i (ceiling R) j v table 1)) =
    answer (scopeAt R j)
  cases h : scopeAt R j with
  | none => rfl
  | some v =>
    simp only [stateCode,Nat.add_sub_cancel,scopeWord,decoded]
    rw [ite_eq_right (by omega)]
    have p0 := readChildExact R i table fit prior v h 0 (by decide)
    have p1 := readChildExact R i table fit prior v h 1 (by decide)
    simp only [stateCode,scopeWord] at p0 p1
    rw [p0,p1]
    rcases v with ⟨c,p⟩
    have a (i : Nat) : answer (scopedChild (c,p) i)=wordSeq (checkedChild c p i) := by
      unfold checkedChild
      cases scopedChild (c,p) i <;> rfl
    rw [a,a,allLocal]
    rfl

def wholeInfer : PR 1 :=
  let r := PR.proj 0
  let limit := one capPR r
  two (appendAt inferenceStep) (one pred (one pred limit)) r

theorem inferExact (R : Root) :
    Aperture.Code.unary wholeInfer (root R)=wordSeq (infer R.context R.original) := by
  unfold wholeInfer Aperture.Code.unary
  rw [runTwo,runOne,runOne,runOne,runPred,runPred]
  change test (appendAt inferenceStep) ((Aperture.Code.unary capPR (root R)-1)-1) (root R)=_
  rw [capExact]
  change test (appendAt inferenceStep) ((ceiling R-1)-1) (root R)=_
  have hp := heightPos R.original
  have two : 1<ceiling R := Nat.pow_lt_pow_right (by decide) hp
  have fit : ((ceiling R-1)-1)+1<ceiling R := by omega
  have point : ceiling R-(((ceiling R-1)-1)+1)=1 := by omega
  have h := courseAtExact inferenceStep (root R) (Predicted R) (exactLocalStep R) ((ceiling R-1)-1)
  have out := h fit
  rw [point] at out
  rw [scopeAtStep R 1] at out
  exact out

#print axioms capValid
#print axioms exactLocalStep
#print axioms inferExact
end StockIndexedSourcePRInferRoot

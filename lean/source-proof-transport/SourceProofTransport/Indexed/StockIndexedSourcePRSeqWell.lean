import SourceProofTransport.Indexed.StockIndexedSourcePRWell

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRSeqWell
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedSourcePRScope (packVec)
open StockIndexedSourcePRWell (wfPR wfFromWord)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (form seq)

def step : PR 3 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let c := PR.proj 2
  let p := one pred w
  let a := one first p
  let b := one second p
  chooseZero w (inc .zero)
    (eqIf (two wfPR a c) (inc .zero) (priorPR w b tab) .zero)

def model (w t c : Nat) : Nat :=
  if w=0 then 1 else
    let p := decode (w-1)
    if test wfPR p.1 c=1 then inspectWord t (w-(p.2+1)) else 0

theorem run (w t c : Nat) : run3 step w t c = model w t c := by
  unfold run3 step model
  simp only [runChoose,runEq,runInc,runOne,runPred,runFirst,runSecond,runTwo,priorEval,PR.eval]
  rfl

def AllRel (c : Ctx) (w r : Nat) : Prop :=
  ∀ a : List Fm, vec (a.map form)=w → r=(a.all (Fm.wf c)).toNat

theorem allLocal (c : Ctx) (w t : Nat) (prior : OnTable (AllRel c) w t) :
    AllRel c w (run3 step w t (vec c)) := by
  intro a e
  subst w
  rw [run]
  cases a with
  | nil => rfl
  | cons a p =>
    have h := prior _ (Nat.lt_succ_of_le (leEncodeRight (form a) (vec (p.map form)))) p rfl
    have z : ¬encode (form a) (vec (p.map form))+1=0 := by omega
    change model (encode (form a) (vec (p.map form))+1) t (vec c) = _
    rw [model,ite_eq_right z,Nat.add_sub_cancel,decoded]
    change (if test wfPR (form a) (vec c)=1 then inspectWord t
      (vec ((a::p).map form)-(vec (p.map form)+1)) else 0) = _
    rw [h]
    cases ex : a.wf c <;> simp [wfFromWord,ex]

def allPR : PR 2 := appendAt step

theorem allExact (a : List Fm) (c : Ctx) :
    test allPR (vec (a.map form)) (vec c) = (a.all (Fm.wf c)).toNat :=
  courseAtExact step (vec c) (AllRel c) (allLocal c) _ a rfl

def seqWfPR : PR 2 :=
  let s := PR.proj 0
  let c := PR.proj 1
  chooseZero (two allPR (field s 0) c) .zero (two allPR (field s 1) c)

theorem seqWfExact (q : Seq) (c : Ctx) :
    test seqWfPR (seq q) (vec c)=(q.wf c).toNat := by
  unfold test seqWfPR
  rw [runChoose,runTwo,runTwo,fieldRun,fieldRun]
  change (if test allPR (inspectWord (seq q) 0) (vec c)=0 then 0
    else test allPR (inspectWord (seq q) 1) (vec c)) = _
  simp only [seq,packVec,inspectVec,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    allExact,Seq.wf]
  cases q.ant.all (Fm.wf c) <;> simp

#print axioms seqWfExact
end StockIndexedSourcePRSeqWell

import SourceProofTransport.Indexed.StockIndexedSourcePRRoute
import SourceProofTransport.Indexed.StockIndexedSourcePRLift

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourcePRHeap
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockLogicalBase (sourceHeight)
open StockIndexedSourceScopedRoute (scopedChild)
open StockIndexedSourcePRRoute (scopeWord stateCode stateChildPR stateChildExact)
open StockIndexedSourcePRBounds (rootFuelPR rootFuelExact packVec)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable)
open StockIndexedUnifiedPRTableAt (appendAt courseAtExact run3 three runThree)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root proof)

def halves : PR 1 :=
  .recN .zero
    (let n := PR.proj 0
     let q := one first n
     chooseZero (one second n) (pair q (inc .zero)) (pair (inc q) .zero))

theorem halvesExact (j : Nat) : Aperture.Code.unary halves j=encode (j/2) (j%2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let n := PR.proj (0 : Fin 2)
    change (chooseZero (one second n) (pair (one first n) (inc .zero)) (pair (inc (one first n)) .zero)).eval
      (cons (Aperture.Code.unary halves j) (cons j Fin.elim0)) = _
    simp only [runChoose,runPair,runOne,runFirst,runSecond,runInc,PR.eval]
    change (if (decode (Aperture.Code.unary halves j)).2=0
      then encode (decode (Aperture.Code.unary halves j)).1 1
      else encode ((decode (Aperture.Code.unary halves j)).1+1) 0) = _
    rw [ih,decoded]
    split <;> congr 1 <;> omega

def scopeAt (R : Root) (j : Nat) : Option (Ctx × Pf) :=
  if j=0 then none else if j=1 then some (R.context,R.original) else
    (scopeAt R (j/2)).bind (fun w => scopedChild w (j%2))
termination_by j
decreasing_by omega

theorem scopeAtStep (R : Root) (j : Nat) :
    scopeAt R j= if j=0 then none else if j=1 then some (R.context,R.original) else
      (scopeAt R (j/2)).bind (fun w => scopedChild w (j%2)) := by
  conv => lhs; rw [scopeAt]

def scopeStep : PR 3 :=
  let j := PR.proj 0
  let table := PR.proj 1
  let w := PR.proj 2
  let s := one halves j
  let parent := priorPR j (one first s) table
  let fromRoot := inc (pair (field w 0) (field w 1))
  chooseZero j .zero (eqIf j (inc .zero) fromRoot
    (chooseZero parent .zero (two stateChildPR (one pred parent) (one second s))))

def scopePR : PR 2 := appendAt scopeStep

theorem root0 (R : Root) : inspectWord (root R) 0=vec R.context := by
  simp [root,packVec,inspectVec]
theorem root1 (R : Root) : inspectWord (root R) 1=proof R.original := by
  simp [root,packVec,inspectVec]

theorem scopeStepRun (j table : Nat) (R : Root) :
    run3 scopeStep j table (root R)=
      let parent := inspectWord table (j-(j/2+1))
      if j=0 then 0 else if j=1 then scopeWord (R.context,R.original)+1
      else if parent=0 then 0 else test stateChildPR (parent-1) (j%2) := by
  unfold run3 scopeStep
  simp only [runChoose,runEq,runOne,runInc,runPair,runTwo,fieldRun,runFirst,runSecond,runPred,
    priorEval,PR.eval,halvesExact,decoded,
    StockIndexedSourcePRLift.arg3a,StockIndexedSourcePRLift.arg3b,StockIndexedSourcePRLift.arg3c,
    root0,root1,scopeWord]

theorem scopeExact (R : Root) (j : Nat) :
    test scopePR j (root R) = stateCode (scopeAt R j) := by
  unfold scopePR
  apply courseAtExact scopeStep (root R) (fun j r => r=stateCode (scopeAt R j))
  intro i t ready
  rw [scopeStepRun,scopeAtStep]
  by_cases zero : i=0
  · simp [zero,stateCode]
  by_cases root : i=1
  · simp [root,stateCode]
  rw [ite_eq_right zero,ite_eq_right root,ite_eq_right zero,ite_eq_right root,ready _ (by omega)]
  cases h : scopeAt R (i/2) with
  | none => rfl
  | some w =>
    change (if scopeWord w+1=0 then 0 else test stateChildPR ((scopeWord w+1)-1) (i%2)) = _
    rw [ite_eq_right (by omega),Nat.add_sub_cancel,stateChildExact]
    rfl

theorem scopeAtChild (R : Root) {j : Nat} {a : Nat} (rank : 0<j) (arm : a<2) :
    scopeAt R (j+j+a)=(scopeAt R j).bind (fun w => scopedChild w a) := by
  rw [scopeAtStep,ite_eq_right (by omega),ite_eq_right (by omega)]
  have d : (j+j+a)/2=j := by omega
  have m : (j+j+a)%2=a := by omega
  rw [d,m]

def powerTwoPR : PR 1 := .recN (inc .zero) (add (.proj 0) (.proj 0))

theorem powerTwoExact (n : Nat) : Aperture.Code.unary powerTwoPR n=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (add (.proj 0) (.proj 0) : PR 2).eval (cons (Aperture.Code.unary powerTwoPR n) (cons n Fin.elim0))=_
    rw [runAdd]
    change Aperture.Code.unary powerTwoPR n+Aperture.Code.unary powerTwoPR n=_
    rw [ih,Nat.pow_succ]
    omega

def capPR : PR 1 := one powerTwoPR (one rootFuelPR (.proj 0))

theorem capExact (R : Root) : Aperture.Code.unary capPR (root R) = 2^sourceHeight R.original := by
  unfold capPR Aperture.Code.unary
  rw [runOne,runOne,powerTwoExact]
  exact congrArg (fun n => 2^n) (rootFuelExact R)

#print axioms scopeExact
#print axioms scopeAtChild
#print axioms capExact
end StockIndexedSourcePRHeap

import LeanToPRA.ComputationProof
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace LeanToPRA.BrecTests
open Aperture.PRA Aperture.Bridge Aperture.PRA.Packed Aperture.Code
open PRDefinition
@[calculus_source] def sumTo : Nat→Nat
| 0 => 0
| n+1 => sumTo n + n
@[calculus_source] def repeatPlus (x:Nat) : Nat→Nat
| 0 => 0
| n+1 => repeatPlus x n + x
def combined (x n:Nat):Nat := sumTo n + repeatPlus x n
pra_compile_nat_operation combined
#eval combined_pra_program.eval (push 5 (push 3 Fin.elim0))
#print axioms sumTo_pra_operation
#print axioms repeatPlus_pra_operation
#print axioms combined_pra_operation

theorem sumToZero : sumTo 0=0 := rfl
pra_compile_nat_computation sumToZero
theorem sumToStep (n:Nat):sumTo (n+1)=sumTo n+n := rfl
pra_compile_nat_computation sumToStep
theorem useStep (n:Nat):sumTo (n+1)=sumTo n+n := sumToStep n
pra_compile_nat_certificate useStep
#print axioms sumToZero_nat_certificate
#print axioms sumToStep_nat_certificate
#print axioms useStep_nat_certificate
def earlier : Nat→Nat
| 0 => 0
| 1 => 1
| n+2 => earlier n + earlier (n+1)
pra_compile_nat_operation earlier
#print axioms earlier_pra_operation
theorem earlierExact (n:Nat):earlier_pra_program.eval (push n Fin.elim0)=earlier n:=
  earlier_pra_operation.exactStandard (push n Fin.elim0)
#print axioms earlierExact
#eval List.range 5 |>.map earlier
#eval List.range 5 |>.map (fun n=>earlier_pra_program.eval (push n Fin.elim0))

theorem earlierZero : earlier 0=0:=rfl
theorem earlierOne : earlier 1=1:=rfl
theorem earlierStep (n:Nat):earlier (n+2)=earlier n+earlier (n+1):=rfl

def fibStepPR : Aperture.Bridge.PR 3 :=
  (PRDefinition.StandardProgram.applyOperation NatOperations.addition
    (push (PRDefinition.StandardProgram.projection (1:Fin 3))
      (push (PRDefinition.StandardProgram.projection (0:Fin 3)) Fin.elim0))).program
def fibRawPR : Aperture.Bridge.PR 1 := TwoHistory.output (constant 0) (constant 1) fibStepPR

theorem earlierRead {M:Type}[Ops M][Model M] (n:M):
    earlier_pra_read n=eval fibRawPR (push n Fin.elim0):=by
  unfold earlier_pra_read
  rw [earlier_pra_operation.exactProgram]
  unfold earlier_pra_operation earlier_pra_dictionary earlier_pra_program earlier_pra_standard PRDefinition.StandardProgram.twoRecursion
  change eval (.comp fibRawPR _) (push n Fin.elim0)=_
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>j.elim0) i
  exact Equations.proj _ _

theorem fibStepRead {M:Type}[Ops M][Model M] (a b i:M):
    eval fibStepPR (push a (push b (push i Fin.elim0)))=b ⊕ₚ a:=by
  unfold fibStepPR PRDefinition.StandardProgram.applyOperation
  rw [Equations.comp]
  have e:(fun j=>eval ((push (PRDefinition.StandardProgram.projection (1:Fin 3)) (push (PRDefinition.StandardProgram.projection (0:Fin 3)) Fin.elim0) j).program)
      (push a (push b (push i Fin.elim0))))=push b (push a Fin.elim0):=by
    funext j
    refine Fin.cases ?_ (fun z=>Fin.cases ?_ (fun k=>k.elim0) z) j
    · exact Equations.proj _ _
    · exact Equations.proj _ _
  rw [e,←NatOperations.addition.exactProgram]
  rfl

theorem earlierZeroModel {M:Type}[Ops M][Model M]:earlier_pra_read (Z:M)=Z:=by
  rw [earlierRead,fibRawPR,TwoHistory.outputZero,constE]
  rfl

theorem earlierOneModel {M:Type}[Ops M][Model M]:earlier_pra_read (S (Z:M))=S Z:=by
  rw [earlierRead,fibRawPR,TwoHistory.outputOne,constE]
  rfl

theorem earlierStepModel {M:Type}[Ops M][Model M] (n:M):
    earlier_pra_read (S (S n))=plusM (earlier_pra_read n) (earlier_pra_read (S n)):=by
  rw [earlierRead,earlierRead,earlierRead,fibRawPR,TwoHistory.outputStep]
  exact fibStepRead _ _ _
pra_register_nat earlierZero using earlierZeroModel
pra_register_nat earlierOne using earlierOneModel
theorem earlierStepSourceModel {M:Type}[Ops M][Model M] (n:M):
    earlier_pra_read (NatOperations.addRead n (lit 2))=
      NatOperations.addRead (earlier_pra_read n) (earlier_pra_read (NatOperations.addRead n (lit 1))) :=by
  simp only [NatOperations.addReadE,lit,addS,addZ]
  exact earlierStepModel n
pra_register_nat earlierStep using earlierStepSourceModel
#print axioms earlierStep_nat_pra

-- Original BrecTests.tooFar, unchanged.
def tooFar : Nat→Nat
| 0 => 0
| 1 => 1
| 2 => 2
| n+3 => tooFar n + tooFar (n+1) + tooFar (n+2)
pra_compile_nat_operation tooFar
theorem tooFarExact (n:Nat):tooFar_pra_program.eval (push n Fin.elim0)=tooFar n:=
  tooFar_pra_operation.exactStandard (push n Fin.elim0)
#print axioms tooFarExact

def triBase : Fin 3→StandardProgram 0 :=
  push (StandardProgram.literal 0 2) (push (StandardProgram.literal 0 1) (push (StandardProgram.literal 0 0) Fin.elim0))
def triStep : StandardProgram 4 :=
  StandardProgram.applyOperation NatOperations.addition
    (push (StandardProgram.applyOperation NatOperations.addition
      (push (StandardProgram.projection (2:Fin 4)) (push (StandardProgram.projection (1:Fin 4)) Fin.elim0)))
      (push (StandardProgram.projection (0:Fin 4)) Fin.elim0))
def triRaw : PR 1:=FiniteWindow.output (fun j=>(triBase j).program) triStep.program

theorem tooFarRead {M:Type}[Ops M][Model M] (n:M):
    tooFar_pra_read n=eval triRaw (push n Fin.elim0):=by
  unfold tooFar_pra_read
  rw [tooFar_pra_operation.exactProgram]
  unfold tooFar_pra_operation tooFar_pra_dictionary tooFar_pra_program tooFar_pra_standard StandardProgram.windowRecursion
  change eval (.comp triRaw _) (push n Fin.elim0)=_
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>j.elim0) i
  exact Equations.proj _ _

theorem triStepRead {M:Type}[Ops M][Model M] (a:Fin 3→M)(i:M):
    eval triStep.program (FiniteWindow.args a i Fin.elim0)=a 2 ⊕ₚ a 1 ⊕ₚ a 0:=by
  unfold triStep
  rw [StandardProgram.applyOperationRead]
  change eval (StandardProgram.applyOperation NatOperations.addition
    (push (StandardProgram.projection (2:Fin 4)) (push (StandardProgram.projection (1:Fin 4)) Fin.elim0))).program _ ⊕ₚ
      eval (.proj (0:Fin 4)) _ = _
  rw [StandardProgram.applyOperationRead]
  change eval (.proj (2:Fin 4)) (FiniteWindow.args a i Fin.elim0) ⊕ₚ
    eval (.proj (1:Fin 4)) (FiniteWindow.args a i Fin.elim0) ⊕ₚ
    eval (.proj (0:Fin 4)) (FiniteWindow.args a i Fin.elim0)=_
  simp only [Equations.proj]
  change FiniteWindow.args a i Fin.elim0 (Fin.castAdd 1 (2:Fin 3)) ⊕ₚ
    FiniteWindow.args a i Fin.elim0 (Fin.castAdd 1 (1:Fin 3)) ⊕ₚ
    FiniteWindow.args a i Fin.elim0 (Fin.castAdd 1 (0:Fin 3))=_
  simp only [FiniteWindow.args,Fin.addCases_left]

theorem tooFarStepModel {M:Type}[Ops M][Model M] (n:M):
    tooFar_pra_read (S (S (S n)))=tooFar_pra_read n ⊕ₚ tooFar_pra_read (S n) ⊕ₚ tooFar_pra_read (S (S n)):=by
  rw [tooFarRead,tooFarRead,tooFarRead,tooFarRead]
  change eval (FiniteWindow.output (fun j=>(triBase j).program) triStep.program) (push (FiniteWindow.advance n 3) Fin.elim0)=_
  rw [FiniteWindow.outputWindowStep,triStepRead]
  rfl

theorem tooFarStep (n:Nat):tooFar (n+3)=tooFar n+tooFar (n+1)+tooFar (n+2):=rfl
theorem tooFarStepSourceModel {M:Type}[Ops M][Model M] (n:M):
    tooFar_pra_read (NatOperations.addRead n (lit 3))=
      NatOperations.addRead (NatOperations.addRead (tooFar_pra_read n) (tooFar_pra_read (NatOperations.addRead n (lit 1)))) (tooFar_pra_read (NatOperations.addRead n (lit 2))) :=by
  simp only [NatOperations.addReadE,lit,addS,addZ]
  exact tooFarStepModel n
pra_register_nat tooFarStep using tooFarStepSourceModel
#print axioms tooFarStep_nat_pra

-- A separate larger fixed width, with a captured ordinary Nat input.
def farther (x:Nat):Nat→Nat
| 0=>x
| 1=>1
| 2=>2
| 3=>3
| n+4=>farther x n+farther x (n+3)
pra_compile_nat_operation farther
theorem fartherExact (x n:Nat):farther_pra_program.eval (push x (push n Fin.elim0))=farther x n:=
  farther_pra_operation.exactStandard (push x (push n Fin.elim0))
#print axioms fartherExact

theorem earlierSwapStep (n:Nat):earlier (n+2)=earlier (n+1)+earlier n:=
  (earlierStep n).trans (Nat.add_comm _ _)
pra_compile_nat earlierSwapStep
#print axioms earlierSwapStep_nat_pra

def dynamicEarlier : Nat→Nat
| 0 => 0
| n+1 => dynamicEarlier (n/2)+1
termination_by n=>n
decreasing_by omega
open Lean Elab Command
run_cmd do
  for decl in [`LeanToPRA.BrecTests.dynamicEarlier] do
    let ok←try
      let _←LeanToCalculus.run LeanToPRA.PRDefinition.backend decl
      pure true
    catch _=>pure false
    if ok then throwError "Unexpected acceptance of an unsupported recursive history"
    unless (LeanToCalculus.cached (←getEnv) `PRA.NatOperation decl).isNone do
      throwError "Unsupported lookback acquired a cache entry"
end LeanToPRA.BrecTests

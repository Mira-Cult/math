import LeanToPRA.ComputationProof
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace LeanToPRA.BrecTests
open Aperture.PRA Aperture.PRA.Packed Aperture.Code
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

-- More-than-two simultaneous values remain deliberately outside the
-- finite represented state, even though this specific function is PR.
def tooFar : Nat→Nat
| 0 => 0
| 1 => 1
| 2 => 2
| n+3 => tooFar n + tooFar (n+1) + tooFar (n+2)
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
  for decl in [`LeanToPRA.BrecTests.tooFar,`LeanToPRA.BrecTests.dynamicEarlier] do
    let ok←try
      let _←LeanToCalculus.run LeanToPRA.PRDefinition.backend decl
      pure true
    catch _=>pure false
    if ok then throwError "Unexpected acceptance of an unsupported recursive history"
    unless (LeanToCalculus.cached (←getEnv) `PRA.NatOperation decl).isNone do
      throwError "Unsupported lookback acquired a cache entry"
end LeanToPRA.BrecTests

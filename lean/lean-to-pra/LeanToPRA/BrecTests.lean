import LeanToPRA.ComputationProof
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace LeanToPRA.BrecTests
open Aperture.PRA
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
open Lean Elab Command
run_cmd do
  let decl:=`LeanToPRA.BrecTests.earlier
  let ok←try
    let _←LeanToCalculus.run LeanToPRA.PRDefinition.backend decl
    pure true
  catch _=>pure false
  if ok then throwError "Unexpected acceptance of an earlier recursive lookup"
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatOperation decl).isNone do
    throwError "Unsupported earlier recursive lookup acquired cache entry"
end LeanToPRA.BrecTests

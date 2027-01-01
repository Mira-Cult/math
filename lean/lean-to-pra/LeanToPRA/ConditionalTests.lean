import LeanToPRA.PRDefinition
import LeanToPRA.ComputationProof
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace LeanToPRA.ConditionalTests
open Aperture.PRA
@[calculus_source] def distance (x y : Nat) : Nat := if x<y then y-x else x-y
@[calculus_source] def zeroOrDistance (x y : Nat) : Nat := if x=y then 0 else distance x y
def boundedDistance (x y b : Nat) : Nat :=
  let d:=zeroOrDistance x y
  if d≤b then d else b
pra_compile_nat_operation boundedDistance
#eval (boundedDistance_pra_program.eval (push 7 (push 3 (push 2 Fin.elim0))),
       boundedDistance_pra_program.eval (push 2 (push 8 (push 9 Fin.elim0))),
       boundedDistance_pra_program.eval (push 7 (push 7 (push 5 Fin.elim0))))
def zeroChoice (x : Nat) : Nat := if x=0 then 1 else 2
pra_compile_nat_operation zeroChoice
theorem fixedCase : zeroChoice 0=1 := rfl
pra_compile_nat_computation fixedCase
#print axioms distance_pra_operation
#print axioms zeroOrDistance_pra_operation
#print axioms boundedDistance_pra_operation
#print axioms fixedCase_nat_certificate
end LeanToPRA.ConditionalTests

namespace LeanToPRA.ConditionalTests
open Lean Elab Command
def unsupportedCondition (n : Nat) : Nat :=
  if n=0 ∨ n=1 then 0 else 1
run_cmd do
  let decl:=`LeanToPRA.ConditionalTests.unsupportedCondition
  let ok←try
    let _←LeanToCalculus.run LeanToPRA.PRDefinition.backend decl
    pure true
  catch _=>pure false
  if ok then throwError "Unexpected automatic PR registration of compound proposition"
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatOperation decl).isNone do
    throwError "Unsupported conditional acquired a checked cache entry"
end LeanToPRA.ConditionalTests

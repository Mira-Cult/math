import LeanToPRA.PRDefinition
import LeanToPRA.ComputationProof
import LeanToPRA.NatCertificate
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace LeanToPRA.PRDefinitionTests
open Aperture.PRA Aperture.Bridge Aperture.Code

@[calculus_source] def triple (x : Nat) : Nat := x+x+x

@[calculus_source] def repeated (x n : Nat) : Nat := Nat.rec 0 (fun _ acc=>acc+x) n

def composed (x n : Nat) : Nat := triple (repeated x n)
pra_compile_nat_operation composed

theorem actualDef (x : Nat) : triple x=triple x := rfl
pra_compile_nat_certificate actualDef

theorem recDef (x n : Nat) : repeated x n=repeated x n := rfl
pra_compile_nat_certificate recDef

#print axioms triple_pra_operation
#print axioms repeated_pra_operation
#print axioms composed_pra_operation
#print axioms recDef_nat_certificate
#eval (repeated_pra_program.eval (push 4 (push 3 Fin.elim0)),composed_pra_program.eval (push 4 (push 3 Fin.elim0)))
end LeanToPRA.PRDefinitionTests

namespace LeanToPRA.PRDefinitionTests
theorem repeatedZero (x : Nat) : repeated x 0=0 := rfl
theorem repeatedStep (x n : Nat) : repeated x (n+1)=repeated x n+x := rfl
pra_compile_nat_computation repeatedZero
pra_compile_nat_computation repeatedStep
#print axioms repeatedZero_nat_certificate
#print axioms repeatedStep_nat_certificate
#eval (repeatedZero_nat_certificate.table.rows.length,repeatedStep_nat_certificate.table.rows.length)

theorem useStep (x n : Nat) : repeated x (n+1)=repeated x n+x := repeatedStep x n
pra_compile_nat_certificate useStep
#print axioms useStep_nat_certificate
end LeanToPRA.PRDefinitionTests


namespace LeanToPRA.PRDefinitionTests
open Lean Elab Command

noncomputable def unsupportedGeneralRec (x : Nat) : Nat :=
  Nat.strongRecOn x (fun i _=>i)

run_cmd do
  let decl:=`LeanToPRA.PRDefinitionTests.unsupportedGeneralRec
  let ok←try
    let _←LeanToCalculus.run LeanToPRA.PRDefinition.backend decl
    pure true
  catch _=>pure false
  if ok then throwError "Unexpected automatic PR registration of unsupported general recursion"
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatOperation decl).isNone do
    throwError "Unsupported PR definition acquired checked cache entry"
end LeanToPRA.PRDefinitionTests

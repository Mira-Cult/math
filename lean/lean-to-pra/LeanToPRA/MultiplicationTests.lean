import LeanToPRA.PRDefinition
import LeanToPRA.ComputationProof
import LeanToPRA.NatCertificate
import LeanToPRA.GraphGuard
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace LeanToPRA.MultiplicationTests
open Aperture.PRA Aperture.Bridge Aperture.Code

def scaleAndOffset (x y : Nat) : Nat := let p := x*y; p + x
pra_compile_nat_operation scaleAndOffset

theorem zeroProduct (x : Nat) : 0*x=0 := Nat.zero_mul x
pra_compile_nat zeroProduct
pra_certify_nat_computation zeroProduct
pra_certify_nat_computation zeroProduct

theorem scaledZero (x : Nat) : scaleAndOffset 0 x=0 := by simp [scaleAndOffset]
pra_certify_nat_computation scaledZero

theorem successorProduct (x y : Nat) : (x+1)*y=x*y+y := Nat.succ_mul x y
pra_certify_nat_computation successorProduct

theorem reuseSuccessor (x y : Nat) : (x+1)*y=x*y+y := successorProduct x y
pra_compile_nat_certificate reuseSuccessor

theorem commutativeProduct (x y : Nat) : x*y=y*x := Nat.mul_comm x y
pra_compile_nat commutativeProduct

theorem distributeProduct (x y z : Nat) : x*(y+z)=x*y+x*z := Nat.mul_add x y z
pra_compile_nat distributeProduct

theorem localLetTerm (x y : Nat) : (let p:=x*y; p + x) = x*y+x := rfl
pra_compile_nat_certificate localLetTerm

#eval scaleAndOffset_pra_program.eval (push 7 (push 3 Fin.elim0))
#print axioms scaleAndOffset_pra_operation
#print axioms scaledZero_nat_certificate
#print axioms successorProduct_nat_certificate
#print axioms reuseSuccessor_nat_certificate
#print axioms localLetTerm_nat_certificate
#print axioms commutativeProduct_nat_pra
#print axioms distributeProduct_nat_pra
end LeanToPRA.MultiplicationTests

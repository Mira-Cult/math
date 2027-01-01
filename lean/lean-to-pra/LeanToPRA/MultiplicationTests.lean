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

namespace LeanToPRA.MultiplicationTests
open Aperture.PRA
def arithmeticMix (x n b:Nat):Nat :=
  let p:=x^n
  p.pred%b+p/b
pra_compile_nat_operation arithmeticMix
#eval (arithmeticMix_pra_program.eval (push 2 (push 3 (push 3 Fin.elim0))),
  arithmeticMix_pra_program.eval (push 2 (push 3 (push 0 Fin.elim0))))

theorem powerAtZero (x:Nat):x^0=1 := Nat.pow_zero x
pra_compile_nat powerAtZero
pra_certify_nat_computation powerAtZero

theorem powerSuccessor (x n:Nat):x^(n+1)=x^n*x := Nat.pow_succ x n
pra_compile_nat powerSuccessor

theorem modByZero (x:Nat):x%0=x := Nat.mod_zero x
pra_compile_nat modByZero

theorem divByZero (x:Nat):x/0=0 := Nat.div_zero x
pra_compile_nat divByZero

theorem divZeroLeft (x:Nat):0/x=0 := Nat.zero_div x
pra_certify_nat_computation divZeroLeft

theorem predecessorSucc (x:Nat):(x+1).pred=x := Nat.pred_succ x
pra_compile_nat predecessorSucc
pra_certify_nat_computation predecessorSucc

#print axioms arithmeticMix_pra_operation
#print axioms powerAtZero_nat_certificate
#print axioms powerSuccessor_nat_pra
#print axioms modByZero_nat_pra
#print axioms divByZero_nat_pra
#print axioms divZeroLeft_nat_certificate
#print axioms predecessorSucc_nat_certificate
end LeanToPRA.MultiplicationTests

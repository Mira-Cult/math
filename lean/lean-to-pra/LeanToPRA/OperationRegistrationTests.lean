import LeanToPRA.NatProof
set_option autoImplicit false
namespace LeanToPRA.OperationRegistrationTests
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code

def twice (x : Nat) : Nat := x+x

def twiceDictionary : ModelOperation naturalRepresentation 1 (fun v=>twice (v 0)) where
  program := add (.proj 0) (.proj 0)
  read := fun _ _ v=>plusM (v 0) (v 0)
  exactProgram := by intro M _ _ v;simp only [addE,Equations.proj]
  exactStandard := by intro v;exact runPlus _ _

pra_register_nat_operation twice using twiceDictionary

theorem twiceUnfold (x : Nat) : twice x=x+x := rfl
pra_compile_nat twiceUnfold

example : twiceUnfold_nat_pra.formula=pra_matrix[x]{x+x=x+x} := rfl

#print axioms twice_pra_operation
#print axioms twiceUnfold_nat_pra
end LeanToPRA.OperationRegistrationTests

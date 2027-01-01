import LeanToPRA.NatProof
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA.NatProofTests
open LeanToPRA
open Aperture.PRA Aperture.PRA.Object

@[calculus_source] theorem first (x y : Nat) : x+y=y+x :=
  Nat.add_comm x y

theorem second (x y z : Nat) : x+(y+z)=z+(x+y) :=
  Eq.trans (Nat.add_assoc x y z).symm (first (x+y) z)

pra_compile_nat second
pra_inspect_nat second

theorem exactSecond : second_nat_pra.formula =
  pra_matrix[x,y,z]{x + (y + z) = z + (x + y)} := rfl

#print axioms second_nat_model
#print axioms second_nat_pra

end LeanToPRA.NatProofTests

namespace LeanToPRA.NatProofTests
open LeanToPRA
open Aperture.PRA Aperture.PRA.Object
theorem inductZero (x : Nat) : 0+x=x := by
  induction x with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

pra_compile_nat inductZero

theorem tacticRewrite (x y z : Nat) : x+(y+z)=z+(x+y) := by
  rw [←Nat.add_assoc,Nat.add_comm (x+y) z]

pra_compile_nat tacticRewrite

#print axioms inductZero_nat_pra
#print axioms tacticRewrite_nat_pra
end LeanToPRA.NatProofTests

namespace LeanToPRA.NatProofTests
open LeanToPRA
open Aperture.PRA Aperture.PRA.Object
theorem registeredModel (M : Type) [Ops M] [Model M] (x y z : M) :
    x ⊕ₚ (y ⊕ₚ z) = y ⊕ₚ (x ⊕ₚ z) := by
  rw [←addAssoc,addComm x y,addAssoc]

pra_register_nat Nat.add_left_comm using registeredModel

theorem useRegistered (a b c : Nat) : a+(b+c)=b+(a+c) :=
  Nat.add_left_comm a b c

pra_compile_nat useRegistered

#print axioms useRegistered_nat_pra
end LeanToPRA.NatProofTests

namespace LeanToPRA.NatProofTests
open Lean Elab Command
open Aperture.PRA.Object

theorem unsupportedFunction (f : Nat → Nat) (x : Nat) : f x=f x := rfl
theorem unsupportedStrong (n : Nat) : n=n :=
  Nat.strongRecOn n (fun _i _=>rfl)

@[instance_reducible] def alternateAdd : HAdd Nat Nat Nat := ⟨fun _ _=>0⟩
theorem unsupportedOverload (a b : Nat) :
    @HAdd.hAdd Nat Nat Nat alternateAdd a b = 0 := rfl

run_cmd do
  for s in [`LeanToPRA.NatProofTests.unsupportedFunction,
      `LeanToPRA.NatProofTests.unsupportedStrong,
      `LeanToPRA.NatProofTests.unsupportedOverload] do
    let ok ← (do
      try
        let _ ← LeanToCalculus.run LeanToPRA.NatProof.backend s
        return true
      catch _ => return Bool.false)
    if ok then throwError "Unsupported Nat input unexpectedly compiled: {s}"
    if (LeanToCalculus.cached (←getEnv) `PRA.NatProof s).isSome then
      throwError "Invalid source acquired cache entry: {s}"

example : inductZero_nat_pra.formula=pra_matrix[x]{0 + x = x} := rfl
example : tacticRewrite_nat_pra.formula=second_nat_pra.formula := rfl

end LeanToPRA.NatProofTests

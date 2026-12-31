import PRAL2BridgeMathlib436.LiteralSubstitutionAssignment

/-! Assignment updates for the actual two syntactic substitutions.
The binder laws prove lookup equality, not false equality of encoded
environment words. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric L2Logic.Arithmetized
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
local notation "push" => L2Logic.Arithmetized.push

theorem subGuardIff {k : Nat} (num : Bool) (p x t : PR k) (xs : Fin k→M) :
    eval (subGuard num p x t) xs=O ↔ subSafeInputs num (eval p xs) (eval x xs) (eval t xs) := by
  unfold subGuard subSafeInputs
  simp only [andPRModel,isEqPRModel,constE,nonzeroPRModel,twoE,pairE]
  rw [←formValidModel p xs]
  cases num
  · simp only [Bool.false_eq_true,ite_false,constE,false_implies,true_and]
    change (if (if eval (formValidProgram p) xs=S Z then S Z else Z)=Z then Z else
      if (S Z:M)=Z then Z else if safeM false (eval x xs) (eval t xs) (eval p xs)=Z then Z else S Z)=S Z ↔ eval (formValidProgram p) xs=S Z ∧ safeM false (eval x xs) (eval t xs) (eval p xs)≠Z
    by_cases h:eval (formValidProgram p) xs=S Z <;> by_cases s:safeM false (eval x xs) (eval t xs) (eval p xs)=Z <;>
      simp [h,s,Equations.nz,show (Z:M)≠S Z from fun h=>Equations.nz Z h.symm]
  · simp only [ite_true,isEqPRModel,constE,true_implies]
    rw [←termValidModel t xs]
    change (if (if eval (formValidProgram p) xs=S Z then S Z else Z)=Z then Z else
      if (if eval (termValidProgram t) xs=S Z then S Z else Z)=Z then Z else if safeM true (eval x xs) (eval t xs) (eval p xs)=Z then Z else S Z)=S Z ↔ eval (formValidProgram p) xs=S Z ∧ eval (termValidProgram t) xs=S Z ∧ safeM true (eval x xs) (eval t xs) (eval p xs)≠Z
    by_cases h:eval (formValidProgram p) xs=S Z <;> by_cases g:eval (termValidProgram t) xs=S Z <;> by_cases s:safeM true (eval x xs) (eval t xs) (eval p xs)=Z <;>
      simp [h,g,s,Equations.nz,show (Z:M)≠S Z from fun h=>Equations.nz Z h.symm]

#print axioms subGuardIff
end L2Logic.CodedOmega.Literal.ModelArithmetic

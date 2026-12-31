import PRAL2BridgeMathlib436.LiteralAssignmentUpdates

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

theorem subSafeImpLeft (num : Bool) (x t p q : M) (h:subSafeInputs num (codeTwoM 3 p q) x t) : subSafeInputs num p x t := by
  refine ⟨((formImpValid _ _).mp h.1).1,h.2.1,?_⟩
  intro e
  apply h.2.2
  rw [safeImp,ite_eq_left e]

theorem subSafeImpRight (num : Bool) (x t p q : M) (h:subSafeInputs num (codeTwoM 3 p q) x t) : subSafeInputs num q x t := by
  refine ⟨((formImpValid _ _).mp h.1).2,h.2.1,?_⟩
  intro e
  apply h.2.2
  rw [safeImp,e]
  split <;> rfl

theorem subSafeNeg (num : Bool) (x t p : M) (h:subSafeInputs num (codeOneM 4 p) x t) : subSafeInputs num p x t :=
  ⟨(formNegValid _).mp h.1,h.2.1,by intro e;apply h.2.2;rw [safeNeg,e]⟩

def matchingBinder (num : Bool) (tag : Nat) : Prop := num=true∧tag=5∨num=false∧tag=6

theorem subSafeAllChild (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x t X p : M)
    (h:subSafeInputs num (codeTwoM tag X p) x t) (notShadow:¬(matchingBinder num tag∧X=x)) :
    subSafeInputs num p x t := by
  refine ⟨(formAllValid tag ht _ _).mp h.1,h.2.1,?_⟩
  intro e
  apply h.2.2
  rw [safeAll num tag ht]
  by_cases mt:matchingBinder num tag
  · have ne:X≠x:=fun h=>notShadow ⟨mt,h⟩
    change num=true∧tag=5∨num=false∧tag=6 at mt
    rw [ite_eq_left mt,ite_eq_right ne,e]
    split <;> split <;> rfl
  · change ¬(num=true∧tag=5∨num=false∧tag=6) at mt
    rw [ite_eq_right mt,e]

theorem subBinderNumberSafe (x t X p : M) (ne:X≠x) (h:subSafeInputs true (codeTwoM 5 X p) x t) :
    occursM X t=Z := by
  by_contra no
  apply h.2.2
  rw [safeAll true 5 (Or.inl rfl),ite_eq_left (by simp),ite_eq_right ne,ite_eq_left rfl,ite_eq_right no]

theorem subBinderSetSafe (x t X p : M) (ne:X≠x) (h:subSafeInputs false (codeTwoM 6 X p) x t) :
    X≠t := by
  intro e
  apply h.2.2
  rw [safeAll false 6 (Or.inr rfl),ite_eq_left (by simp),ite_eq_right ne,ite_eq_right (by decide : false≠true),ite_eq_left e]

#print axioms subSafeAllChild
#print axioms subBinderSetSafe
end L2Logic.CodedOmega.Literal.ModelArithmetic

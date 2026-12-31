import PRAL2BridgeMathlib436.LiteralFormulaSubstitutionValidity
import PRAL2BridgeMathlib436.LiteralFormulaScopeGuard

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

def updateWord (x v a : M) := consN (pairN x v) a

theorem lookupUpdate (x v a i : M) :
    lookupM (updateWord x v a) i=if x=i then v else lookupM a i:=lookupPush a x v i

theorem lookupShadow (x v w a i : M) :
    lookupM (updateWord x v (updateWord x w a)) i=lookupM (updateWord x v a) i := by
  rw [lookupUpdate,lookupUpdate,lookupUpdate]
  by_cases e:x=i <;> simp [e]

theorem lookupCommute (x X v w a i : M) (ne:x≠X) :
    lookupM (updateWord x v (updateWord X w a)) i=
      lookupM (updateWord X w (updateWord x v a)) i := by
  rw [lookupUpdate,lookupUpdate,lookupUpdate,lookupUpdate]
  by_cases e:x=i <;> by_cases f:X=i
  · exact False.elim (ne (e.trans f.symm))
  · simp [e,f]
  · simp [e,f]
  · simp [e,f]

def subUpdateA (num : Bool) (x t a : M) := if num then updateWord x (termEvalM a t) a else a
def subUpdateB (num : Bool) (x t b : M) := if num then b else updateWord x (lookupM b t) b
def binderUpdateA (tag : Nat) (X v a : M) := if tag=5 then updateWord X v a else a
def binderUpdateB (tag : Nat) (X v b : M) := if tag=6 then updateWord X v b else b

def subSafeInputs (num : Bool) (p x t : M) : Prop :=
  formHeightM p≠Z ∧ (num=true→termHeightM t≠Z) ∧ safeM num x t p≠Z

def subGuard {k : Nat} (num : Bool) (p x t : PR k) : PR k :=
  andPR (isEqPR (formValidProgram p) (constant 1))
    (andPR (if num then isEqPR (termValidProgram t) (constant 1) else constant 1)
      (nonzeroPR (two (safePR num) (Aperture.Code.pair x t) p)))

#print axioms lookupShadow
#print axioms lookupCommute
end L2Logic.CodedOmega.Literal.ModelArithmetic

import PRAL2BridgeMathlib436.LiteralSubstitutionSafety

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

theorem scopeBinderShadow (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x t X p a b v : M)
    (h:subSafeInputs num (codeTwoM tag X p) x t) (shadow:matchingBinder num tag∧X=x) :
    scopedInputs p (binderUpdateA tag X v a) (binderUpdateB tag X v b)
      (binderUpdateA tag X v (subUpdateA num x t a)) (binderUpdateB tag X v (subUpdateB num x t b)) := by
  refine ⟨(formAllValid tag ht _ _).mp h.1,?_,?_⟩
  all_goals
    intro i hi hf
    obtain ⟨mt,e⟩:=shadow
    subst X
    rcases mt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [binderUpdateA,binderUpdateB,subUpdateA,subUpdateB,ite_true,ite_false,show (5:Nat)≠6 from by decide,
        show (6:Nat)≠5 from by decide,Bool.false_eq_true,lookupShadow]

theorem scopeBinderCommute (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (x t X p a b v : M)
    (h:subSafeInputs num (codeTwoM tag X p) x t) (notShadow:¬(matchingBinder num tag∧X=x)) :
    scopedInputs p (subUpdateA num x t (binderUpdateA tag X v a)) (subUpdateB num x t (binderUpdateB tag X v b))
      (binderUpdateA tag X v (subUpdateA num x t a)) (binderUpdateB tag X v (subUpdateB num x t b)) := by
  refine ⟨(formAllValid tag ht _ _).mp h.1,?_,?_⟩
  · intro i hi hf
    cases num <;> rcases ht with rfl|rfl
    · simp [binderUpdateA,subUpdateA]
    · simp [binderUpdateA,subUpdateA]
    · have ne:X≠x:=fun e=>notShadow ⟨Or.inl ⟨rfl,rfl⟩,e⟩
      have eo:=termOccurrenceSound t X v a (h.2.1 rfl) (subBinderNumberSafe _ _ _ _ ne h)
      simp only [binderUpdateA,subUpdateA,ite_true]
      change lookupM (updateWord x (termEvalM (updateWord X v a) t) (updateWord X v a)) i=lookupM (updateWord X v (updateWord x (termEvalM a t) a)) i
      rw [show termEvalM (updateWord X v a) t=termEvalM a t from eo]
      exact lookupCommute _ _ _ _ _ _ (Ne.symm ne)
    · simp [binderUpdateA,subUpdateA]
  · intro i hi hf
    cases num <;> rcases ht with rfl|rfl
    · simp [binderUpdateB,subUpdateB]
    · have ne:X≠x:=fun e=>notShadow ⟨Or.inr ⟨rfl,rfl⟩,e⟩
      have en:=subBinderSetSafe _ _ _ _ ne h
      simp only [binderUpdateB,subUpdateB,ite_true,Bool.false_eq_true,ite_false]
      have lu:lookupM (updateWord X v b) t=lookupM b t:=by rw [lookupUpdate,ite_eq_right en]
      rw [lu]
      exact lookupCommute _ _ _ _ _ _ (Ne.symm ne)
    · simp [binderUpdateB,subUpdateB]
    · simp [binderUpdateB,subUpdateB]

#print axioms scopeBinderShadow
#print axioms scopeBinderCommute
end L2Logic.CodedOmega.Literal.ModelArithmetic

import PRAL2BridgeMathlib436.LiteralSubstitutionAtomic

/-! Branch guards and local numeric laws for capture-safe substitution
under actual number and set-index binders. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def shadowTest (num : Bool) (tag : Nat) : PR 5 :=
  if (num=true∧tag=5∨num=false∧tag=6) then isEqPR subLeft subX else .zero

def shadowBranch (num : Bool) (tag : Nat) (shadow : Bool) : PR 5 :=
  if shadow then shadowTest num tag else boolNot (shadowTest num tag)

def binderSubGuard (num : Bool) (tag : Nat) (shadow : Bool) : PR 5 :=
  andPR (isEqPR (subTagGuard num tag) (constant 1)) (shadowBranch num tag shadow)

theorem shadowTestIff {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 5→M) :
    eval (shadowTest num tag) xs=O ↔ matchingBinder num tag∧F (G (xs 4))=xs 3 := by
  unfold shadowTest matchingBinder
  split
  · rename_i h
    simp only [isEqPRModel,subLeft,formLeft,formBody,subP,subX,oneE,Equations.proj]
    change (if F (G (xs 4))=xs 3 then O else Z)=O ↔ _
    by_cases e:F (G (xs 4))=xs 3 <;> simp [h,e,O]; exact fun e=>Equations.nz Z e.symm
  · rename_i h
    simp [Equations.zero,show (Z:M)≠O from fun h=>Equations.nz Z h.symm,h]

theorem shadowTestBoolean {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 5→M) :
    eval (shadowTest num tag) xs=Z∨eval (shadowTest num tag) xs=O := by
  unfold shadowTest
  split
  · rw [isEqPRModel]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [Equations.zero];exact Or.inl rfl

theorem shadowBranchIff {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (shadow : Bool) (xs : Fin 5→M) :
    eval (shadowBranch num tag shadow) xs=O ↔ if shadow then matchingBinder num tag∧F (G (xs 4))=xs 3 else ¬(matchingBinder num tag∧F (G (xs 4))=xs 3) := by
  cases shadow
  · unfold shadowBranch boolNot
    simp only [Bool.false_eq_true,ite_false,chooseE,constE,Equations.zero,condModel]
    rw [←shadowTestIff num tag xs]
    rcases shadowTestBoolean num tag xs with h|h <;> rw [h] <;> simp [O,Equations.nz,show (Z:M)≠S Z from fun h=>Equations.nz Z h.symm]; rfl
  · exact shadowTestIff num tag xs

theorem binderSubGuardRead {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (shadow : Bool) (xs : Fin 5→M)
    (h:eval (binderSubGuard num tag shadow) xs=O) :
    subSafeInputs num (xs 4) (xs 3) (xs 2) ∧ F (xs 4)=lit tag ∧
      (if shadow then matchingBinder num tag∧F (G (xs 4))=xs 3 else ¬(matchingBinder num tag∧F (G (xs 4))=xs 3)) := by
  rw [binderSubGuard,andPRModel,isEqPRModel,constE] at h
  have gg:eval (subTagGuard num tag) xs=lit 1:=by
    by_contra ne
    rw [ite_eq_right ne,ite_eq_left rfl] at h
    exact Equations.nz Z h.symm
  rw [gg,ite_eq_left rfl,ite_eq_right (Equations.nz (Z:M))] at h
  obtain ⟨s,t⟩:=subTagGuardRead num tag xs gg
  exact ⟨s,t,(shadowBranchIff num tag shadow xs).mp h⟩

theorem binderSubGuardProof (num : Bool) (tag : Nat) (shadow : Bool) (ts : Fin 5→Term)
    (g:D T Γ (graph (subTagGuard num tag) ts (.num 1))) (b:D T Γ (graph (shadowBranch num tag shadow) ts (.num 1))) :
    D T Γ (graph (binderSubGuard num tag shadow) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts g b
  intro M _ _ xs h r
  rw [binderSubGuard,andPRModel,isEqPRModel,constE,h]
  rw [ite_eq_left (show (O:M)=lit 1 from rfl),ite_eq_right (Equations.nz (Z:M))]
  exact r

theorem subShadowSplit (num : Bool) (tag : Nat) (ts : Fin 5→Term)
    (g:D T Γ (graph (subTagGuard num tag) ts (.num 1))) (goal:L2.Form)
    (cases:∀ shadow,D T (Γ++[graph (shadowBranch num tag shadow) ts (.num 1)]) goal) : D T Γ goal := by
  refine graphFiniteCaseSplit (subTagGuard num tag) [shadowBranch num tag false,shadowBranch num tag true] ?_ ts g goal ?_
  · intro M _ _ xs _
    rcases shadowTestBoolean num tag xs with e|e
    · refine ⟨shadowBranch num tag false,by simp,?_⟩
      apply (shadowBranchIff num tag false xs).mpr
      rw [←shadowTestIff num tag xs,e]
      exact fun h=>Equations.nz Z h.symm
    · exact ⟨shadowBranch num tag true,by simp,e⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact cases false
    · exact cases true

def binderSubBody (num : Bool) (shadow : Bool) : PR 5 :=
  if shadow then subRight else subResult num subRight subX subT

theorem subBinderBodyCodeModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (shadow : Bool) (xs : Fin 5→M)
    (hh:eval (binderSubGuard num tag shadow) xs=O) :
    eval (subResult num subP subX subT) xs=eval (code2 tag subLeft (binderSubBody num shadow)) xs := by
  obtain ⟨_,t,s⟩:=binderSubGuardRead num tag shadow xs hh
  have e:xs 4=codeTwoM tag (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
  simp only [subResultModel,code2Model,subP,subX,subT,subLeft,formLeft,formBody,oneE,Equations.proj]
  change subFormM num (xs 3) (xs 2) (xs 4)=codeTwoM tag (F (G (xs 4))) (eval (binderSubBody num shadow) xs)
  conv_lhs=>rw [e]
  rw [subFormAll num tag ht]
  cases shadow
  · have s' : ¬((num=true∧tag=5∨num=false∧tag=6)∧F (G (xs 4))=xs 3):=s
    rw [ite_eq_right s']
    simp only [binderSubBody,Bool.false_eq_true,ite_false,subResultModel,subRight,formRight,formBody,subP,subX,subT,oneE,Equations.proj]
    rfl
  · have s' : (num=true∧tag=5∨num=false∧tag=6)∧F (G (xs 4))=xs 3:=s
    rw [ite_eq_left s']
    simp only [binderSubBody,ite_true,subRight,formRight,formBody,subP,oneE,Equations.proj]
    rfl

#print axioms binderSubGuardRead
#print axioms subShadowSplit
#print axioms subBinderBodyCodeModel
end L2Logic.CodedOmega.Literal.L2Transfer

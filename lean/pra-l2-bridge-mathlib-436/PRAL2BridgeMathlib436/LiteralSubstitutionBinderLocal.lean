import PRAL2BridgeMathlib436.LiteralSubstitutionBinderGuard

/-! Binder-local object guards for substitution: the original scope
theorem pays the shadowing and commuting-environment equalities. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def bindA (tag : Nat) : PR 6:=quantA tag subA subLeft
def bindB (tag : Nat) : PR 6:=quantB tag subB subLeft
def targetA (num : Bool) (tag : Nat) : PR 6:=quantA tag (subAProg num subX subT subA) subLeft
def targetB (num : Bool) (tag : Nat) : PR 6:=quantB tag (subBProg num subX subT subB) subLeft
def sourceA (num : Bool) (tag : Nat) (shadow : Bool) : PR 6:=
  if shadow then bindA tag else subAProg num (shifted subX) (shifted subT) (bindA tag)
def sourceB (num : Bool) (tag : Nat) (shadow : Bool) : PR 6:=
  if shadow then bindB tag else subBProg num (shifted subX) (shifted subT) (bindB tag)

theorem bindAModel {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 6→M) :
    eval (bindA tag) xs=binderUpdateA tag (F (G (xs 5))) (xs 0) (xs 2) := by
  unfold bindA quantA binderUpdateA
  split
  · rw [L2Logic.Arithmetized.push,incE,pairE,pairE,evalShifted,evalShifted,subLeft,formLeft,formBody,oneE,oneE,subP,subA,Equations.proj,Equations.proj,Equations.proj];rfl
  · rw [evalShifted,subA,Equations.proj];rfl

theorem bindBModel {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 6→M) :
    eval (bindB tag) xs=binderUpdateB tag (F (G (xs 5))) (xs 0) (xs 1) := by
  unfold bindB quantB binderUpdateB
  split
  · rw [L2Logic.Arithmetized.push,incE,pairE,pairE,evalShifted,evalShifted,subLeft,formLeft,formBody,oneE,oneE,subP,subB,Equations.proj,Equations.proj,Equations.proj];rfl
  · rw [evalShifted,subB,Equations.proj];rfl

theorem targetAModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 6→M) :
    eval (targetA num tag) xs=binderUpdateA tag (F (G (xs 5))) (xs 0) (subUpdateA num (xs 4) (xs 3) (xs 2)) := by
  unfold targetA quantA binderUpdateA
  split
  · rw [L2Logic.Arithmetized.push,incE,pairE,pairE,evalShifted,evalShifted,subAProgModel,subLeft,formLeft,formBody,oneE,oneE,subP,subX,subT,subA]
    simp only [Equations.proj];rfl
  · rw [evalShifted,subAProgModel,subX,subT,subA]
    simp only [Equations.proj];rfl

theorem targetBModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 6→M) :
    eval (targetB num tag) xs=binderUpdateB tag (F (G (xs 5))) (xs 0) (subUpdateB num (xs 4) (xs 3) (xs 1)) := by
  unfold targetB quantB binderUpdateB
  split
  · rw [L2Logic.Arithmetized.push,incE,pairE,pairE,evalShifted,evalShifted,subBProgModel,subLeft,formLeft,formBody,oneE,oneE,subP,subX,subT,subB]
    simp only [Equations.proj];rfl
  · rw [evalShifted,subBProgModel,subX,subT,subB]
    simp only [Equations.proj];rfl

theorem sourceAModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (shadow : Bool) (xs : Fin 6→M) :
    eval (sourceA num tag shadow) xs=if shadow then binderUpdateA tag (F (G (xs 5))) (xs 0) (xs 2)
      else subUpdateA num (xs 4) (xs 3) (binderUpdateA tag (F (G (xs 5))) (xs 0) (xs 2)) := by
  cases shadow
  · simp only [sourceA,Bool.false_eq_true,ite_false,subAProgModel,evalShifted,subX,subT,Equations.proj,bindAModel];rfl
  · exact bindAModel tag xs

theorem sourceBModel {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (shadow : Bool) (xs : Fin 6→M) :
    eval (sourceB num tag shadow) xs=if shadow then binderUpdateB tag (F (G (xs 5))) (xs 0) (xs 1)
      else subUpdateB num (xs 4) (xs 3) (binderUpdateB tag (F (G (xs 5))) (xs 0) (xs 1)) := by
  cases shadow
  · simp only [sourceB,Bool.false_eq_true,ite_false,subBProgModel,evalShifted,subX,subT,Equations.proj,bindBModel];rfl
  · exact bindBModel tag xs

theorem shiftedBinderRead {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (shadow : Bool) (xs : Fin 6→M)
    (h:eval (shifted (binderSubGuard num tag shadow)) xs=O) :
    subSafeInputs num (xs 5) (xs 4) (xs 3) ∧ F (xs 5)=lit tag ∧
      (if shadow then matchingBinder num tag∧F (G (xs 5))=xs 4 else ¬(matchingBinder num tag∧F (G (xs 5))=xs 4)) := by
  rw [evalShifted] at h
  exact binderSubGuardRead num tag shadow (fun i=>xs i.succ) h

theorem binderScopeGuard (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (shadow : Bool) (ts : Fin 6→Term)
    (g:D T Γ (graph (shifted (binderSubGuard num tag shadow)) ts (.num 1))) :
    D T Γ (graph (scopeGuard (shifted subRight) (sourceA num tag shadow) (sourceB num tag shadow) (targetA num tag) (targetB num tag)) ts (.num 1)) := by
  apply graphFromModelPredicateImp _ _ ?_ ts g
  intro M _ _ xs hh
  obtain ⟨hs,te,sh⟩:=shiftedBinderRead num tag shadow xs hh
  have eq:xs 5=codeTwoM tag (F (G (xs 5))) (G (G (xs 5))):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
  have hsafe:subSafeInputs num (codeTwoM tag (F (G (xs 5))) (G (G (xs 5)))) (xs 4) (xs 3):=eq ▸ hs
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  simp only [evalShifted,subRight,formRight,formBody,oneE,subP,Equations.proj,sourceAModel,sourceBModel,targetAModel,targetBModel]
  cases shadow
  · exact scopeBinderCommute num tag ht (xs 4) (xs 3) (F (G (xs 5))) (G (G (xs 5))) (xs 2) (xs 1) (xs 0) hsafe sh
  · exact scopeBinderShadow num tag ht (xs 4) (xs 3) (F (G (xs 5))) (G (G (xs 5))) (xs 2) (xs 1) (xs 0) hsafe sh

theorem binderChildGuard (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (ts : Fin 6→Term)
    (g:D T Γ (graph (shifted (binderSubGuard num tag false)) ts (.num 1))) :
    D T Γ (graph (subGuard num (shifted subRight) (shifted subX) (shifted subT)) ts (.num 1)) := by
  apply graphFromModelPredicateImp _ _ ?_ ts g
  intro M _ _ xs hh
  obtain ⟨hs,te,sh⟩:=shiftedBinderRead num tag false xs hh
  have eq:xs 5=codeTwoM tag (F (G (xs 5))) (G (G (xs 5))):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
  apply (subGuardIff _ _ _ _ xs).mpr
  simp only [evalShifted,subRight,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
  exact subSafeAllChild num tag ht (xs 4) (xs 3) (F (G (xs 5))) (G (G (xs 5))) (eq ▸ hs) sh

theorem binderChildLess (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) :
    ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin 6→M,
      eval (shifted (binderSubGuard num tag false)) xs=O→eval (shifted subRight) xs<ₚeval (shifted subP) xs := by
  intro M _ _ xs hh
  obtain ⟨_,te,_⟩:=shiftedBinderRead num tag false xs hh
  simp only [evalShifted,subRight,formRight,formBody,oneE,subP,Equations.proj]
  change G (G (xs 5))<ₚxs 5
  have eq:xs 5=codeTwoM tag (F (G (xs 5))) (G (G (xs 5))):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
  conv_rhs=>rw [eq]
  exact codeTwoRightSmall tag (by omega) _ _

#print axioms binderScopeGuard
#print axioms binderChildGuard
#print axioms binderChildLess
end L2Logic.CodedOmega.Literal.L2Transfer

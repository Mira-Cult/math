import OrdinalAnalysisAdaptersBuchholzMathlib436.UFunctor
import OrdinalAnalysis.OrdinaryBHCoherence
set_option autoImplicit false
namespace OrdinalAnalysis.BuchholzTail
open ClassicalBuchholz.URemainder
open Capability.Operator
universe u
variable {F G : OrderFunctor.{u}}

def extendLabel (I : FunctorEmbedding F G) (A : RelationalOrder.{u}) :
    (extendedFunctor F |>.obj A).Carrier→(extendedFunctor G |>.obj A).Carrier
  | .prefix l=>.prefix l
  | .separator=>.separator
  | .tail t=>.tail ((I.component A).embed t)

def extendComponent (I : FunctorEmbedding F G) (A : RelationalOrder.{u}) :
    RelationalEmbedding ((extendedFunctor F).obj A) ((extendedFunctor G).obj A) where
  embed:=extendLabel I A
  injective:=by
    intro a b h
    cases a <;> cases b <;> simp [extendLabel] at h
    · injection h with e;exact congrArg Extended.prefix e
    · rfl
    · injection h with e;exact congrArg Extended.tail ((I.component A).injective _ _ e)
  exact:=by
    intro a b
    cases a <;> cases b <;> simp [extendLabel,extendedFunctor,extendedOrder,Extended.before,(I.component A).exact]

/-- Extend an actual tail embedding by fixing the U prefix and separator. -/
def extendFunctorEmbedding (I : FunctorEmbedding F G) :
    FunctorEmbedding (extendedFunctor F) (extendedFunctor G) where
  component:=extendComponent I
  natural:=by
    intro A B f x
    cases x
    · rfl
    · rfl
    · exact congrArg Extended.tail (I.natural f _)

theorem extendedPreservesSupport (I : FunctorEmbedding F G)
    {SF : FiniteSupport F} {SG : FiniteSupport G}
    (h : OrdinaryBH.PreservesSupport I SF SG) :
    OrdinaryBH.PreservesSupport (extendFunctorEmbedding I) (extendedSupport F SF) (extendedSupport G SG) := by
  intro A x
  cases x
  · rfl
  · rfl
  · exact h _ _

theorem extendedInitial (I : FunctorEmbedding F G) (A : RelationalOrder.{u})
    (h : (I.component A).InitialImage) : ((extendFunctorEmbedding I).component A).InitialImage := by
  intro x y he
  cases y with
  | «prefix» l => exact ⟨.prefix l,rfl⟩
  | separator => exact ⟨.separator,rfl⟩
  | tail t=>
    cases x with
    | «prefix» l=>cases he
    | separator=>cases he
    | tail v=>
      obtain ⟨u,hu⟩:=h v t he
      exact ⟨.tail u,congrArg Extended.tail hu⟩

theorem extendCompose {H : OrderFunctor.{u}} (I : FunctorEmbedding F G) (J : FunctorEmbedding G H) :
    extendFunctorEmbedding (I.comp J)=(extendFunctorEmbedding I).comp (extendFunctorEmbedding J) := by
  apply OrdinaryBH.embeddingExt
  intro A x
  cases x <;> rfl

#print axioms extendedInitial
#print axioms extendedPreservesSupport
end OrdinalAnalysis.BuchholzTail

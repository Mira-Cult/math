import OrderGradedTyping
set_option autoImplicit false
namespace NativeLongAsk.OrderGradedTyping
open NativeLongAsk OrderPotential

/-- Every ordinary forward type-beta step retains the original finite
kind grade. This is needed for subject reduction, not a global
normalization assumption. -/
theorem gradedStep {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : TyStep a b) (ha : Graded g Δ a k) (hc : ContextOK g Δ) :
    Graded g Δ b k := by
  induction h generalizing Δ k with
  | beta k b a =>
    cases ha with
    | app hf hx =>
      cases hf with
      | lam hk hb=>exact gradedPlug hc hb hx
  | arrL h ih =>
    cases ha with
    | arr h₁ h₂=>exact .arr (ih h₁ hc) h₂
  | arrR h ih =>
    cases ha with
    | arr h₁ h₂=>exact .arr h₁ (ih h₂ hc)
  | all h ih =>
    cases ha with
    | all hk hb=>exact .all hk (ih hb (hc.cons hk))
  | lam h ih =>
    cases ha with
    | lam hk hb=>exact .lam hk (ih hb (hc.cons (allowedChildren hk).1))
  | appL h ih =>
    cases ha with
    | app hf hx=>exact .app (ih hf hc) hx
  | appR h ih =>
    cases ha with
    | app hf hx=>exact .app hf (ih hx hc)

#print axioms gradedStep
end NativeLongAsk.OrderGradedTyping
import OrderTypeConfluence
import OrderCPSGraded
import OrderGradedReduction
set_option autoImplicit false
namespace NativeLongAsk.OrderGradedTyping
open NativeLongAsk OrderPotential TypeConfluence

theorem Multi.arrInv {t u : Ty} (h : Multi Par t u) :
    ∀ a b,t=.arr a b→∃ c d,u=.arr c d ∧ Multi Par a c ∧ Multi Par b d := by
  induction h with
  | refl =>
    intro a b e
    exact ⟨a,b,e,.refl _,.refl _⟩
  | next h _ ih =>
    intro a b e
    cases e
    cases h with
    | arr h k =>
      obtain ⟨c,d,eq,hc,hd⟩ := ih _ _ rfl
      exact ⟨c,d,eq,.next h hc,.next k hd⟩

theorem Multi.allInv {t u : Ty} (h : Multi Par t u) :
    ∀ k a,t=.all k a→∃ b,u=.all k b ∧ Multi Par a b := by
  induction h with
  | refl =>
    intro k a e
    exact ⟨a,e,.refl _⟩
  | next h _ ih =>
    intro k a e
    cases e
    cases h with
    | all h =>
      obtain ⟨b,eq,hb⟩ := ih _ _ rfl
      exact ⟨b,eq,.next h hb⟩

theorem stepsConversion {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : Multi TyStep a b) (ha : Graded g Δ a k) (hc : ContextOK g Δ) :
    Conversion g Δ k a b := by
  induction h with
  | refl=>exact .refl ha
  | next h _ ih=>
    have hb:=gradedStep h ha hc
    exact .trans (.edge h ha hb) (ih hb)

theorem Conversion.arrInv {g : Nat} {Δ : List Kind} {a b c d : Ty}
    (h : Conversion g Δ .star (.arr a b) (.arr c d)) (hc : ContextOK g Δ) :
    Conversion g Δ .star a c ∧ Conversion g Δ .star b d := by
  obtain ⟨z,hz,hz'⟩ := tyEqCommon (OrderCPS.Conversion.rawEq h)
  obtain ⟨a',b',ha',ha,hb⟩ := Multi.arrInv hz a b rfl
  obtain ⟨c',d',hc',hC,hD⟩ := Multi.arrInv hz' c d rfl
  obtain ⟨e₁,e₂⟩ := Ty.arr.inj (ha'.symm.trans hc')
  subst c';subst d'
  obtain ⟨h₁,h₂⟩ := h.endpoints
  cases h₁ with
  | arr hA hB =>
    cases h₂ with
    | arr hC' hD' =>
      exact ⟨.trans (stepsConversion ha.sequential hA hc) (.symm (stepsConversion hC.sequential hC' hc)),
        .trans (stepsConversion hb.sequential hB hc) (.symm (stepsConversion hD.sequential hD' hc))⟩

theorem Conversion.allInv {g : Nat} {Δ : List Kind} {k l : Kind} {a b : Ty}
    (h : Conversion g Δ .star (.all k a) (.all l b)) (hc : ContextOK g Δ) :
    k=l ∧ Conversion g (k::Δ) .star a b := by
  obtain ⟨z,hz,hz'⟩ := tyEqCommon (OrderCPS.Conversion.rawEq h)
  obtain ⟨a',ha',ha⟩ := Multi.allInv hz k a rfl
  obtain ⟨b',hb',hb⟩ := Multi.allInv hz' l b rfl
  obtain ⟨e₁,e₂⟩ := Ty.all.inj (ha'.symm.trans hb')
  subst l;subst b'
  obtain ⟨h₁,h₂⟩ := h.endpoints
  cases h₁ with
  | all hk hA =>
    cases h₂ with
    | all _ hB=>
      exact ⟨rfl,.trans (stepsConversion ha.sequential hA (hc.cons hk))
        (.symm (stepsConversion hb.sequential hB (hc.cons hk)))⟩

#print axioms Conversion.arrInv
#print axioms Conversion.allInv
end NativeLongAsk.OrderGradedTyping
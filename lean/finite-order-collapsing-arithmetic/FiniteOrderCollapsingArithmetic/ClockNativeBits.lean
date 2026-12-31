import FiniteOrderCollapsingArithmetic.ClockNativeRawLegal

namespace FiniteTrace.ClockNative.Raw
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding FiniteTrace.PRCourse
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def Bit (a : M) : Prop := a=Z ∨ a=O

theorem cond_bit (a b c : M) (hb : Bit b) (hc : Bit c) : Bit (cond a b c) := by
  by_cases h : a=Z
  · rw [h,condZ]
    exact hb
  · rw [condNZ h]
    exact hc

theorem eqv_bit (a b c d : M) (hc : Bit c) (hd : Bit d) : Bit (eqv a b c d) := by
  by_cases h : a=b
  · rw [Exec.eqvHit _ _ h]
    exact hc
  · rw [Exec.eqvMiss _ _ h]
    exact hd

/-- The actual raw course's local update always returns a genuine bit,
even when the previous table contains malformed values. -/
theorem legalStep_bit (t tab : M) : Bit (at2 legalStep t tab) := by
  unfold at2 legalStep
  simp only [Exec.eqvE,pra_eval,lit]
  repeat first | apply cond_bit | apply eqv_bit | exact Or.inl rfl | exact Or.inr rfl

theorem legalCode_bit (t : M) : Bit (at1 legalCode t) := by
  rw [legal_at,courseEqM]
  exact legalStep_bit _ _

theorem strictCode_bit (x y : M) : Bit (at2 strictCode x y) := by
  unfold at2 strictCode
  simp only [Exec.eqvE,pra_eval,lit]
  repeat first | apply eqv_bit | exact Or.inl rfl | exact Or.inr rfl

#print axioms legalCode_bit
#print axioms strictCode_bit
end FiniteTrace.ClockNative.Raw

import OrdinalAnalysisAdaptersAggregate436.RuntimeCodes
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open Aperture.Code Aperture.KB Aperture.Bridge
open Aperture.Batch (encode decode decoded encoded)

theorem encodeEq (a b c d : Nat) : encode a b=encode c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have e := congrArg decode h
    rw [decoded,decoded] at e
    exact Prod.mk.inj e
  · rintro ⟨rfl,rfl⟩;rfl

theorem taggedEq (a b c d : Nat) : tagged a b=tagged c d ↔ a=c ∧ b=d := by
  simp [tagged,encodeEq]

theorem shapeCodeInjective (a b : Shape) (h : shapeCode a=shapeCode b) : a=b := by
  cases a <;> cases b <;> simp [shapeCode,taggedEq,encodeEq] at h
  all_goals first
    | subst_vars; rfl
    | congr
      · exact shapeCodeInjective _ _ h.1
      · exact shapeCodeInjective _ _ h.2
    | congr
      exact shapeCodeInjective _ _ h

mutual
theorem valueCodeInjective (a b : SValue) (h : valueCode a=valueCode b) : a=b := by
  cases a <;> cases b <;> simp [valueCode,taggedEq,encodeEq] at h
  all_goals first
    | rfl
    | congr
      · exact shapeCodeInjective _ _ h.1
      · exact envCodeInjective _ _ h.2
    | congr
      · exact valueCodeInjective _ _ h.1
      · exact valueCodeInjective _ _ h.2
    | congr
      exact valueCodeInjective _ _ h
theorem envCodeInjective (a b : List SValue) (h : envCode a=envCode b) : a=b := by
  cases a <;> cases b <;> simp [envCode,encodeEq] at h
  · rfl
  · congr
    · exact valueCodeInjective _ _ h.1
    · exact envCodeInjective _ _ h.2
end

theorem taskCodeInjective (a b : STask) (h : taskCode a=taskCode b) : a=b := by
  cases a <;> cases b <;> simp [taskCode,taggedEq,encodeEq] at h
  · rw [shapeCodeInjective _ _ h.1,envCodeInjective _ _ h.2]
  · rw [valueCodeInjective _ _ h.1,valueCodeInjective _ _ h.2]
  · rw [valueCodeInjective _ _ h]

#print axioms valueCodeInjective
#print axioms taskCodeInjective
end NativeLongAsk.OrderSemantic
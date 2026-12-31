import AddressedCPSLogicalRelation
namespace NativeQuery.AddressedCPSSyntaxEquations
open NativeLongAsk NativeAnnotationErasure
open AddressedCPSCompiler AddressedTypeTranslation NativeTypedBuilders NativeSelectedSemantics
open Aperture.Pure.Oracle (E IsValue)
open Aperture.Tier (rename bump)
open Aperture.Tier.Native.Ask (Check)

theorem tmCtxCastTerm {g κ Γ Δ a} (e : Γ=Δ) (x : Tm g κ Γ a) :
    (e ▸ x : Tm g κ Δ a).term = x.term := by cases e; rfl

theorem tmTyCastTerm {g κ Γ a b} (e : a=b) (x : Tm g κ Γ a) :
    (e ▸ x : Tm g κ Γ b).term = x.term := by cases e; rfl

theorem tmCastAnyTerm {g κ Γ Δ a b} (e : Tm g κ Γ a = Tm g κ Δ b) (x : Tm g κ Γ a)
    (h : Γ=Δ) (h' : a=b) :
    (cast e x).term = x.term := by cases h; cases h'; rfl

theorem tmMprAnyTerm {g κ Γ Δ a b} (e : Tm g κ Γ a = Tm g κ Δ b) (x : Tm g κ Δ b)
    (h : Γ=Δ) (h' : a=b) :
    (Eq.mpr e x).term = x.term := by cases h; cases h'; rfl

theorem tmMprTyTerm {g κ Γ a b} (e : Tm g κ Γ a = Tm g κ Γ b) (x : Tm g κ Γ b)
    (h : a=b) : (Eq.mpr e x).term = x.term := tmMprAnyTerm e x rfl h

theorem tmMprCtxTerm {g κ Γ Δ a} (e : Tm g κ Γ a = Tm g κ Δ a) (x : Tm g κ Δ a)
    (h : Γ=Δ) : (Eq.mpr e x).term = x.term := tmMprAnyTerm e x h rfl

set_option linter.unusedSimpArgs false
theorem genValLow {g} {Γ : List ATy} {t j a} (d : Check g (Γ.map (rename (bump j))) t a)
    (hv : IsValue t) (κ : List Nat) (hj : j≤g) :
    ((compile (Check.gen hv d) κ).value hv).term =
      .gen (levelKind j) ((compile d (j::κ)).value hv).term := by
  rw [compile.eq_8,dite_eq_left hj]
  simp (disch := first | rfl | simp [translate,hj,trCtxBump,trCtxHigh]) only [ofValue,tmMprTyTerm,tmMprCtxTerm,Tm.gen]

theorem genValHigh {g} {Γ : List ATy} {t j a} (d : Check g (Γ.map (rename (bump j))) t a)
    (hv : IsValue t) (κ : List Nat) (hj : ¬j≤g) :
    ((compile (Check.gen hv d) κ).value hv).term =
      ((compile d κ).value hv).term := by
  rw [compile.eq_8,dite_eq_right hj]
  simp (disch := first | rfl | simp [translate,hj,trCtxBump,trCtxHigh]) only [ofValue,tmMprTyTerm,tmMprCtxTerm]

theorem specVal {g Γ t j a} (d : Check g Γ t (.all j a))
    (hv : IsValue t) (κ : List Nat) (hj : j≤g) (x : ATy) :
    ((compile (Check.spec x hj hv d) κ).value hv).term =
      .spec ((compile d κ).value hv).term (argument g κ j x) := by
  rw [compile.eq_9]
  simp (disch := simp [translate,hj]) only [ofValue,Tm.conv,Tm.spec,tmMprTyTerm]

theorem valueCompShape {g κ Γ t a} (d : Check g Γ t a) (hv : IsValue t) :
    shape (compile d κ).computation.term =
      shape (NativeCPSRuntime.etaRaw ((compile d κ).value hv).term) := by
  cases d with
  | ret e => exact NativeCPSRuntime.etaShape _ (translateKind _ _ _)
  | lam d => exact NativeCPSRuntime.etaShape _ (translateKind _ _ _)
  | zero => exact NativeCPSRuntime.etaShape _ (translateKind _ _ _)
  | succ | call | bind | recN => contradiction
  | gen v d =>
    rw [compile.eq_8]
    split <;> exact NativeCPSRuntime.etaShape _ (translateKind _ _ _)
  | spec x hj v d =>
    rw [compile.eq_9]
    exact NativeCPSRuntime.etaShape _ (translateKind _ _ _)

#print axioms genValLow
#print axioms genValHigh
#print axioms specVal
#print axioms valueCompShape
end NativeQuery.AddressedCPSSyntaxEquations

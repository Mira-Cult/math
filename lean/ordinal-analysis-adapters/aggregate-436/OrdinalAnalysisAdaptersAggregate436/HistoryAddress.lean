import OrdinalAnalysisAdaptersAggregate436.TypedVisibleRuntime
import NativeStreamTrace
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS OrderFormation OrderGradedTyping OrderPotential
open NativeQuery.NativeAnnotationErasure NativeQuery.NativeStreamTrace
open NativeLongAsk.OrderTraversalShape

def rootContinuation : Term := .lam (V answerType CN) (.var 2)
theorem rootContinuationG (g : Nat) :
    GTyped g [.star] orderCtx rootContinuation (.arr (V answerType CN) answerType) :=
  .lam (vGraded (cnGraded g [.star]) (focusAnswerGrade g)) (.var rfl (focusAnswerGrade g))

def compiledRoot (t : Term) : NativeQuery.NativeAnnotationErasure.Shape := .app (compileShape 1 2 5 (shape t)) (shape rootContinuation)

def historyAddress : List Nat→Address
  | []=>.right .unit
  | n::xs=>.left (.indexed n (historyAddress xs))

theorem historyAddress_injective : Function.Injective historyAddress := by
  intro xs ys h
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all [historyAddress]
  | cons a xs ih=>
    cases ys with
    | nil=>simp [historyAddress] at h
    | cons b ys=>
      simp [historyAddress] at h
      rw [h.1,ih h.2]

/-- An exact chronological map into the actual pure evaluator output:
the trace is a selected source receipt, and the endpoint is known to
be at a genuine reply boundary. No abstract ordinal rank is searched. -/
theorem historyAddressAdmitted {g : Nat} {t u v : Term} {es : List Nat}
    (h : LabeledTrace t es u) (hnext : Selected u (some 0) v)
    (ht : GTyped g [.star] [] t CN) {r : SValue}
    (hr : SRun (.eval (compiledRoot t) (eraseEnv primitiveEnv)) r) :
    SAdmits r (historyAddress es) := by
  induction h generalizing r with
  | refl t=>
    obtain ⟨w⟩ := typedVisibleFocusAux hnext 0 rfl ht (rootContinuationG g) (.lam (.var _)) (.lam _ _)
    obtain ⟨a,b,ha,hb,hm,hc⟩ := typedVisibleRuntime w
    have e := hr.unique ha
    exact e.symm ▸ hm
  | silent h hs ih =>
    obtain ⟨a,ha,he⟩ := compiledSilentAddressRuntime (eraseSelected h) 1 2 5 (shape rootContinuation)
      (.lam _) hr
    exact (he _).mpr (ih hnext (ht.selected h (focusCtxOK g) (fun _ _ h=>by simp at h)) ha)
  | @ask t u v n xs h hs ih =>
    obtain ⟨w⟩ := typedVisibleFocusAux h n rfl ht (rootContinuationG g) (.lam (.var _)) (.lam _ _)
    obtain ⟨a,b,ha,hb,hm,hc⟩ := typedVisibleRuntime w
    have e := hr.unique ha
    exact e.symm ▸ hc _ (ih hnext (ht.selected h (focusCtxOK g) (fun _ _ h=>by simp at h)) hb)

#print axioms historyAddressAdmitted
#print axioms historyAddress_injective
end NativeLongAsk.OrderSemantic
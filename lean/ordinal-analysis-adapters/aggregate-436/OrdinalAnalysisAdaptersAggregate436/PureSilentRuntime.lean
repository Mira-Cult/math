import OrdinalAnalysisAdaptersAggregate436.ErasedSubstitutionRuntime
import OrderCPSReductions
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.OrderTraversalShape.S

theorem Immediate.ofValue {t : Shape} (h : S.Value t) : Immediate t := by cases h <;> constructor

theorem immediateEvalSome {t : Shape} (h : S.Value t) (e : List SValue) :
    ∃ v,immediateEval t e=some v := by cases h <;> exact ⟨_,rfl⟩

theorem immediateRun {t : Shape} {e : List SValue} {v : SValue}
    (h : Immediate t) (hv : immediateEval t e=some v) : SRun (.eval t e) v :=
  sFuelSound (show sFuel 1 (.eval t e)=some v from (sFuelImmediate 0 _ _ h).trans hv)

theorem immediateRunExact {t : Shape} {e : List SValue} {v : SValue}
    (h : Immediate t) (hv : SRun (.eval t e) v) : immediateEval t e=some v := by
  cases h <;> cases hv <;> first | rfl | assumption

theorem EnvSub.plugValue {t : Shape} {e : List SValue} {v : SValue}
    (ht : Immediate t) (hv : immediateEval t e=some v) :
    EnvSub (fun |0=>t |i+1=>Shape.var i) (v::e) e := by
  apply EnvSub.ofLookup
  · intro i;cases i with | zero=>exact ht | succ i=>exact .var _
  · intro i
    cases i with
    | zero=>change SOptRel (some v) (immediateEval t e);rw [hv];exact .some (.refl _)
    | succ i=>exact (EnvSub.identity e).lookup i

theorem pureBetaForward {b a : Shape} {e : List SValue} {v : SValue}
    (ha : S.Value a) (h : SRun (.eval (.app (.lam b) a) e) v) :
    ∃ w,SRun (.eval (plug b a) e) w ∧ SValRel v w := by
  cases h with
  | app hf hx hr =>
    cases hf with
    | lam =>
      cases hr with
      | closure hb =>
        exact hb.evalSubForward (EnvSub.plugValue (Immediate.ofValue ha) (immediateRunExact (Immediate.ofValue ha) hx))

theorem pureBetaBackward {b a : Shape} {e : List SValue} {v : SValue}
    (ha : S.Value a) (h : SRun (.eval (plug b a) e) v) :
    ∃ w,SRun (.eval (.app (.lam b) a) e) w ∧ SValRel w v := by
  obtain ⟨x,hx⟩ := immediateEvalSome ha e
  obtain ⟨w,hw,hr⟩ := h.evalSubBackward (EnvSub.plugValue (Immediate.ofValue ha) hx)
  exact ⟨w,.app (.lam _ _) (immediateRun (Immediate.ofValue ha) hx) (.closure hw),hr⟩

theorem SRun.silentStepForward {t u : Shape} {o : Option Nat} (h : S.Step t o u) (hn : o=none)
    {e : List SValue} {v : SValue} (hr : SRun (.eval t e) v) :
    ∃ w,SRun (.eval u e) w ∧ SValRel v w := by
  induction h generalizing v with
  | beta ha=>exact pureBetaForward ha hr
  | typeBeta b =>
    cases hr with
    | spec hf h =>
      cases hf with
      | gen =>
        cases h with
        | poly hb=>exact ⟨_,hb,.refl _⟩
  | reply n hf=>contradiction
  | appL h ih =>
    cases hr with
    | app hf ha hc =>
      obtain ⟨f,hf',rf⟩ := ih hn hf
      obtain ⟨w,hw,rw⟩ := hc.appSubForward rf (.refl _)
      exact ⟨w,.app hf' ha hw,rw⟩
  | appR hf h ih =>
    cases hr with
    | app hf' ha hc =>
      obtain ⟨a,ha',ra⟩ := ih hn ha
      obtain ⟨w,hw,rw⟩ := hc.appSubForward (.refl _) ra
      exact ⟨w,.app hf' ha' hw,rw⟩
  | spec h ih=>
    cases hr with
    | spec hf hs =>
      obtain ⟨f,hf',rf⟩ := ih hn hf
      obtain ⟨w,hw,rw⟩ := hs.specSubForward rf
      exact ⟨w,.spec hf' hw,rw⟩
  | ask h ih=>cases hr

theorem SRun.silentStepBackward {t u : Shape} {o : Option Nat} (h : S.Step t o u) (hn : o=none)
    {e : List SValue} {v : SValue} (hr : SRun (.eval u e) v) :
    ∃ w,SRun (.eval t e) w ∧ SValRel w v := by
  induction h generalizing v with
  | beta ha=>exact pureBetaBackward ha hr
  | typeBeta b=>exact ⟨_,.spec (.gen _ _) (.poly hr),.refl _⟩
  | reply n hf=>contradiction
  | appL h ih =>
    cases hr with
    | app hf ha hc =>
      obtain ⟨f,hf',rf⟩ := ih hn hf
      obtain ⟨w,hw,rw⟩ := hc.appSubBackward rf (.refl _)
      exact ⟨w,.app hf' ha hw,rw⟩
  | appR hf h ih =>
    cases hr with
    | app hf' ha hc =>
      obtain ⟨a,ha',ra⟩ := ih hn ha
      obtain ⟨w,hw,rw⟩ := hc.appSubBackward (.refl _) ra
      exact ⟨w,.app hf' ha' hw,rw⟩
  | spec h ih=>
    cases hr with
    | spec hf hs =>
      obtain ⟨f,hf',rf⟩ := ih hn hf
      obtain ⟨w,hw,rw⟩ := hs.specSubBackward rf
      exact ⟨w,.spec hf' hw,rw⟩
  | ask h ih=>cases hr

theorem SRun.silentForward {t u : Shape} (h : S.Silent t u) {e : List SValue} {v : SValue}
    (hr : SRun (.eval t e) v) :
    ∃ w,SRun (.eval u e) w ∧ SValRel v w := by
  induction h generalizing v with
  | refl=>exact ⟨v,hr,.refl _⟩
  | next hs h ih =>
    obtain ⟨x,hx,rx⟩ := silentStepForward hs rfl hr
    obtain ⟨w,hw,rw⟩ := ih hx
    exact ⟨w,hw,.trans rx rw⟩

theorem SRun.silentBackward {t u : Shape} (h : S.Silent t u) {e : List SValue} {v : SValue}
    (hr : SRun (.eval u e) v) :
    ∃ w,SRun (.eval t e) w ∧ SValRel w v := by
  induction h generalizing v with
  | refl=>exact ⟨v,hr,.refl _⟩
  | next hs h ih =>
    obtain ⟨x,hx,rx⟩ := ih hr
    obtain ⟨w,hw,rw⟩ := silentStepBackward hs rfl hx
    exact ⟨w,hw,.trans rw rx⟩

/-- The two compiled readers before/after a silent source step
evaluate to values related to a common actual value. -/
theorem compiledSilentRuntime {t u : Shape} (h : S.Step t none u)
    (o p s : Nat) (k : Shape) (hk : S.Value k) {e : List SValue} {v : SValue}
    (hr : SRun (.eval (.app (OrderCPS.compileShape o p s t) k) e) v) :
    ∃ w z,SRun (.eval (.app (OrderCPS.compileShape o p s u) k) e) w ∧
      SValRel v z ∧ SValRel w z := by
  obtain ⟨z,h₁,h₂⟩ := OrderCPS.compiledSilentJoin h o p s k hk
  obtain ⟨q,hq,rq⟩ := hr.silentForward h₁
  obtain ⟨w,hw,rw⟩ := hq.silentBackward h₂
  exact ⟨w,q,hw,rq,rw⟩

#print axioms SRun.silentForward
#print axioms SRun.silentBackward
#print axioms compiledSilentRuntime
end NativeLongAsk.OrderSemantic
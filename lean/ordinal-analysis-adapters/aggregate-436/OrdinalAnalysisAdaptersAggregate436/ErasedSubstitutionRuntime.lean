import OrdinalAnalysisAdaptersAggregate436.ErasedValueSubstitution
import OrdinalAnalysisAdaptersAggregate436.ErasedEvaluationFuel
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape.S

theorem SOptRel.bind {a b : Option SValue} (h : SOptRel a b)
    {f g : SValue→Option SValue}
    (hr : ∀ x y,SValRel x y→SOptRel (f x) (g y)) :
    SOptRel (a.bind f) (b.bind g) := by
  cases h with
  | none=>exact .none
  | some h=>exact hr _ _ h

theorem sFuelImmediate (n : Nat) (t : Shape) (e : List SValue) (h : Immediate t) :
    sFuel (n+1) (.eval t e)=immediateEval t e := by cases h <;> rfl

abbrev EvalSubAt (n : Nat) := ∀ (t : Shape) (σ : Nat→Shape) (e p : List SValue),
  EnvSub σ e p→SOptRel (sFuel n (.eval t e)) (sFuel n (.eval (t.sub σ) p))

abbrev AppSubAt (n : Nat) := ∀ (f g a b : SValue),SValRel f g→SValRel a b→
  SOptRel (sFuel n (.app f a)) (sFuel n (.app g b))

abbrev SpecSubAt (n : Nat) := ∀ (f g : SValue),SValRel f g→
  SOptRel (sFuel n (.spec f)) (sFuel n (.spec g))

theorem sAppSub (n : Nat) (he : EvalSubAt n) : AppSubAt (n+1) := by
  intro f g a b hf ha
  induction hf generalizing a b with
  | refl f =>
    cases f with
    | closure t e =>
      have h := he t (Shape.upSub Shape.var) (a::e) (b::e) ((EnvSub.identity e).lift ha)
      have eq : Shape.upSub Shape.var=Shape.var := by funext i;cases i <;> rfl
      rw [eq,subId] at h
      exact h
    | plus=>exact .some (.plusLeft ha)
    | plusLeft x=>exact .some (.add (.refl _) ha)
    | times=>exact .some (.timesLeft ha)
    | timesLeft x=>exact .some (.product (.refl _) ha)
    | power=>exact .some (.exp ha)
    | sum=>exact .some (.indexed ha)
    | _=>exact .none
  | trans hf hg ihf ihg =>
    exact (ihf _ _ (.refl a)).trans (ihg _ _ ha)
  | @closure t e p σ hv hs hr ih =>
    exact he t (Shape.upSub σ) (a::e) (b::p) ((⟨hv,hs,hr⟩ : EnvSub σ e p).lift ha)
  | plusLeft h ih=>exact .some (.add h ha)
  | timesLeft h ih=>exact .some (.product h ha)
  | _=>exact .none

theorem sSpecSub (n : Nat) (he : EvalSubAt n) : SpecSubAt (n+1) := by
  intro f g h
  induction h with
  | refl f =>
    cases f with
    | poly t e=>
      have h := he t Shape.var e e (EnvSub.identity e)
      rw [subId] at h
      exact h
    | _=>exact .none
  | trans h g ih ig=>exact ih.trans ig
  | @poly t e p σ hv hs hr ih=>exact he t σ e p ⟨hv,hs,hr⟩
  | _=>exact .none

theorem sEvalSub (n : Nat) (he : EvalSubAt n) (ha : AppSubAt n) (hs : SpecSubAt n) :
    EvalSubAt (n+1) := by
  intro t σ e p h
  cases t with
  | var i =>
    rw [show sFuel (n+1) (.eval (.var i) e)=e[i]? from rfl]
    change SOptRel e[i]? (sFuel (n+1) (.eval (σ i) p))
    rw [sFuelImmediate _ _ _ (h.value i)]
    exact h.lookup _
  | lam b=>exact .some (.closure σ h.value h.agree h.related)
  | gen b=>exact .some (.poly σ h.value h.agree h.related)
  | ask f=>exact .none
  | app f a=>
    exact (he f σ e p h).bind fun x y hr=>
      (he a σ e p h).bind fun u v hv=>ha x y u v hr hv
  | spec f=>exact (he f σ e p h).bind fun x y hr=>hs x y hr

theorem sFuelPreserves (n : Nat) : EvalSubAt n ∧ AppSubAt n ∧ SpecSubAt n := by
  induction n with
  | zero=>exact ⟨fun _ _ _ _ _=>.none,fun _ _ _ _ _ _=>.none,fun _ _ _=>.none⟩
  | succ n ih => exact ⟨sEvalSub n ih.1 ih.2.1 ih.2.2,sAppSub n ih.1,sSpecSub n ih.1⟩

theorem SOptRel.someForward {a : SValue} {b : Option SValue} (h : SOptRel (Option.some a) b) :
    ∃ v,b=Option.some v ∧ SValRel a v := by cases h with | some h=>exact ⟨_,rfl,h⟩

theorem SOptRel.someBackward {a : Option SValue} {b : SValue} (h : SOptRel a (Option.some b)) :
    ∃ v,a=Option.some v ∧ SValRel v b := by cases h with | some h=>exact ⟨_,rfl,h⟩

theorem SRun.evalSubForward {t : Shape} {σ : Nat→Shape} {e p : List SValue} {v : SValue}
    (h : SRun (.eval t e) v) (hr : EnvSub σ e p) :
    ∃ w,SRun (.eval (t.sub σ) p) w ∧ SValRel v w := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).1 t σ e p hr
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someForward
  exact ⟨w,sFuelSound hw,hrel⟩

theorem SRun.evalSubBackward {t : Shape} {σ : Nat→Shape} {e p : List SValue} {v : SValue}
    (h : SRun (.eval (t.sub σ) p) v) (hr : EnvSub σ e p) :
    ∃ w,SRun (.eval t e) w ∧ SValRel w v := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).1 t σ e p hr
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someBackward
  exact ⟨w,sFuelSound hw,hrel⟩

theorem SRun.appSubForward {f g a b v : SValue} (h : SRun (.app f a) v) (hf : SValRel f g) (ha : SValRel a b) :
    ∃ w,SRun (.app g b) w ∧ SValRel v w := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).2.1 f g a b hf ha
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someForward
  exact ⟨w,sFuelSound hw,hrel⟩

theorem SRun.appSubBackward {f g a b v : SValue} (h : SRun (.app g b) v) (hf : SValRel f g) (ha : SValRel a b) :
    ∃ w,SRun (.app f a) w ∧ SValRel w v := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).2.1 f g a b hf ha
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someBackward
  exact ⟨w,sFuelSound hw,hrel⟩

theorem SRun.specSubForward {f g v : SValue} (h : SRun (.spec f) v) (hf : SValRel f g) :
    ∃ w,SRun (.spec g) w ∧ SValRel v w := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).2.2 f g hf
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someForward
  exact ⟨w,sFuelSound hw,hrel⟩

theorem SRun.specSubBackward {f g v : SValue} (h : SRun (.spec g) v) (hf : SValRel f g) :
    ∃ w,SRun (.spec f) w ∧ SValRel w v := by
  obtain ⟨n,hn⟩ := sFuelExact.mp h
  have h' := (sFuelPreserves n).2.2 f g hf
  rw [hn] at h'
  obtain ⟨w,hw,hrel⟩ := h'.someBackward
  exact ⟨w,sFuelSound hw,hrel⟩

#print axioms sFuelPreserves
#print axioms SRun.evalSubForward
#print axioms SRun.evalSubBackward
end NativeLongAsk.OrderSemantic
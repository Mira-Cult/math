import OrdinalAnalysisAdaptersAggregate436.ErasedRuntime
import OrderCPSReductions
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeQuery.NativeAnnotationErasure
open NativeLongAsk.OrderTraversalShape
open NativeLongAsk.OrderTraversalShape.S

/-- The value expressions eligible for β substitution. Free variables
are allowed; their actual environment values are looked up. -/
inductive Immediate : Shape→Prop where
  | var (i : Nat) : Immediate (.var i)
  | lam (b : Shape) : Immediate (.lam b)
  | gen (b : Shape) : Immediate (.gen b)

def immediateEval (t : Shape) (e : List SValue) : Option SValue :=
  match t with
  | .var i=>e[i]?
  | .lam b=>some (.closure b e)
  | .gen b=>some (.poly b e)
  | _=>none

theorem Immediate.ren {t : Shape} (h : Immediate t) (r : Nat→Nat) : Immediate (t.ren r) := by
  cases h <;> constructor

/-- Environment-aware substitution equivalence. It is deliberately
limited to value substitutions; no nonterminating computation is
substituted in place of an already evaluated variable. -/
inductive SValRel : SValue→SValue→Prop where
  | refl (v : SValue) : SValRel v v
  | trans {a b c : SValue} : SValRel a b → SValRel b c → SValRel a c
  | closure {b : Shape} {e p : List SValue} (σ : Nat→Shape) :
      (∀ i,Immediate (σ i)) →
      (∀ i,(e[i]?).isSome=(immediateEval (σ i) p).isSome) →
      (∀ i v w,e[i]?=some v→immediateEval (σ i) p=some w→SValRel v w) →
      SValRel (.closure b e) (.closure (b.sub (Shape.upSub σ)) p)
  | poly {b : Shape} {e p : List SValue} (σ : Nat→Shape) :
      (∀ i,Immediate (σ i)) →
      (∀ i,(e[i]?).isSome=(immediateEval (σ i) p).isSome) →
      (∀ i v w,e[i]?=some v→immediateEval (σ i) p=some w→SValRel v w) →
      SValRel (.poly b e) (.poly (b.sub σ) p)
  | plusLeft {a b : SValue} : SValRel a b→SValRel (.plusLeft a) (.plusLeft b)
  | timesLeft {a b : SValue} : SValRel a b→SValRel (.timesLeft a) (.timesLeft b)
  | add {a b p q : SValue} : SValRel a p→SValRel b q→SValRel (.add a b) (.add p q)
  | product {a b p q : SValue} : SValRel a p→SValRel b q→SValRel (.product a b) (.product p q)
  | exp {a b : SValue} : SValRel a b→SValRel (.exp a) (.exp b)
  | indexed {a b : SValue} : SValRel a b→SValRel (.indexed a) (.indexed b)

inductive SOptRel : Option SValue→Option SValue→Prop where
  | none : SOptRel none none
  | some {a b : SValue} : SValRel a b→SOptRel (some a) (some b)

theorem SOptRel.trans {a b c : Option SValue} (h : SOptRel a b) (k : SOptRel b c) : SOptRel a c := by
  cases h <;> cases k
  · exact .none
  · exact .some (.trans ‹SValRel _ _› ‹SValRel _ _›)

structure EnvSub (σ : Nat→Shape) (e p : List SValue) : Prop where
  value : ∀ i,Immediate (σ i)
  agree : ∀ i,(e[i]?).isSome=(immediateEval (σ i) p).isSome
  related : ∀ i v w,e[i]?=some v→immediateEval (σ i) p=some w→SValRel v w

theorem EnvSub.lookup {σ : Nat→Shape} {e p : List SValue} (h : EnvSub σ e p) (i : Nat) :
    SOptRel e[i]? (immediateEval (σ i) p) := by
  have h' := h.agree i
  cases he : e[i]? <;> cases hp : immediateEval (σ i) p <;> simp [he,hp] at h'
  · exact .none
  · exact .some (h.related _ _ _ he hp)

theorem EnvSub.ofLookup {σ : Nat→Shape} {e p : List SValue}
    (hv : ∀ i,Immediate (σ i)) (h : ∀ i,SOptRel e[i]? (immediateEval (σ i) p)) :
    EnvSub σ e p := by
  refine ⟨hv,?_,?_⟩
  · intro i
    have hr:=h i
    cases he:e[i]? <;> cases hp:immediateEval (σ i) p <;> rw [he,hp] at hr <;> cases hr <;> rfl
  · intro i v w hv hw
    have he := h i
    rw [hv,hw] at he
    cases he with | some h=>exact h

theorem EnvSub.identity (e : List SValue) : EnvSub Shape.var e e :=
  EnvSub.ofLookup (fun _=>.var _) (fun i=>by change SOptRel e[i]? e[i]?;cases e[i]? with | none=>exact .none | some v=>exact .some (.refl _))

theorem EnvSub.prefixShift (e : List SValue) (a : SValue) :
    EnvSub (fun i=>Shape.var (i+1)) e (a::e) :=
  EnvSub.ofLookup (fun _=>.var _) (fun i=>by change SOptRel e[i]? e[i]?;cases e[i]? with | none=>exact .none | some v=>exact .some (.refl _))

theorem shiftImmediate {t : Shape} (ht : Immediate t) (e : List SValue) (a : SValue) :
    SOptRel (immediateEval t e) (immediateEval (t.ren (·+1)) (a::e)) := by
  cases ht with
  | var i =>
    change SOptRel e[i]? e[i]?
    cases e[i]? with | none=>exact .none | some v=>exact .some (.refl _)
  | lam b =>
    apply SOptRel.some
    have h := EnvSub.prefixShift e a
    have eq : Shape.upSub (fun i=>Shape.var (i+1))=(fun i=>Shape.var (upRen (·+1) i)) := by
      funext i;cases i <;> rfl
    change SValRel (.closure b e) (.closure (b.ren (upRen (·+1))) (a::e))
    rw [←OrderCPS.subVarRen,←eq]
    exact SValRel.closure _ h.value h.agree h.related
  | gen b =>
    apply SOptRel.some
    have h := EnvSub.prefixShift e a
    change SValRel (.poly b e) (.poly (b.ren (·+1)) (a::e))
    rw [←OrderCPS.subVarRen]
    exact SValRel.poly _ h.value h.agree h.related

theorem EnvSub.lift {σ : Nat→Shape} {e p : List SValue} (h : EnvSub σ e p)
    {a b : SValue} (hr : SValRel a b) : EnvSub (Shape.upSub σ) (a::e) (b::p) := by
  apply EnvSub.ofLookup
  · intro i;cases i with | zero=>exact .var _ | succ i=>exact (h.value i).ren _
  · intro i
    cases i with
    | zero=>exact .some hr
    | succ i =>exact (h.lookup i).trans (shiftImmediate (h.value i) p b)

#print axioms EnvSub.lift
end NativeLongAsk.OrderSemantic
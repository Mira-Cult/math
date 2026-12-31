import OrdinalAnalysisAdaptersAggregate436.ErasedRuntime
import OrdinalAnalysisAdaptersAggregate436.EvaluationFuel
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeQuery.NativeAnnotationErasure

/-- Erased finite-height evaluator, with exactly the same fuel budget
as the original pure evaluator. -/
def sFuel : Nat→STask→Option SValue
  | 0,_=>none
  | n+1,.eval t e=>
    match t with
    | .var i=>e[i]?
    | .lam b=>some (.closure b e)
    | .gen b=>some (.poly b e)
    | .app f a=>do
      let p←sFuel n (.eval f e)
      let q←sFuel n (.eval a e)
      sFuel n (.app p q)
    | .spec f=>do
      let p←sFuel n (.eval f e)
      sFuel n (.spec p)
    | .ask _=>none
  | n+1,.app f a=>
    match f with
    | .closure b e=>sFuel n (.eval b (a::e))
    | .plus=>some (.plusLeft a)
    | .plusLeft b=>some (.add b a)
    | .times=>some (.timesLeft a)
    | .timesLeft b=>some (.product b a)
    | .power=>some (.exp a)
    | .sum=>some (.indexed a)
    | _=>none
  | n+1,.spec f=>
    match f with
    | .poly b e=>sFuel n (.eval b e)
    | _=>none

theorem sFuelErases (n : Nat) (q : Task) :
    sFuel n (eraseTask q)=(runFuel n q).map eraseVal := by
  induction n generalizing q with
  | zero=>rfl
  | succ n ih =>
    cases q with
    | eval t e =>
      cases t with
      | var i=>exact lookupEraseEnv _ _
      | lam=>rfl
      | gen=>rfl
      | ask=>rfl
      | app f a=>
        have hf:=ih (.eval f e)
        have ha:=ih (.eval a e)
        simp only [eraseTask] at hf ha
        simp only [eraseTask,shape,sFuel,runFuel,Option.bind_eq_bind,hf,ha]
        cases h₁:runFuel n (.eval f e) <;> cases h₂:runFuel n (.eval a e) <;>
          simp [Option.bind]
        exact ih (.app _ _)
      | spec f t=>
        have hf:=ih (.eval f e)
        simp only [eraseTask] at hf
        simp only [eraseTask,shape,sFuel,runFuel,Option.bind_eq_bind,hf]
        cases h₁:runFuel n (.eval f e) <;> simp [Option.bind]
        exact ih (.spec _)
    | app f a=>
      cases f with
      | closure b e=>exact ih (.eval b (a::e))
      | _=>rfl
    | spec f=>
      cases f with
      | poly b e=>exact ih (.eval b e)
      | _=>rfl

theorem SRun.fuelComplete {q : STask} {v : SValue} (h : SRun q v) :
    ∃ m,∀ n≥m,sFuel n q=some v := by
  obtain ⟨m,hm⟩ := h.quotes.fuelComplete
  refine ⟨m,fun n hn=>?_⟩
  have he := sFuelErases n (quoteTask q)
  rw [eraseQuoteTask,hm n hn] at he
  simpa [eraseQuoteVal] using he

theorem sFuelSound {n : Nat} {q : STask} {v : SValue} (h : sFuel n q=some v) :
    SRun q v := by
  have he := sFuelErases n (quoteTask q)
  rw [eraseQuoteTask,h] at he
  cases eq : runFuel n (quoteTask q) with
  | none=>simp [eq] at he
  | some w=>
    have hw := (runFuelSound eq).erases
    rw [eraseQuoteTask] at hw
    simp [eq] at he
    exact he ▸ hw

theorem sFuelExact {q : STask} {v : SValue} : SRun q v ↔ ∃ n,sFuel n q=some v :=
  ⟨fun h=>let ⟨m,hm⟩ := h.fuelComplete;⟨m,hm m (Nat.le_refl _)⟩,fun ⟨_,h⟩=>sFuelSound h⟩

#print axioms sFuelExact
end NativeLongAsk.OrderSemantic
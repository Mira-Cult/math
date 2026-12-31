import OrdinalAnalysisAdaptersAggregate436.Addresses
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk

/-- Bounded evaluator for the exact pure runtime. Fuel is a finite
height receipt, not an approximate ordinal or an observation oracle. -/
def runFuel : Nat → Task → Option Value
  | 0,_ => none
  | n+1,.eval t env =>
    match t with
    | .var i => env[i]?
    | .lam _ body => some (.closure body env)
    | .gen _ body => some (.poly body env)
    | .app f a => do
      let p ← runFuel n (.eval f env)
      let q ← runFuel n (.eval a env)
      runFuel n (.app p q)
    | .spec f _ => do
      let p ← runFuel n (.eval f env)
      runFuel n (.spec p)
    | .ask _ => none
  | n+1,.app f a =>
    match f with
    | .closure b env => runFuel n (.eval b (a::env))
    | .plus => some (.plusLeft a)
    | .plusLeft b => some (.add b a)
    | .times => some (.timesLeft a)
    | .timesLeft b => some (.product b a)
    | .power => some (.exp a)
    | .sum => some (.indexed a)
    | _ => none
  | n+1,.spec f =>
    match f with
    | .poly b env => runFuel n (.eval b env)
    | _ => none

theorem runFuelSound {n : Nat} {q : Task} {v : Value}
    (h : runFuel n q=some v) : Run q v := by
  induction n generalizing q v with
  | zero => simp [runFuel] at h
  | succ n ih =>
    cases q with
    | eval t env =>
      cases t with
      | var i => exact .var h
      | lam a b =>
        simp [runFuel] at h
        subst v
        exact .lam _ _ _
      | gen k b =>
        simp [runFuel] at h
        subst v
        exact .gen _ _ _
      | app f a =>
        simp only [runFuel,Option.bind_eq_bind] at h
        cases hf : runFuel n (.eval f env) with
        | none => simp [hf] at h
        | some p =>
          simp [hf] at h
          cases ha : runFuel n (.eval a env) with
          | none => simp [ha] at h
          | some q =>
            simp [ha] at h
            exact .app (ih hf) (ih ha) (ih h)
      | spec f a =>
        simp only [runFuel,Option.bind_eq_bind] at h
        cases hf : runFuel n (.eval f env) with
        | none => simp [hf] at h
        | some p =>
          simp [hf] at h
          exact .spec (ih hf) (ih h)
      | ask f => simp [runFuel] at h
    | app f a =>
      cases f <;> simp [runFuel] at h
      · exact .closure (ih h)
      · subst v; exact .plus _
      · subst v; exact .plusLeft _ _
      · subst v; exact .times _
      · subst v; exact .timesLeft _ _
      · subst v; exact .power _
      · subst v; exact .sum _
    | spec f =>
      cases f <;> simp [runFuel] at h
      exact .poly (ih h)

theorem Run.fuelComplete {q : Task} {v : Value} (h : Run q v) :
    ∃ m, ∀ n≥m, runFuel n q=some v := by
  induction h with
  | var h => exact ⟨1,fun n hn=>by cases n <;> simp_all [runFuel]⟩
  | lam => exact ⟨1,fun n hn=>by cases n <;> simp_all [runFuel]⟩
  | gen => exact ⟨1,fun n hn=>by cases n <;> simp_all [runFuel]⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨m₁,h₁⟩ := ih₁
    obtain ⟨m₂,h₂⟩ := ih₂
    obtain ⟨m₃,h₃⟩ := ih₃
    refine ⟨max m₁ (max m₂ m₃)+1,?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [runFuel,h₁ n (by omega),h₂ n (by omega),h₃ n (by omega),Option.bind_eq_bind,Option.bind]
  | spec _ _ ih₁ ih₂ =>
    obtain ⟨m₁,h₁⟩ := ih₁
    obtain ⟨m₂,h₂⟩ := ih₂
    refine ⟨max m₁ m₂+1,?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [runFuel,h₁ n (by omega),h₂ n (by omega),Option.bind_eq_bind,Option.bind]
  | closure _ ih =>
    obtain ⟨m,h⟩ := ih
    exact ⟨m+1,fun n hn=>by cases n with | zero=>omega | succ n => exact h n (by omega)⟩
  | poly _ ih =>
    obtain ⟨m,h⟩ := ih
    exact ⟨m+1,fun n hn=>by cases n with | zero=>omega | succ n => exact h n (by omega)⟩
  | plus | plusLeft | times | timesLeft | power | sum =>
    exact ⟨1,fun n hn=>by cases n <;> simp_all [runFuel]⟩

theorem runFuelExact {q : Task} {v : Value} : Run q v ↔ ∃ n,runFuel n q=some v :=
  ⟨fun h=>let ⟨m,hm⟩ := h.fuelComplete; ⟨m,hm m (Nat.le_refl _)⟩,
    fun ⟨_,h⟩=>runFuelSound h⟩

#print axioms runFuelExact
end NativeLongAsk.OrderSemantic
import OrdinalAnalysis.Families
import OrdinalAnalysis.Realization
import OrdinalAnalysis.Operators
import OrdinalAnalysis.Profiles
import OrdinalAnalysis.Strategies

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v

/-- Abstract bounded proof listing still achieves exact cofinal calibration.
Take the accepted numerical proofs of provable orders, and let listing d be
the order type of the finite ordered sum certified by proof codes ≤ d.
Cofinality and fixed-cut provability are a consequence of finite-sum
closure in the theory. This theorem isolates the order-theoretic argument:
no actual syntax is hidden inside the comparison assumptions. -/
theorem boundedListingCalibration {Rank : Type u}
    (le : Rank → Rank → Prop)
    (transitive : ∀ a b c, le a b → le b c → le a c)
    (accepted : Nat → Prop) (orderType listing : Nat → Rank) (ceiling : Rank)
    (original : ∀ upper, le ceiling upper ↔ ∀ n, accepted n → le (orderType n) upper)
    (bounded : ∀ d, le (listing d) ceiling)
    (covers : ∀ n, accepted n → le (orderType n) (listing n)) :
    SupremumCalibration le listing ceiling := by
  constructor
  intro upper
  constructor
  · intro h d
    exact transitive _ _ _ (bounded d) h
  · intro h
    exact (original upper).mpr (fun n hn => transitive _ _ _ (covers n hn) (h n))

/-- Bare calibration can even be satisfied by a constant family. It
does not certify a nontrivial grammar or exclude enumerations. -/
theorem constantCalibration {Rank : Type u} (le : Rank → Rank → Prop) (r : Rank) :
    SupremumCalibration le (fun _ : Unit => r) r :=
  ⟨fun _ => ⟨fun h _ => h, fun h => h ()⟩⟩

/-- If all provable ranks are bounded by the exact ceiling and the
provable ranks are closed under strict successor, the ceiling is not
itself provable. Applies only when these precise hypotheses match the
chosen convention; it is not a general consistency theorem. -/
theorem ceilingNotAttained {Rank : Type u} (before : Rank → Rank → Prop)
    (accepted : Rank → Prop) (succ : Rank → Rank) (ceiling : Rank)
    (strict : ∀ a, ¬ before a a)
    (trans : ∀ a b c, before a b → before b c → before a c)
    (bounded : ∀ a, accepted a → a = ceiling ∨ before a ceiling)
    (successor : ∀ a, before a (succ a))
    (closed : ∀ a, accepted a → accepted (succ a)) :
    ¬ accepted ceiling := by
  intro h
  rcases bounded (succ ceiling) (closed ceiling h) with equal | lt
  · have step := successor ceiling
    rw [equal] at step
    exact strict _ step
  · exact strict _ (trans _ _ _ (successor ceiling) lt)

namespace Examples

/-- Finite ordinal codes and one omega code. -/
def omegaOrder : Order (Option Nat) where
  legal := fun _ => True
  before := fun a b =>
    match a, b with
    | some m, some n => m < n
    | some _, none => True
    | none, _ => False

def omegaCode : omegaOrder.Carrier := ⟨none, trivial⟩
def finiteCode (n : Nat) : omegaOrder.Carrier := ⟨some n, trivial⟩

def omegaSequence : Capability.Notation.FundamentalSequence omegaOrder (fun a => a = omegaCode) where
  sequence := fun _ n => finiteCode n
  below := by
    intro a n h
    subst a
    trivial
  increasing := by
    intro _ m n _ lt
    exact lt
  cofinal := by
    intro a b ha hb
    subst a
    rcases b with ⟨b, hbLegal⟩
    cases b with
    | none => exact False.elim hb
    | some n => exact ⟨n, Or.inl rfl⟩

/-- An ordinary identity functor is a finite-support well-order operator.
Singleton support detects exactly the range of an embedding. -/
def identityFunctor : OrderFunctor.{u} where
  obj := fun A => A
  map := fun f => f
  identity := fun _ _ => rfl
  composition := fun _ _ _ => rfl

def identityDilator : Capability.Operator.DilatorSpec (identityFunctor : OrderFunctor.{u}) where
  support :=
    { support := fun _ x => [x]
      natural := by
        intro A B f x b
        change b ∈ [f.embed x] ↔ ∃ a, a ∈ [x] ∧ f.embed a = b
        simp only [List.mem_singleton]
        constructor
        · intro h
          exact ⟨x, rfl, h.symm⟩
        · rintro ⟨a, h, e⟩
          subst a
          exact e.symm
      range := by
        intro A B f y
        change (∃ x, f.embed x = y) ↔ ∀ b, b ∈ [y] → ∃ a, f.embed a = b
        simp only [List.mem_singleton]
        constructor
        · intro h b eq
          subst b
          exact h
        · intro h
          exact h y rfl }
  preserves := ⟨fun _ h => h⟩

/-- A simple higher operator preserving dilators by leaving them unchanged. -/
def identityHigher : HigherOperator.{u} where
  obj := fun F => F
  map := fun f => f
  identity := fun _ _ _ => rfl
  composition := fun _ _ _ _ => rfl

theorem identityHigher_preserves :
    Capability.Operator.HigherWellOrderPreservation (identityHigher : HigherOperator.{u}) :=
  ⟨fun _ h => h⟩

/-- A round-trip encoding with a genuinely rejected raw input zero. -/
def positiveEncoding : CodeEncoding Nat where
  encode := Nat.succ
  decode := fun n => match n with | 0 => none | k+1 => some k
  decodeEncode := fun _ => rfl
  canonical := by
    intro n a h
    cases n with
    | zero => cases h
    | succ k => cases h; rfl

def optionalEncoding : CodeEncoding (Option Nat) where
  encode := fun a => match a with | none => 0 | some n => n+1
  decode := fun n => some (match n with | 0 => none | k+1 => some k)
  decodeEncode := by intro a; cases a <;> rfl
  canonical := by intro n a h; cases n <;> cases h <;> rfl

/-- A tiny fixed numerical ABI just for the executable boundary example,
not a general purpose arithmetic language. -/
def successorABI : NumericABI where
  check := fun n => n == 0
  denote := fun _ n => match n with | 0 => 0 | k+1 => k+2
  pairInput := fun _ _ => 0

def rawSuccessor : Capability.Realization.RawFunctionRealization successorABI positiveEncoding optionalEncoding Nat.succ where
  index := 0
  checked := rfl
  exact := by intro n; cases n <;> rfl

theorem rawSuccessor_invalid :
    optionalEncoding.decode (successorABI.denote rawSuccessor.index 0) = some none :=
  rawSuccessor.readback 0

theorem rawSuccessor_valid :
    optionalEncoding.decode (successorABI.denote rawSuccessor.index 5) = some (some 5) :=
  rawSuccessor.readback 5

/-- A concrete one-dimensional autonomous family. Roots and moves do not
carry proofs; all natural states are legal and every move decreases. -/
def countdown : RuleFamily Nat Nat where
  root := fun n => n
  legal := fun _ _ => True
  step := fun _ t s => t < s

theorem countdownAll : Capability.Reduction.AllLegalFamily countdown :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial,
    fun _ => InvImage.wf Subtype.val Nat.lt_wfRel.wf⟩

end Examples
end OrdinalAnalysis

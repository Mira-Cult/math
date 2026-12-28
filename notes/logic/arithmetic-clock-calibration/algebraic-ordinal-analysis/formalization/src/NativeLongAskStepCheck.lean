import NativeLongAskSyntax

/-! Finite selected source-step certificate checker. Soundness is in its
    return type, not dependent on normalization or semantic totality.
    Candidate awaiting kernel replay. -/
namespace NativeLongAsk

inductive StepCode where
  | beta
  | typeBeta
  | reply (n : Nat)
  | appL (c : StepCode)
  | appR (c : StepCode)
  | spec (c : StepCode)
  | ask (c : StepCode)
  deriving DecidableEq, Repr

def isValue : Term → Bool
  | .lam .. | .gen .. => true
  | _ => false

theorem valueOf {t : Term} (h : isValue t = true) : Value t := by
  cases t <;> simp [isValue] at h
  case lam a b => exact .lam a b
  case gen k b => exact .gen k b

abbrev Verified (t : Term) := Σ o : Option Nat, {u : Term // Selected t o u}

def verifyStep (t : Term) (c : StepCode) : Option (Verified t) :=
  match c, t with
  | .beta, .app (.lam a b) x =>
      if h : isValue x = true then
        some ⟨none, ⟨b.plug x, .beta (valueOf h)⟩⟩
      else none
  | .typeBeta, .spec (.gen k b) a =>
      some ⟨none, ⟨b.tyPlug a, .typeBeta k b a⟩⟩
  | .reply n, .ask f =>
      if h : isValue f = true then
        some ⟨some n, ⟨.app f (numeral n), .reply n (valueOf h)⟩⟩
      else none
  | .appL q, .app f a => do
      let ⟨o, ⟨u, h⟩⟩ ← verifyStep f q
      pure ⟨o, ⟨.app u a, .appL h⟩⟩
  | .appR q, .app f a =>
      if h : isValue f = true then do
        let ⟨o, ⟨u, j⟩⟩ ← verifyStep a q
        pure ⟨o, ⟨.app f u, .appR (valueOf h) j⟩⟩
      else none
  | .spec q, .spec f a => do
      let ⟨o, ⟨u, h⟩⟩ ← verifyStep f q
      pure ⟨o, ⟨.spec u a, .spec h⟩⟩
  | .ask q, .ask f => do
      let ⟨o, ⟨u, h⟩⟩ ← verifyStep f q
      pure ⟨o, ⟨.ask u, .ask h⟩⟩
  | _, _ => none
termination_by sizeOf c

def stepResult (t : Term) (c : StepCode) : Option (Option Nat × Term) :=
  (verifyStep t c).map (fun x => (x.1, x.2.val))

theorem stepResult_sound {t c o u} (h : stepResult t c = some (o,u)) :
    Selected t o u := by
  unfold stepResult at h
  cases e : verifyStep t c with
  | none => simp [e] at h
  | some v =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    cases h
    exact v.2.property

/-- Compute the certificate for the selected head, no search over inputs.
    Stuck ill-typed terms return none, not a spurious terminal proof. -/
def chooseStep (o : Option Nat) : Term → Option StepCode
  | .app f a =>
      if isValue f then
        if isValue a then
          match f, o with
          | .lam .., none => some .beta
          | _, _ => none
        else (chooseStep o a).map .appR
      else (chooseStep o f).map .appL
  | .spec f _ =>
      if isValue f then
        match f, o with
        | .gen .., none => some .typeBeta
        | _, _ => none
      else (chooseStep o f).map .spec
  | .ask f =>
      if isValue f then o.map .reply
      else (chooseStep o f).map .ask
  | _ => none

/-- Bounded valuation of the 2-adic order, hence fair schedule of
    natural reply occurrences: 0,1,0,2,0,1,0,3,... . -/
def v2 : Nat → Nat → Nat
  | 0, _ => 0
  | b+1, n => if n % 2 = 0 then 1 + v2 b (n / 2) else 0

def fairDigit (i : Nat) : Nat := v2 (i+1) (i+1)

def fairCode (t : Term) (i : Nat) : Option StepCode :=
  match chooseStep none t with
  | some c => some c
  | none => chooseStep (some (fairDigit i)) t

def fairResult (t : Term) (i : Nat) : Option (Option Nat × Term) := do
  let c ← fairCode t i
  stepResult t c

def firstIndex : Option Nat → Nat
  | none => 0
  | some n => 2^n - 1

structure SourceReceipt where
  before : Term
  after : Term
  label : Option Nat
  code : StepCode
  deriving DecidableEq, Repr

def SourceReceipt.ok (r : SourceReceipt) : Bool :=
  decide (stepResult r.before r.code = some (r.label,r.after))

theorem SourceReceipt.sound (r : SourceReceipt) (h : r.ok = true) :
    Selected r.before r.label r.after :=
  stepResult_sound (of_decide_eq_true h)

example : stepResult (.ask (numeral 0)) (.reply 2) =
    some (some 2, .app (numeral 0) (numeral 2)) := by simp [stepResult, verifyStep, numeral, isValue]

end NativeLongAsk

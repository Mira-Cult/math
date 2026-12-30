import NativeLongAskStepCheck

namespace NativeLazyReceipt

open NativeLongAsk

inductive Silent : Term → Term → Prop where
  | refl (t) : Silent t t
  | step {a b c} : Selected a none b → Silent b c → Silent a c

def verifySilent (a : Term) : (cs : List StepCode) →
    Option { b : Term // Silent a b }
  | [] => some ⟨a,.refl a⟩
  | c :: cs => do
      let ⟨o,⟨b,h⟩⟩ ← verifyStep a c
      match o, h with
      | none, h =>
          let ⟨d,k⟩ ← verifySilent b cs
          pure ⟨d,.step h k⟩
      | some _, _ => none
termination_by cs => cs.length

def ready (s : Term) : Bool :=
  (chooseStep none s).isNone &&
    (isValue s || (chooseStep (some 0) s).isSome)

/-- A macro checks exactly one real natural response then a finite
    trace of selected private β/typeβ reductions to a new wait/value.
    No normalization call is made by the checker. -/
structure MacroReceipt where
  src : Term
  dst : Term
  fairIndex : Nat
  first : StepCode
  suffix : List StepCode

inductive Macro (i : Nat) (a b : Term) : Prop where
  | intro {u} : ready a = true → isValue a = false →
      Selected a (some (fairDigit i)) u →
      Silent u b → ready b = true → Macro i a b

def MacroReceipt.verify (p : MacroReceipt) :
    Option (PLift (Macro p.fairIndex p.src p.dst)) := do
  if ha : ready p.src = true then
    if hv : isValue p.src = false then
      let ⟨o,⟨u,h⟩⟩ ← verifyStep p.src p.first
      if he : o = some (fairDigit p.fairIndex) then
        let h' : Selected p.src (some (fairDigit p.fairIndex)) u := he ▸ h
        let ⟨v,k⟩ ← verifySilent u p.suffix
        if hd : v = p.dst then
          let k' : Silent u p.dst := hd ▸ k
          if hr : ready p.dst = true then
            pure ⟨.intro ha hv h' k' hr⟩
          else none
        else none
      else none
    else none
  else none

end NativeLazyReceipt

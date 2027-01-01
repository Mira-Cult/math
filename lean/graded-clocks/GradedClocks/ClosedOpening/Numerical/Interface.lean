import GradedClocks.ClosedOpening.Board
import GradedClocks.ClosedOpening.Relabel
import GradedClocks.Internal.ApertureGradedRecognizer

/-!
# Full numerical payloads and the interface to the physical dispatcher

Search terms · decorated storage | stencil budget | captured pool |
invalid launch | consumed refusal | partial transition

An injective structural code is used even for a malformed plan. The
variable-length parser of external digits remains Form.get. Neither
local plan validity nor the width limit restricts launch fuel.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code
open Aperture.Graded.Raw

def formEncode : Form → Nat
  | .out => encode 0 0
  | .slot i => encode 1 i
  | .arr a b => encode 2 (encode (formEncode a) (formEncode b))
  | .closed a => encode 3 (formEncode a)
  | .fold a => encode 4 (formEncode a)

def entryEncode : Entry → Nat
  | .dead => 0
  | .port => 1
  | .val a => formEncode a + 2

def planEncode (q : Plan) : Nat :=
  encode q.fuel (encode q.depth (encode (formEncode q.goal)
    (encode (pack (q.pool.map entryEncode)) (Aperture.Code.bit q.base))))

def treeEncode : Wire 0 → Nat
  | .blank => encode 0 0
  | .hit c => encode 1 c.val
  | .arr u v => encode 2 (encode (treeEncode u) (treeEncode v))
  | .pair u => encode 3 (treeEncode u)

def stencilEncode (w : Stencil 0) := encode w.h (treeEncode w.u)

def payload : Relabel Plan (Stencil 0) Nat Nat := ⟨planEncode, stencilEncode⟩
def stateCode (s : Position) := Graded.Code.state (payload.state s)
def optionStateCode : Option Position → Nat
  | none => 0
  | some s => stateCode s + 1

def planOK (n d : Nat) (q : Plan) : Prop :=
  q.valid n d = true ∨ ∃ a, q = Plan.initial a
def wireOK (d : Nat) (w : Stencil 0) : Prop := w.h ≤ d

def moveCode : Move → Nat
  | .pick i => encode 0 i
  | .bind q => encode 1 (planEncode q)
  | .feed q t => encode 2 (encode (planEncode q) (planEncode t))
  | .seal q w => encode 3 (encode (planEncode q) (stencilEncode w))
  | .replay q => encode 4 (planEncode q)

def buildAnswer : Option Move → Nat
  | none => 0
  | some m => moveCode m + 1

def decisionCode : Decision (Stencil 0) → Nat
  | .blank => encode 0 0
  | .hit c => encode 1 c
  | .arrow u v => encode 2 (encode (stencilEncode u) (stencilEncode v))
  | .paired w => encode 3 (stencilEncode w)

def wireAnswer (w : Stencil 0) (a : Nat) :=
  if a = Raw.wireCode w then decisionCode (Raw.decide w) + 1 else 0

def BuildExact (n d : Nat) (f : PR 2) : Prop :=
  ∀ q : Plan, planOK n d q → ∀ l a,
    test f (encode (planEncode q) l) a = buildAnswer (q.build n d l a)

def WireExact (d : Nat) (f : PR 2) : Prop :=
  ∀ w : Stencil 0, wireOK d w → ∀ a,
    test f (stencilEncode w) a = wireAnswer w a

def LaunchExact (f : PR 1) : Prop :=
  ∀ a, unary f a = planEncode (Plan.initial a)

end Aperture.Graded.Port.Numerical

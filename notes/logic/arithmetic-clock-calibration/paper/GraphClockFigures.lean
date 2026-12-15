import ApertureGraded

namespace GraphClockFigures
open Aperture.Graded

/-- Return only answers to actual asks; require exactly a complete,
unblocked play, with no unread digits. -/
def replies (g d : Nat) : State Nat Nat → List Nat → Option (List Nat)
  | .run _ [], [] => some []
  | .run x (op :: k), a :: as => do
      let rest ← replies g d (step (clock g d) x k a op) as
      match op with
      | .ask _ => return a :: rest
      | _ => return rest
  | _, _ => none

def play : List Nat :=
  [2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

example : play.length = 23 ∧ replies 0 2 start play = some [7] := by decide +kernel

def addr (f : Box Nat Nat) : Option (Nat × Nat) :=
  (atom f).map fun (c, i, _) => (c, i)

def pinned : Link := .lift (some 0) (.shift 1)
def topTag : Box Nat Nat := .tag 1 1 .endMark

example : addr (.guard 2 pinned false topTag) = some (1, 2) := by decide +kernel
example : (gap 0).get true 1 1 = some 0 ∧
    addr (.guard 2 (gap 0) true topTag) = none := by decide +kernel

end GraphClockFigures

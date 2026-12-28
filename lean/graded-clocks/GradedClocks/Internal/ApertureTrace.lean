import GradedClocks.Internal.ApertureRank

namespace Aperture
inductive Event where
  | silent
  | reply (n : Nat)
  | control (n : Nat)
  deriving DecidableEq

def Event.external : Event → Event
  | .control _ => .silent
  | e => e

def Event.answers : Event → List Nat
  | .reply n => [n]
  | _ => []

inductive Trace {P W : Type} (R : Rules P W) (label : Op P W → Nat → Event) :
    State P W → List Event → State P W → Prop where
  | nil (s) : Trace R label s [] s
  | cons {x k op a es t} (rest : Trace R label (step R x k a op) es t) :
      Trace R label (.run x (op::k)) (label op a :: es) t

def clockLabel : I → Nat → Event
  | .ask _, n => .reply n
  | .launch, n | .build .., n | .wire .., n => .control n
  | _, _ => .silent

namespace Raw
variable {d : Nat}

def sourceLabel (op : Instr d) (n : Nat) :=
  if visible op then Event.reply n else .silent

theorem retained (b : Body d) (op : Instr d) (a : Nat) :
    (clockLabel (instr op) ((control b op).getD a)).external = sourceLabel op a := by
  cases op <;> rfl

theorem embedTrace {b : Body d} {s t : Config d} {es}
    (run : Trace (rules b) sourceLabel s es t) :
    ∃ xs, Trace (clock d) clockLabel (project s) xs (project t) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  induction run with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | @cons x k op a es t rest ih =>
    obtain ⟨xs,h,he,hl,ha⟩ := ih
    rw [stepMap] at h
    refine ⟨_,.cons h,?_,?_,?_⟩
    · rw [List.map_cons,retained,he]
    · simp [hl]
    · simp only [List.flatMap_cons,ha]
      cases op <;> rfl

#print axioms embedTrace
end Raw
end Aperture

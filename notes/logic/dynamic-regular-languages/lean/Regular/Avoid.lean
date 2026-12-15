module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Infix

/-!
# A concrete three-state automaton for the absence of consecutive copies of a letter
-/

@[expose] public section

namespace UnaryDyn

variable {α : Type}

/-- The two distinguished letters must be adjacent in the represented word. -/
def avoidsDouble (a : α) : Language α := {w | ¬ [a, a] <:+: w}

open scoped Classical in
/-- `none` is the rejecting sink. The live state remembers whether the last letter was `a`. -/
noncomputable def avoidDFA (a : α) : DFA α (Option Bool) where
  start := some false
  accept := {q | q ≠ none}
  step q b :=
    match q with
    | none => none
    | some prev => if a = b then (if prev then none else some true) else some false

private theorem avoid_dead (a : α) (w : List α) :
    (avoidDFA a).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem avoid_live (a : α) (w : List α) (prev : Bool) :
    (avoidDFA a).evalFrom (some prev) w ≠ none ↔
      ¬ [a, a] <:+: w ∧ (prev = true → ¬ [a] <+: w) := by
  classical
  induction w generalizing prev with
  | nil => simp
  | cons b w ih =>
    have hstep : (avoidDFA a).step (some prev) b =
        (if a = b then (if prev then none else some true) else some false) := rfl
    rw [DFA.evalFrom_cons, hstep, List.infix_cons_iff, List.cons_prefix_cons,
      List.cons_prefix_cons]
    by_cases h : a = b
    · subst b
      cases prev <;> simp [avoid_dead, ih, and_comm]
    · simp [h, ih]

theorem avoidDFA_accepts (a : α) : (avoidDFA a).accepts = avoidsDouble a := by
  apply Language.ext
  intro w
  rw [DFA.mem_accepts]
  change (avoidDFA a).evalFrom (some false) w ≠ none ↔ ¬ [a, a] <:+: w
  simp [avoid_live]

end UnaryDyn

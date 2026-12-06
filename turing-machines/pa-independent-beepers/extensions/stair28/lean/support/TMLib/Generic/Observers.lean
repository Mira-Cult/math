import Shared.Beeping.Events
import TMLib.Generic.Core

namespace TMLib.Generic
namespace Machine

variable (M : Machine n inks Cell Move) [DecidableEq Cell]

/-- Post-halt semantic ticks are silent; a marked actual halt beeps once. -/
def eventSystem : Shared.Beeping.EventSystem (Config n inks Cell) :=
  ⟨M.initial, fun c => ((M.step c).1,(M.step c).2.beep)⟩

@[simp] theorem eventSystem_run (t : Nat) : M.eventSystem.run t = M.run t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Shared.Beeping.EventSystem.run_succ, ih]
    exact (M.advance_succ_end t M.initial).symm

theorem eventSystem_beep (t : Nat) :
    M.eventSystem.BeepAt t ↔ (M.step (M.run t)).2.beep = true := by
  change (M.step (M.eventSystem.run t)).2.beep = true ↔ _
  rw [eventSystem_run]

variable [BEq Cell] [Hashable Cell]

omit [DecidableEq Cell] in
theorem observeAdvance_succ_end (k : Nat) (r : Report n inks Cell) :
    M.observeAdvance (k+1) r = M.observeStep (M.observeAdvance k r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact ih (M.observeStep r)

omit [DecidableEq Cell] in
@[simp] theorem observeAdvance_clock (k : Nat) (r : Report n inks Cell) :
    (M.observeAdvance k r).clock = r.clock + k := by
  induction k generalizing r with
  | zero => simp [observeAdvance]
  | succ k ih =>
    rw [observeAdvance, ih]
    change r.clock + 1 + k = r.clock + (k + 1)
    omega

omit [DecidableEq Cell] in
@[simp] theorem execute_clock (k : Nat) : (M.execute k).clock = k := by
  simp [execute]

variable [LawfulBEq Cell] [LawfulHashable Cell]

theorem execute_events_succ (k : Nat) :
    (M.execute (k+1)).eventsRev =
      if (M.step (M.run k)).2.beep then k :: (M.execute k).eventsRev else (M.execute k).eventsRev := by
  have hex : M.execute (k+1) = M.observeStep (M.execute k) :=
    M.observeAdvance_succ_end k _
  rw [hex, M.observeStep_events, M.execute_exact, M.execute_clock]

/-- A listed event belongs to exactly its pre-transition index, strictly below fuel. -/
theorem execute_mem_events (fuel t : Nat) :
    t ∈ (M.execute fuel).eventsRev ↔ t < fuel ∧ M.eventSystem.BeepAt t := by
  induction fuel with
  | zero => simp [execute,observeAdvance]
  | succ k ih =>
    rw [M.execute_events_succ]
    by_cases h : (M.step (M.run k)).2.beep = true
    · rw [if_pos h, List.mem_cons, ih]
      constructor
      · rintro (eq | ⟨u, e⟩)
        · exact ⟨by omega, eq ▸ (M.eventSystem_beep k).2 h⟩
        · exact ⟨by omega, e⟩
      · rintro ⟨u,e⟩
        by_cases eq : t=k
        · exact Or.inl eq
        · exact Or.inr ⟨by omega,e⟩
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨u,e⟩
        exact ⟨by omega,e⟩
      · rintro ⟨u,e⟩
        have neq : t≠k := by
          intro eq
          subst t
          exact h ((M.eventSystem_beep k).1 e)
        exact ⟨by omega,e⟩

end Machine
end TMLib.Generic

import TMLibPA.UnaryTrace
import Stair28.SeededUnaryEntry

namespace Stair28.SeededUnaryPA
open BeeperPA.Spec.PA
open TMLib.Generic TMLib.Generic.Geometry
open SeededUnaryEntry TMLibPA.UnaryTrace
set_option autoImplicit false

abbrev Halt (n t : Nat) : Prop := HaltAt guard 1 n t
def haltFormula : Form := (haltPos guard 1).toForm
def total : Form := totalFormula guard 1

theorem literal_input (n : Nat) :
    unaryConfig guard 1 n = inputAtGuard n := by
  refine congrArg (fun tape => Config.mk (some (0:Fin 6)) (0:Int) tape) ?_
  funext x
  rw [show SeededUnaryEntry.guard.startHead = 0 from rfl,
    show SeededUnaryEntry.guard.blank = 0 from rfl,Int.zero_add,Int.zero_add]
  exact (input_tape n x).symm

theorem halt_native (n t : Nat) :
    Halt n t ↔ (guard.step (guard.advance t (inputAtGuard n))).2.stop =
      some .explicitHalt := by
  unfold Halt HaltAt
  rw [literal_input]

/-- Exact selected open formula and genuine native H, not a state
number, a missing arm, or an unqualified quiescent configuration. -/
theorem open_exact (env : Env) :
    haltFormula.holds env ↔
      (guard.step (guard.advance (env 1) (inputAtGuard (env 0)))).2.stop =
      some .explicitHalt :=
  (halt_exact guard rfl 1 env).trans (halt_native _ _)

theorem total_exact (env : Env) :
    total.holds env ↔ ∀ n, ∃ t,
      (guard.step (guard.advance t (inputAtGuard n))).2.stop = some .explicitHalt := by
  rw [total,total_holds guard rfl 1]
  simp only [halt_native]

theorem pa_witness_n0 : Derives (numeral guard 1 0 1).toForm := by
  apply (numeral_derives_iff guard rfl 1 0 1).mpr
  change Halt 0 1
  rw [halt_native,empty_moving_halt.1]
  rfl

theorem pa_witness_n1 : Derives (numeral guard 1 1 18).toForm :=
  (numeral_derives_iff guard rfl 1 1 18).mpr (by unfold HaltAt; rfl)

theorem after_not_halt : ¬ Derives (numeral guard 1 0 2).toForm :=
  fun h => (by unfold Halt HaltAt; decide : ¬ Halt 0 2) ((numeral_derives_iff guard rfl 1 0 2).mp h)

/-- Distinguishes exactly the undefined-arm from the external moving
H, even though both make the subsequent state inactive. -/
private def hole : Machine 1 2 Int LR :=
  ⟨Geometry.line,fun _ _ => none,0,0,(-12)⟩

theorem hole_not_halt : ¬ Derives (numeral hole 1 0 0).toForm :=
  fun h => (by unfold HaltAt; decide : ¬ HaltAt hole 1 0 0) ((numeral_derives_iff hole rfl 1 0 0).mp h)

#print axioms Stair28.SeededUnaryPA.open_exact
#print axioms Stair28.SeededUnaryPA.pa_witness_n1
#print axioms Stair28.SeededUnaryPA.hole_not_halt
#print axioms TMLibPA.UnaryTrace.total_instance

end Stair28.SeededUnaryPA

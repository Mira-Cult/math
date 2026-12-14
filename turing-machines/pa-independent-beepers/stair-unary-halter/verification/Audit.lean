import Stair28ToConPA
import Stair28.UnaryBattleTotal

namespace Stair28PublicHalter
open BeeperPA.Spec.PA
open Stair28.SeededUnaryEntry

theorem arithmetic_totality_true (e : Env) : Stair28.SeededUnaryPA.total.holds e := by
  apply (Stair28.SeededUnaryPA.total_exact e).2
  intro n
  obtain ⟨t, h⟩ := Stair28.UnaryBattleTotal.halts_on_every_unary_input n
  refine ⟨t, ?_⟩
  change (Stair28.UnaryBattleTotal.Actual.step
    (Stair28.UnaryBattleTotal.Actual.advance t (inputAtGuard n))).2.stop = some .explicitHalt
  rw [h] <;> rfl

#check Stair28.UnaryBattleTotal.halts_on_every_unary_input
#check (Stair28ToHardy.TotalToHardy.total_implies_hardy :
  Derives (.imp Stair28.SeededUnaryPA.total PAKit.CNF.H_Hardy))
#check (PAKit.HardyToConPA.hardy_implies_ConPA :
  Derives (.imp PAKit.CNF.H_Hardy StairCore.ObjectCon.ConPA))
#check (Stair28ToConPA.original_stair_unary_total_implies_ConPA :
  Derives (.imp Stair28.SeededUnaryPA.total StairCore.ObjectCon.ConPA))

#print axioms Stair28.UnaryBattleTotal.halts_on_every_unary_input
#print axioms Stair28.SeededUnaryPA.total_exact
#print axioms arithmetic_totality_true
#print axioms Stair28ToHardy.TotalToHardy.total_implies_hardy
#print axioms PAKit.HardyToConPA.hardy_implies_ConPA
#print axioms Stair28ToConPA.original_stair_unary_total_implies_ConPA

end Stair28PublicHalter

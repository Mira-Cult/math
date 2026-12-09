import Stair28ToHardy.GuardToBattlePA
import Stair28ToHardy.WormBattlePA

/-!
# Full PA-Internal Bridge: `Stair28.SeededUnaryPA.total → PAKit.CNF.H_Hardy`

Composes:
1. `Stair28ToHardy.GuardToBattlePA.total_implies_seeded_battle`:
   inside `BeeperPA.Spec.PA`, totality of the exact original 6-state, 6-symbol, 30-arm guarded
   unary Turing machine `Stair28.SeededUnaryEntry.guard` implies a β-coded terminating
   `CandStepWorm` battle from `[seedTerm n]` for every `n`.
2. `Stair28ToHardy.WormBattlePA.wormBattle_forces_hardy`:
   inside `BeeperPA.Spec.PA`, any β-coded terminating `CandStepWorm` battle from `[seedTerm n]`
   forces the shared Hardy termination sentence `PAKit.CNF.H_Hardy`.
-/
namespace Stair28ToHardy.TotalToHardy

open BeeperPA.Spec.PA
open PAKit.ND PAKit.CNF
open Stair28ToHardy.GuardToBattlePA Stair28ToHardy.WormBattlePA
set_option autoImplicit false

theorem total_implies_hardy :
    Derives (.imp Stair28.SeededUnaryPA.total PAKit.CNF.H_Hardy) := by
  change Prov [] _
  refine impI (allI 0 (freshInCtx_cons (by simp [Stair28.SeededUnaryPA.total, TMLibPA.UnaryTrace.total_closed]) (freshInCtx_nil _)) ?_)
  have hBattleAll : Prov [Stair28.SeededUnaryPA.total] (.all 0 (ExBattleAt (GuardToBattlePA.seedTerm (.var 0)))) :=
    impE (ofDerives total_implies_seeded_battle) assumeHead
  have hBattle0 : Prov [Stair28.SeededUnaryPA.total]
      (.ex 3 (.ex 4 (.ex 5 (WormBattleRun (.var 3) (.var 4) (.var 5) (.var 0))))) :=
    allE_self 0 _ hBattleAll
  have hHardy0 : Prov [Stair28.SeededUnaryPA.total]
      (.imp (.ex 3 (.ex 4 (.ex 5 (WormBattleRun (.var 3) (.var 4) (.var 5) (.var 0)))))
            (.all 1 (.imp (TauO (.succ (.succ (.succ (.var 0)))) (.var 1))
                          (.ex 2 (HaltsIn (.var 1) (.var 0) (.var 2)))))) :=
    allE_self 0 _ (ofDerives wormBattle_forces_hardy)
  exact impE hHardy0 hBattle0

#print axioms total_implies_hardy

end Stair28ToHardy.TotalToHardy

import ArithmeticSimulation
import SelectedPhysicalRank
import ModeRecursorClock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace SelectedArithmetic
open Aperture Aperture.Tree Aperture.Bridge Subclock.FiniteType
open Aperture.Tier.Native.Ask Aperture.Pure.Online Aperture.Graded
open NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal

theorem simpleOfWithin {g l Γ m a}(d:Check g Γ m a)(h:within l d=true):simpleOnly d=true:=by
 induction d <;> simp_all [within,simpleOnly,Bool.and_eq_true]

theorem cacheStrict (e:Nat→Nat→Nat)(w:Source 0){l:Nat}(h:within l w.typed=true):
 rank (Cache.reader e w.tree [])<ε₀ :=
 (mono (actualCacheBound e w (simpleOfWithin w.typed h))).trans_lt (closedRank w (simpleOfWithin w.typed h))

theorem printedSelectedRank (p:PR 2)(w:Source 0){l d:Nat}(h:within l w.typed=true)
 (b:Aperture.Graded.Port.Service.Printed 0 p w)(r:b.guard≤d):
 let Q:=outcome (library p) w (Nat.le_trans b.covers r) false
 let P:=outcome (library p) w (Nat.le_trans b.covers r) true
 rank Q≤rank P ∧ rank P<ε₀ := by
 dsimp
 have u:=universal b r
 apply selectedRankBound _ u.2.2.1 u.2.2.2.1
 rw [u.2.1]
 exact cacheStrict _ _ h

/-- The original selected physical outcome and the unchanged-reply
chronological outcome, at every admitted width. The comparison here
does not bound unselected grade-zero plays. -/
theorem sourceSelectedRank (p:PR 2)(w:Source 0){l d:Nat}(h:within l w.typed=true)
 (r:(build l w p h).guard≤d):
 let b:=build l w p h
 let Q:=outcome (library p) w (Nat.le_trans b.covers r) false
 let P:=outcome (library p) w (Nat.le_trans b.covers r) true
 rank Q≤rank P ∧ rank P<ε₀ := by
 dsimp
 have u:=universal (build l w p h) r
 apply selectedRankBound _ u.2.2.1 u.2.2.2.1
 rw [u.2.1]
 exact cacheStrict _ _ h

theorem printedOrderTree (p:PR 2)(w:Source 0){d:Nat}
 (b:Aperture.Graded.Port.Service.Printed 0 p w)(r:b.guard≤d)
 (good:Correct (test p) w)(E:Descent.Order)(same:∀ y x,test p y x=1↔E.lt y x):
 outcome (library p) w (Nat.le_trans b.covers r) false=Descent.descent E:=
 orderTree (library p) w (Nat.le_trans b.covers r) good E same

theorem printedOrderRank (p:PR 2)(w:Source 0){d:Nat}
 (b:Aperture.Graded.Port.Service.Printed 0 p w)(r:b.guard≤d)
 (good:Correct (test p) w)(E:Descent.Order)(same:∀ y x,test p y x=1↔E.lt y x):
 rank (outcome (library p) w (Nat.le_trans b.covers r) false)=Ordinal.type E.lt:=by
 rw [printedOrderTree p w b r good E same,descentRank]

#print axioms printedSelectedRank
#print axioms printedOrderRank
#print axioms cacheStrict
#print axioms sourceSelectedRank
end SelectedArithmetic

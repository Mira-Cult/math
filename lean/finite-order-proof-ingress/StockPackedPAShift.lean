import StockIndexedSuccNeNumerical
import StockPAAllShape

/-! An authored expression is compiled once into canonical term
operations; at run time the emitted PR term only reads the single
fresh-base number. No source or guarded expression renderer runs. -/
namespace StockPackedPAShift
open RichGentzen StockScopeFieldShift
open Aperture.Bridge
open Aperture.Code (add runAdd)
open StockIndexedSuccNeNumerical (W small pack runPack runSmall)
open StockIndexedUnifiedPRPaint (termWord)

def emit : E → W
  | .p s i => pack 0 [small s,add (.proj 3) (small i)]
  | .slot i => pack 1 [small i]
  | .zero => pack 2 []
  | .succ a => pack 3 [emit a]
  | .add a b => pack 4 [emit a,emit b]
  | .mul a b => pack 5 [emit a,emit b]
  | .abs s a => pack 6 [small s,emit a]
  | .bot => pack 7 []
  | .eq a b => pack 8 [emit a,emit b]
  | .ap a b => pack 9 [emit a,emit b]
  | .neg a => pack 10 [emit a]
  | .conj a b => pack 11 [emit a,emit b]
  | .all s a => pack 12 [small s,emit a]

theorem eval (a : E) (x : Fin 4 → Nat) :
    (emit a).eval x = termWord (shift (x 3) a) := by
  induction a <;> simp_all only [emit,shift,termWord,runPack,runSmall,List.map_cons,List.map_nil,runAdd,PR.eval]

/-- No new earlier first-match can be introduced by shifting both
formulas under the same legal fresh-base map. -/
theorem shiftInjective (n : Nat) {e f : E} (h : shift n e = shift n f) : e = f := by
  induction e generalizing f <;> cases f <;>
    simp only [shift,reduceCtorEq,E.p.injEq,E.slot.injEq,E.succ.injEq,E.add.injEq,
      E.mul.injEq,E.abs.injEq,E.eq.injEq,E.ap.injEq,E.neg.injEq,E.conj.injEq,
      E.all.injEq,Nat.add_left_cancel_iff] at h ⊢
  all_goals first | exact h | solve_by_elim | constructor <;> solve_by_elim [And.left,And.right]

#print axioms eval
#print axioms shiftInjective
end StockPackedPAShift

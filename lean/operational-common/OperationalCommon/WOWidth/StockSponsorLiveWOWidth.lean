import OperationalCommon.WOCofinal.StockSponsorLiveWOCofinal


/-!
**Search terms** · necessity of launch width in the entire graded clock,
large initial marks forced independently of the implementation. Number
of rounds and every fixed finite prefix of widths excluded together.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

open Tree

def avoid (k w : Nat) (t : Tree Nat) := Tree.join t (Graded.Q (k-2) true w)

theorem cut (h : 2 ≤ k) {full : Bool} {t : Tree Nat} (a : Earlier t (Levels.level k full))
    (w : Nat) : Earlier (avoid k w t) (Levels.level k full) :=
  Levels.Zero.joinEarlier h _ _ _ a (Levels.Zero.properStage h w true full)

theorem stages {j w : Nat} (g : Nat) (p : j ≤ w) :
    Graded.cap g j true ≼ Graded.Q g true w := by
  induction p with
  | refl => exact Graded.capQ _ _ _
  | step _ ih => exact Tree.trans ih (Graded.increasing _ _ _).1

/-- For any candidate, even with a different strategy, a clock of
width at most w in an allowed grade cannot solve this particular task. -/
theorem required {p : PR 2} {w : Nat} {t : Tree Nat} {A : Type}
    (f : Rounds.Forces p (avoid k w t)) {s : Tree A}
    (wins : Rounds.Wins (test p) (fun _ => True) s) (grade : g ≤ k-2)
    {pulse : Bool} (bound : s ≼ Graded.cap g d pulse) : w < d := by
  apply Nat.lt_of_not_ge
  intro j
  exact f _ wins (Tree.trans bound (Tree.trans (Graded.gradeMono grade _ _)
    (Tree.trans (Graded.fullBound _ _ _) (Tree.trans (stages _ j) (Tree.joinRight _ _)))))

theorem wide {w : Nat} {t : Tree Nat} (f : Rounds.Forces i.code (avoid k w t)) :
    w < width i :=
  required f (Rounds.pays i) (Nat.le_refl _) (Tier.Native.Ask.Static.fixedAll i false)

theorem rejectSmaller {p : PR 2} {w : Nat} {t : Tree Nat}
    (f : Rounds.Forces p (avoid k w t)) : Rounds.Forces p t :=
  fun s h a => f s h (Tree.trans a (Tree.joinLeft _ _).1)

end Machine

end StockSponsor.Live.WOEditor

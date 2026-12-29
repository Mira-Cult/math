import OperationalCommon.WONecessary.StockSponsorLiveWONecessary
import FiniteOrderAnalysis.Internal.ApertureGlassSeparation


/-!
**Search terms** · exact ambient grade and minimal source order forced by
selected witness demand. Test simultaneously against any subrank,
the preceding theory and an arbitrary finite list of widths.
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

theorem needs (h : 2 ≤ k) {full} {t : Tree Nat} (l : Earlier t (Levels.level k full))
    (w : Nat) : ∃ i : Target.Input k, Needs k w t i.code := by
  have a := cut h l w
  by_cases u : k = 2
  · obtain ⟨i,s⟩ := (Rounds.demands h _ _).mp a
    exact ⟨i,s,fun _ _ => by omega⟩
  have b : Earlier (Levels.level (k-1) true) (Levels.level k full) := by
    have e := Levels.Zero.strictGrowth (by omega : 2 ≤ k-1) true full
    rwa [show k-1+1=k by omega] at e
  have j := Levels.Zero.joinEarlier h _ _ _ a b
  obtain ⟨i,f⟩ := (Rounds.demands h _ _).mp j
  refine ⟨i,fun s q v => f s q (Tree.trans v (Tree.joinLeft _ _).1),?_⟩
  intro A s q g d p r
  apply Nat.le_of_not_gt
  intro low
  have c : Graded.cap ((k-1)-2) d true ≼ Levels.level (k-1) true :=
    (Levels.levelSpec _ _ _).mp (Tree.refl _) d
  apply f _ q
  exact Tree.trans r (Tree.trans (Graded.gradeMono (by omega : g ≤ (k-1)-2) _ _)
    (Tree.trans (Graded.fullBound _ _ _) (Tree.trans c (Tree.joinRight _ _))))

theorem exactGrade (h : 2 ≤ k) {full} {t : Tree Nat} (l : Earlier t (Levels.level k full))
    (w : Nat) :
    ∃ i : Target.Input k, Decode.compile k i.proof = some i ∧
      grade i = k-2 ∧ w < width i ∧ Rounds.Hard i.code t ∧
      (∀ l, l < k → ∀ q : Pf, infer (Ctx.empty l) q ≠ some ⟨[],[sentence i.code]⟩) ∧
      (∀ j : Target.Input k, j.code = i.code → grade j = k-2 ∧ w < width j) := by
  obtain ⟨i,a⟩ := needs h l w
  refine ⟨i,Decode.complete i,a.same.1,a.same.2,a.real.2,fun _ v => a.refute v,?_⟩
  intro j e
  have b := a.minimal j e
  exact ⟨Nat.le_antisymm (gradeOK j) b.2.1,b.2.2 (gradeOK j)⟩

#print axioms needs
#print axioms exactGrade

end Machine

end StockSponsor.Live.WOEditor

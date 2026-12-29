import OperationalCommon.WOSelected.StockSponsorLiveWOSelected
import OperationalCommon.WOGrade.StockSponsorLiveWOGrade


/-!
**Search terms** · minimum Stock order forces an actual cut at the top
sort even in an open proof, failure already at Z₂ forces a
nonanalytic cut at that grade. Effective selector, no minimization.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open Tier.Source
open Machine (Needs)
variable {k w : Nat} {t : Tree Nat} {p : PR 2} {q : Pf}

def testCut (k : Nat) := if k ≤ 2 then small else low (k-1)

def Minimal (k : Nat) (p : PR 2) :=
  ∀ j, j < k → ∀ q : Pf, infer (Ctx.empty j) q ≠ some ⟨[],[sentence p]⟩

theorem indispensable (a : Needs k w t p) : Minimal k p :=
  fun _ e => a.refute e

theorem room (k : Nat) : (Ctx.empty k).embedNext = Ctx.empty (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons 0) ih

theorem closedHigh (h : 2 ≤ k) (m : Minimal (k+1) p)
    (a : infer (Ctx.empty (k+1)) q = some ⟨[],[sentence p]⟩)
    (b : locate (low k) q = none) : False := by
  rw [←room] at a
  apply m k (Nat.lt_succ_self _) q
  have e : low (Ctx.empty k).length (sentence p) := height (Names.twoOrMore p h)
  have c : (Ctx.empty k).allows .nat = true := by
    simp [Ctx.empty,Ctx.allows,SortTy.level]; omega
  exact lower c a (by simpa [Band,Model.side] using e)
    (by simpa [Ctx.empty] using b)

theorem sentenceFits (h : 2 ≤ k) (p : PR 2) : low k (sentence p) = true := by
  simpa only [Ctx.empty,List.length_replicate] using height (a := sentence p)
    (C := Ctx.empty k) (Names.twoOrMore p h)

theorem fitsThreshold (k : Nat) (p : PR 2) : testCut k (sentence p) = true := by
  unfold testCut
  split
  · exact (sentenceFalse p).1
  · exact sentenceFits (by omega) p

theorem closedMinimal (m : Minimal k p)
    (a : infer (Ctx.empty k) q = some ⟨[],[sentence p]⟩) :
    ∃ s, Selected (testCut k) (Ctx.empty k) q s := by
  apply location a
  unfold testCut
  split
  · intro e
    obtain ⟨s,v,_⟩ := needed (k := k) ⟨p,q,a⟩
    rw [e] at v
    contradiction
  · cases k with
    | zero => omega
    | succ j => exact closedHigh (by omega) m a

theorem openMinimal (m : Minimal k p) (a : infer (context k) q = some (Cursor.goal p .start)) :
    ∃ s, Selected (testCut k) (context k) q s := by
  unfold testCut
  split
  · exact premise a
  · apply location a
    intro b
    cases k with
    | zero => omega
    | succ j =>
      apply closedHigh (by omega) m (shellOK (by omega) p a)
      simp only [Nat.succ_sub_one] at b
      simp [shell,locate,b]

theorem threshold (h : 2 ≤ k) {full} (a : Tree.Earlier t (Levels.level k full)) (w : Nat) :
    ∃ i : Target.Input k, Needs k w t i.code ∧
      (∀ q, infer (Ctx.empty k) q = some ⟨[],[sentence i.code]⟩ →
        ∃ s, Selected (testCut k) (Ctx.empty k) q s) ∧
      (∀ q, infer (context k) q = some (Cursor.goal i.code .start) →
        ∃ s, Selected (testCut k) (context k) q s) := by
  obtain ⟨i,u⟩ := Machine.needs h a w
  exact ⟨i,u,fun _ => closedMinimal (indispensable u),fun _ => openMinimal (indispensable u)⟩

#print axioms threshold

end Pivot

end StockSponsor.Live.WOEditor

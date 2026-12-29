import OperationalCommon.WOAdversary.StockSponsorLiveWOAdversary
import GradedClocks.Internal.ApertureGradedRecognizer


/-!
**Search terms** · round complexity of adjacent failure in the actual KB history
order. Extend the address induction in ApertureKB.labels by sibling
comparison, including children whose continuations are leaves.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Rounds

open Tree KB

theorem siblings (w : Word) (i : Nat) : before (w ++ [i]) (w ++ [i+1]) = true := by
  induction w with
  | nil => simp [before]
  | cons j w ih => simp [before,ih]

theorem history (t : Tree Nat) (e : Failure.Test)
    (extendsOrder : ∀ y x, (order t).lt y x → e y x = 1) : Fan e t (label []) := by
  suffices ∀ s : Tree Nat, ∀ p : Word,
      (∀ w, valid t (p.reverse ++ w) = valid s w) → Fan e s (label p) from
    this t [] (fun _ => rfl)
  intro s
  induction s with
  | leaf => exact fun _ _ => trivial
  | node k ih =>
    intro p h
    refine ⟨fun i => label (i::p),?_,?_,?_⟩
    · intro i
      apply extendsOrder
      have a := h []
      simp [valid] at a
      change earlier t (label (i::p)) (label p) = true
      simp [label,earlier,unpack_pack,h,a,valid,earlierExtension]
    · intro i
      apply extendsOrder
      change earlier t (label (i::p)) (label ((i+1)::p)) = true
      simp [label,earlier,unpack_pack,h,valid,siblings]
    · intro i
      apply ih i (i::p)
      intro w
      simp [h,valid]

theorem clock (g d : Nat) :
    Fan (test (Graded.Code.program g d)) (Graded.cap g d true) (label []) := by
  apply history
  intro y x h
  rw [Graded.Code.decides,ite_eq_left (show (Graded.Code.historyOrder g d).lt y x from h)]

/-- No promise of returning the *first* failure or of inspecting one
position at a time. Even the next batch size can depend on all replies. -/
theorem forced {A : Type} {s : Tree A} {g d : Nat}
    (w : Wins (test (Graded.Code.program g d)) (fun _ => True) s) :
    Graded.cap g d true ≼ s :=
  necessary (clock g d) w

theorem arbitraryBatches {s : Tree Batch.Oracle} {g d : Nat} {f : Batch.Task}
    (h : Batch.Solves f [] (fun _ => 0) s)
    (correct : ∀ r : Batch.Oracle,
      test (Graded.Code.program g d) (r (f r + 1)) (r (f r)) ≠ 1) :
    Graded.cap g d true ≼ s := by
  apply forced
  exact restrict (batch correct h) fun _ _ _ a => by cases a

#print axioms arbitraryBatches

end Rounds

end StockSponsor.Live.WOEditor

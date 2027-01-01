import PrimitiveDescent.Internal.DriverTerminal
import GradedClocks.Internal.ApertureGradedSafe

/-! Separate ordinary-program physical termination from host clock
accessibility. This is used only to exhibit genuine reachable terminal
states of the direct compiler, not in the positive readiness proof
from literal source acceptance. -/
set_option autoImplicit false
namespace StockDriverReady
open Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.Batch Aperture.KB
open Aperture.Code (unary loop)

theorem inactiveFromAcc {g d : Nat} (b : Raw.Body g d)
    (q : State Nat Nat) (h : Acc (Edge (clock g d)) q) :
    ∀ s : Raw.Config g d, Raw.project s = q →
      ∃ n, Ready b s n ∧ ¬ active (after b s n) := by
  induction h with
  | intro q children ih =>
    intro s e
    cases s with
    | blocked =>
      exact ⟨0,by intro j h; omega,by intro a; contradiction⟩
    | run x k =>
      cases k with
      | nil => exact ⟨0,by intro j h; omega,by intro a; contradiction⟩
      | cons op k =>
        have move : Edge (clock g d) (Raw.project (tick b (.run x (op::k)))) q := by
          rw [← e,tick,Raw.stepMap]
          exact .move _ _ _ _
        obtain ⟨n,ready,stop⟩ := ih _ move _ rfl
        refine ⟨n+1,?_,stop⟩
        intro j h
        cases j with
        | zero => trivial
        | succ j => exact ready j (Nat.lt_of_succ_lt_succ h)

theorem bodyEventuallyStops {g d : Nat} (b : Raw.Body g d) :
    ∃ n, Ready b start n ∧ ¬ active (after b start n) :=
  inactiveFromAcc b start (accessible (clockStops g d)) start rfl

theorem bodyActuallyTerminal {g d : Nat} (b : Raw.Body g d) :
    ∃ n, Ready b start n ∧
      ¬ liveRegister (loop (unary Encoded.next) n (unary Encoded.init (Encoded.seed b))) := by
  obtain ⟨n,ready,stop⟩ := bodyEventuallyStops b
  refine ⟨n,ready,?_⟩
  rw [Encoded.initSpec,Encoded.many _ _ _ _ ready,List.append_nil,liveRegisterExact]
  exact stop

#print axioms inactiveFromAcc
#print axioms bodyActuallyTerminal
end StockDriverReady

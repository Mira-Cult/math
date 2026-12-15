import BeeperPA.MarkedPA
import BeeperPA.SharedBridge

/-!
# Marked-Transition Equivalence Bridge to `Shared.Beeping.Machines.Machine.singleMarked`

Connects `(M : Spec.Machine)` with `hTot : SharedBridge.IsTotalMachine M` and
`Q : Fin M.table.length` (`Q.val = qMark`) directly to
`((SharedBridge.toSharedMachine M hTot 0).singleMarked Q symMark).system`:

1. `markedBeepAt_iff_singleMarked`: pointwise marked-transition event equivalence at step `t`.
2. `markedBeepsInfinitelyOften_iff_not_eventuallySilent`: infinite marked beeping iff
   `¬ EventuallySilent`.
3. `markedBeepsInfinitelyOften_iff_not_finiteEventTimes`: infinite marked beeping iff
   `¬ FiniteEventTimes` (matching `PublicEndpoint.marked_finite_iff_P_eq_NP` verbatim).
-/

set_option autoImplicit false

namespace BeeperPA.SharedBridge

open BeeperPA
open BeeperPA.Spec
open Shared.Beeping
open Shared.Beeping.Machines

/-- Pointwise marked-transition beep equivalence at every step `t : Nat` against
    `((toSharedMachine M hTot 0).singleMarked Q symMark).system.BeepAt t`. -/
theorem markedBeepAt_iff_singleMarked
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) (t : Nat) :
    MarkedBeepAt M Q.val symMark t ↔
      ((toSharedMachine M hTot 0).singleMarked Q symMark).system.BeepAt t := by
  rw [Shared.Beeping.Machines.Machine.singleMarked_beep_iff]
  obtain ⟨hst, hhd, htp⟩ := run_bisim M hTot 0 t
  unfold MarkedBeepAt
  rw [hst, hhd, htp]
  constructor
  · rintro ⟨hq, hsym⟩
    injection hq with hq_val
    exact ⟨Fin.ext hq_val, hsym⟩
  · rintro ⟨hq, hsym⟩
    exact ⟨congrArg (fun x : Fin M.table.length => some x.val) hq, hsym⟩

/-- Infinite marked-beeping equivalence against `¬ EventuallySilent` in `Shared.Beeping`. -/
theorem markedBeepsInfinitelyOften_iff_not_eventuallySilent
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) :
    MarkedBeepsInfinitelyOften M Q.val symMark ↔
      ¬ ((toSharedMachine M hTot 0).singleMarked Q symMark).system.EventuallySilent := by
  constructor
  · intro hInf ⟨T, hT⟩
    obtain ⟨t, hTt, hBeep⟩ := hInf T
    exact hT t hTt ((markedBeepAt_iff_singleMarked M hTot Q symMark t).mp hBeep)
  · intro hNotSilent N
    apply Classical.byContradiction
    intro hNo
    apply hNotSilent
    refine ⟨N, fun t hNt hBeepS => hNo ⟨t, hNt, ?_⟩⟩
    exact (markedBeepAt_iff_singleMarked M hTot Q symMark t).mpr hBeepS

/-- Infinite marked-beeping equivalence against `¬ FiniteEventTimes` in `Shared.Beeping`,
    matching `PublicEndpoint.marked_finite_iff_P_eq_NP` verbatim. -/
theorem markedBeepsInfinitelyOften_iff_not_finiteEventTimes
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) :
    MarkedBeepsInfinitelyOften M Q.val symMark ↔
      ¬ ((toSharedMachine M hTot 0).singleMarked Q symMark).system.FiniteEventTimes := by
  rw [← EventSystem.eventuallySilent_iff_finiteEventTimes]
  exact markedBeepsInfinitelyOften_iff_not_eventuallySilent M hTot Q symMark

#print axioms markedBeepAt_iff_singleMarked
#print axioms markedBeepsInfinitelyOften_iff_not_eventuallySilent
#print axioms markedBeepsInfinitelyOften_iff_not_finiteEventTimes

end BeeperPA.SharedBridge

namespace BeeperPA

export SharedBridge
  (markedBeepAt_iff_singleMarked
   markedBeepsInfinitelyOften_iff_not_eventuallySilent
   markedBeepsInfinitelyOften_iff_not_finiteEventTimes)

end BeeperPA

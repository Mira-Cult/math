import BuchholzBeeper.Prelude
import BuchholzBeeper.Machine59.Simulates

/-!
# End-to-End BuchholzBeeper Verification (`M59` & `M60` in `Π¹₁-CA + BI`)

Reader-facing endpoint module for the 59-state `paired-detour59.tm` (`M59`) and
60-state `paired-context60.tm` (`M60`) Buchholz Hydra beepers, built on the shared
`TMLib` (`Shared.Beeping`), `PALogic`, `L2Logic`, and `BuchholzOrdinals` libraries:

1. Concrete machines `M59` and `M60` with kernel-checked `.tm` parser proofs
   (`parse_pairedDetour59`, `parse_pairedContext60`) and totality (`m59_total`, `m60_total`).
2. Instantiation of `BuchholzOrdinals.StrictCondBare.license : BuchholzLicense` via
   `m59_simulates_buchholz_hydra` and `m60_simulates_buchholz_hydra`.
3. Deliverable 1: True infinite marked beeping (`buchholz59_beeps_infinitely_often`,
   `buchholz59_beeps_infinitely_many_times`) and exact `Shared.Beeping` equivalence
   (`buchholz59_not_eventuallySilent`, `buchholz59_not_finiteEventTimes`), plus `M60`.
4. Exact Semantic Faithfulness: `L2` sentences `infiniteBeepingSentence59`,
   `infiniteBeepingManyTimesSentence59`, `notEventuallySilentSentence59` proved
   semantically equivalent to both `PALogic.Spec` and `Shared.Beeping` dynamics.
5. Deliverable 2: Unprovability and two-sided independence from full `Π¹₁-CA + BI`
   (and first-order `PA` corollaries), plus positive/non-vacuity controls and
   kernel-axiom audit (`#print axioms`).
-/

set_option autoImplicit false

namespace BuchholzBeeper

open PALogic
open PALogic.Spec
open PALogic.SharedBridge
open L2Logic
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

/-! ## 1. Concrete Machines `M59`, `M60`, & Kernel-Checked `.tm` Parser Verification -/

/-- Exact literal text of `evidence/buchholz-beeper/paired-detour59.tm` (936 bytes). -/
abbrev pairedDetour59Tm : String := Machine59.pairedDetour59Tm

/-- Exact literal text of `evidence/buchholz-beeper/paired-context60.tm` (952 bytes). -/
abbrev pairedContext60Tm : String := Machine59.pairedContext60Tm

/-- Concrete 59-state machine `paired-detour59.tm` (`entry = 0`, mark `(3, false)`). -/
abbrev M59 : Machine := Machine59.M59

/-- Concrete 60-state reference machine `paired-context60.tm` (`entry = 0`, mark `(3, false)`). -/
abbrev M60 : Machine := Machine59.M60

theorem m59_entry : M59.entry = 0 := Machine59.m59_entry
theorem m59_numStates : M59.table.length = 59 := Machine59.m59_numStates
theorem m60_entry : M60.entry = 0 := Machine59.m60_entry
theorem m60_numStates : M60.table.length = 60 := Machine59.m60_numStates

theorem parse_pairedDetour59 : parseMarkedMachine pairedDetour59Tm = some (M59, 3, false) :=
  Machine59.parse_pairedDetour59

theorem parse_pairedContext60 : parseMarkedMachine pairedContext60Tm = some (M60, 3, false) :=
  Machine59.parse_pairedContext60

theorem m59_total : IsTotalMachine M59 :=
  ⟨by decide, Machine59.m59_total⟩

theorem m60_total : IsTotalMachine M60 :=
  ⟨by decide, Machine59.m60_total⟩

/-! ## 2. Instantiation of `BuchholzLicense` (`StrictCondBare`) -/

/-- `M59` (`paired-detour59.tm`) simulates the licensed Buchholz Hydra under `StrictCondBare`. -/
noncomputable def m59_simulates_buchholz_hydra : SimulatesBuchholzHydra M59 3 false :=
  Machine59.m59_simulates_buchholz_hydra

/-- `M60` (`paired-context60.tm`) simulates the licensed Buchholz Hydra under `StrictCondBare`. -/
noncomputable def m60_simulates_buchholz_hydra : SimulatesBuchholzHydra M60 3 false :=
  Machine59.m60_simulates_buchholz_hydra

/-! ## 3. Deliverable 1: True Infinite Marked Beeping & `tmlib` Equivalence -/

theorem buchholz59_beeps_infinitely_often :
    MarkedBeepsInfinitelyOften M59 3 false :=
  SimulatesBuchholzHydra.beepsInfinitelyOften m59_simulates_buchholz_hydra

theorem buchholz59_beeps_infinitely_many_times :
    MarkedBeepsInfinitelyManyTimes M59 3 false :=
  SimulatesBuchholzHydra.beepsInfinitelyManyTimes m59_simulates_buchholz_hydra

theorem buchholz59_not_eventuallySilent :
    ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  (markedBeepsInfinitelyOften_iff_not_eventuallySilent M59 m59_total ⟨3, by decide⟩ false).mp
    buchholz59_beeps_infinitely_often

theorem buchholz59_not_finiteEventTimes :
    ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M59 m59_total ⟨3, by decide⟩ false).mp
    buchholz59_beeps_infinitely_often

theorem buchholz60_beeps_infinitely_often :
    MarkedBeepsInfinitelyOften M60 3 false :=
  SimulatesBuchholzHydra.beepsInfinitelyOften m60_simulates_buchholz_hydra

theorem buchholz60_beeps_infinitely_many_times :
    MarkedBeepsInfinitelyManyTimes M60 3 false :=
  SimulatesBuchholzHydra.beepsInfinitelyManyTimes m60_simulates_buchholz_hydra

theorem buchholz60_not_eventuallySilent :
    ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  (markedBeepsInfinitelyOften_iff_not_eventuallySilent M60 m60_total ⟨3, by decide⟩ false).mp
    buchholz60_beeps_infinitely_often

theorem buchholz60_not_finiteEventTimes :
    ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M60 m60_total ⟨3, by decide⟩ false).mp
    buchholz60_beeps_infinitely_often

/-! ## 4. Exact Semantic Faithfulness (`L2` Arithmetic Sentences ↔ Concrete TM Dynamics) -/

def infiniteBeepingSentence59 : L2.Form :=
  infiniteMarkedBeepingSentence M59 3 false

def infiniteBeepingManyTimesSentence59 : L2.Form :=
  infiniteMarkedBeepingManyTimesSentence M59 3 false

def notEventuallySilentSentence59 : L2.Form :=
  notEventuallySilentMarkedSentence M59 3 false

theorem infiniteBeepingSentence59_exact :
    L2.SentenceTrue infiniteBeepingSentence59 ↔ MarkedBeepsInfinitelyOften M59 3 false :=
  infiniteMarkedBeepingSentence_exact M59 3 false

theorem infiniteBeepingManyTimesSentence59_exact :
    L2.SentenceTrue infiniteBeepingManyTimesSentence59 ↔ MarkedBeepsInfinitelyManyTimes M59 3 false :=
  infiniteMarkedBeepingManyTimesSentence_exact M59 3 false

theorem notEventuallySilentSentence59_exact :
    L2.SentenceTrue notEventuallySilentSentence59 ↔ MarkedBeepsInfinitelyOften M59 3 false :=
  notEventuallySilentMarkedSentence_exact M59 3 false

theorem infiniteBeepingSentence59_iff_not_eventuallySilent :
    L2.SentenceTrue infiniteBeepingSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  infiniteBeepingSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M59 m59_total ⟨3, by decide⟩ false)

theorem infiniteBeepingSentence59_iff_not_finiteEventTimes :
    L2.SentenceTrue infiniteBeepingSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  infiniteBeepingSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M59 m59_total ⟨3, by decide⟩ false)

theorem infiniteBeepingManyTimesSentence59_iff_not_eventuallySilent :
    L2.SentenceTrue infiniteBeepingManyTimesSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  (infiniteBeepingManyTimesSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_manyTimes M59 3 false).symm).trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M59 m59_total ⟨3, by decide⟩ false)

theorem infiniteBeepingManyTimesSentence59_iff_not_finiteEventTimes :
    L2.SentenceTrue infiniteBeepingManyTimesSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  (infiniteBeepingManyTimesSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_manyTimes M59 3 false).symm).trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M59 m59_total ⟨3, by decide⟩ false)

theorem notEventuallySilentSentence59_iff_not_eventuallySilent :
    L2.SentenceTrue notEventuallySilentSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  notEventuallySilentSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M59 m59_total ⟨3, by decide⟩ false)

theorem notEventuallySilentSentence59_iff_not_finiteEventTimes :
    L2.SentenceTrue notEventuallySilentSentence59 ↔
      ¬ ((toSharedMachine M59 m59_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  notEventuallySilentSentence59_exact.trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M59 m59_total ⟨3, by decide⟩ false)

def infiniteBeepingSentence60 : L2.Form :=
  infiniteMarkedBeepingSentence M60 3 false

def infiniteBeepingManyTimesSentence60 : L2.Form :=
  infiniteMarkedBeepingManyTimesSentence M60 3 false

def notEventuallySilentSentence60 : L2.Form :=
  notEventuallySilentMarkedSentence M60 3 false

theorem infiniteBeepingSentence60_exact :
    L2.SentenceTrue infiniteBeepingSentence60 ↔ MarkedBeepsInfinitelyOften M60 3 false :=
  infiniteMarkedBeepingSentence_exact M60 3 false

theorem infiniteBeepingManyTimesSentence60_exact :
    L2.SentenceTrue infiniteBeepingManyTimesSentence60 ↔ MarkedBeepsInfinitelyManyTimes M60 3 false :=
  infiniteMarkedBeepingManyTimesSentence_exact M60 3 false

theorem notEventuallySilentSentence60_exact :
    L2.SentenceTrue notEventuallySilentSentence60 ↔ MarkedBeepsInfinitelyOften M60 3 false :=
  notEventuallySilentMarkedSentence_exact M60 3 false

theorem infiniteBeepingSentence60_iff_not_eventuallySilent :
    L2.SentenceTrue infiniteBeepingSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  infiniteBeepingSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M60 m60_total ⟨3, by decide⟩ false)

theorem infiniteBeepingSentence60_iff_not_finiteEventTimes :
    L2.SentenceTrue infiniteBeepingSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  infiniteBeepingSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M60 m60_total ⟨3, by decide⟩ false)

theorem infiniteBeepingManyTimesSentence60_iff_not_eventuallySilent :
    L2.SentenceTrue infiniteBeepingManyTimesSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  (infiniteBeepingManyTimesSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_manyTimes M60 3 false).symm).trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M60 m60_total ⟨3, by decide⟩ false)

theorem infiniteBeepingManyTimesSentence60_iff_not_finiteEventTimes :
    L2.SentenceTrue infiniteBeepingManyTimesSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  (infiniteBeepingManyTimesSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_manyTimes M60 3 false).symm).trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M60 m60_total ⟨3, by decide⟩ false)

theorem notEventuallySilentSentence60_iff_not_eventuallySilent :
    L2.SentenceTrue notEventuallySilentSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.EventuallySilent :=
  notEventuallySilentSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_not_eventuallySilent M60 m60_total ⟨3, by decide⟩ false)

theorem notEventuallySilentSentence60_iff_not_finiteEventTimes :
    L2.SentenceTrue notEventuallySilentSentence60 ↔
      ¬ ((toSharedMachine M60 m60_total 0).singleMarked ⟨3, by decide⟩ false).system.FiniteEventTimes :=
  notEventuallySilentSentence60_exact.trans
    (markedBeepsInfinitelyOften_iff_not_finiteEventTimes M60 m60_total ⟨3, by decide⟩ false)

/-! ## 5. Deliverable 2: `Π¹₁-CA + BI` Unprovability, Two-Sided Independence, & Controls -/

theorem buchholz59_not_provable_infinitely_often :
    ¬ Pi11CABI.Derives infiniteBeepingSentence59 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_infinitely_often m59_simulates_buchholz_hydra

theorem buchholz59_not_provable_infinitely_many_times :
    ¬ Pi11CABI.Derives infiniteBeepingManyTimesSentence59 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_infinitely_many_times m59_simulates_buchholz_hydra

theorem buchholz59_not_provable_notEventuallySilent :
    ¬ Pi11CABI.Derives notEventuallySilentSentence59 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_notEventuallySilent m59_simulates_buchholz_hydra

theorem buchholz59_pi11_cabi_independent_infinitely_often :
    ¬ Pi11CABI.Derives infiniteBeepingSentence59 ∧
    ¬ Pi11CABI.Derives (.neg infiniteBeepingSentence59) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_infinitely_often m59_simulates_buchholz_hydra

theorem buchholz59_pi11_cabi_independent_infinitely_many_times :
    ¬ Pi11CABI.Derives infiniteBeepingManyTimesSentence59 ∧
    ¬ Pi11CABI.Derives (.neg infiniteBeepingManyTimesSentence59) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_infinitely_many_times m59_simulates_buchholz_hydra

theorem buchholz59_pi11_cabi_independent_notEventuallySilent :
    ¬ Pi11CABI.Derives notEventuallySilentSentence59 ∧
    ¬ Pi11CABI.Derives (.neg notEventuallySilentSentence59) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_notEventuallySilent m59_simulates_buchholz_hydra

theorem buchholz59_pa_not_provable_infinitely_many_times :
    ¬ PA.Derives (markedBeepsInfinitelyManyTimesForm M59 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_infinitely_many_times m59_simulates_buchholz_hydra

theorem buchholz59_pa_not_provable_infinitely_often :
    ¬ PA.Derives (markedBeepsInfinitelyOftenForm M59 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_infinitely_often m59_simulates_buchholz_hydra

theorem buchholz59_pa_not_provable_notEventuallySilent :
    ¬ PA.Derives (markedNotEventuallySilentForm M59 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_notEventuallySilent m59_simulates_buchholz_hydra

theorem buchholz60_not_provable_infinitely_often :
    ¬ Pi11CABI.Derives infiniteBeepingSentence60 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_infinitely_often m60_simulates_buchholz_hydra

theorem buchholz60_not_provable_infinitely_many_times :
    ¬ Pi11CABI.Derives infiniteBeepingManyTimesSentence60 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_infinitely_many_times m60_simulates_buchholz_hydra

theorem buchholz60_not_provable_notEventuallySilent :
    ¬ Pi11CABI.Derives notEventuallySilentSentence60 :=
  SimulatesBuchholzHydra.pi11_cabi_not_derives_notEventuallySilent m60_simulates_buchholz_hydra

theorem buchholz60_pi11_cabi_independent_infinitely_often :
    ¬ Pi11CABI.Derives infiniteBeepingSentence60 ∧
    ¬ Pi11CABI.Derives (.neg infiniteBeepingSentence60) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_infinitely_often m60_simulates_buchholz_hydra

theorem buchholz60_pi11_cabi_independent_infinitely_many_times :
    ¬ Pi11CABI.Derives infiniteBeepingManyTimesSentence60 ∧
    ¬ Pi11CABI.Derives (.neg infiniteBeepingManyTimesSentence60) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_infinitely_many_times m60_simulates_buchholz_hydra

theorem buchholz60_pi11_cabi_independent_notEventuallySilent :
    ¬ Pi11CABI.Derives notEventuallySilentSentence60 ∧
    ¬ Pi11CABI.Derives (.neg notEventuallySilentSentence60) :=
  SimulatesBuchholzHydra.pi11_cabi_independent_notEventuallySilent m60_simulates_buchholz_hydra

theorem buchholz60_pa_not_provable_infinitely_many_times :
    ¬ PA.Derives (markedBeepsInfinitelyManyTimesForm M60 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_infinitely_many_times m60_simulates_buchholz_hydra

theorem buchholz60_pa_not_provable_infinitely_often :
    ¬ PA.Derives (markedBeepsInfinitelyOftenForm M60 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_infinitely_often m60_simulates_buchholz_hydra

theorem buchholz60_pa_not_provable_notEventuallySilent :
    ¬ PA.Derives (markedNotEventuallySilentForm M60 3 false) :=
  SimulatesBuchholzHydra.pa_not_derives_notEventuallySilent m60_simulates_buchholz_hydra

/-! ## 6. Positive / Non-Vacuity Controls (`Π¹₁-CA + BI`) -/

theorem pi11_cabi_sound {p : L2.Form} (h : Pi11CABI.Derives p) :
    L2.SentenceTrue p :=
  L2Logic.pi11_cabi_sound h

theorem pi11_cabi_consistent : ¬ Pi11CABI.Derives L2.Form.bot :=
  L2Logic.pi11_cabi_consistent

theorem pi11_cabi_derives_trivial_marked_beeper :
    Pi11CABI.Derives (infiniteMarkedBeepingSentence trivialBeeper 0 false) :=
  L2Logic.pi11_cabi_derives_trivial_marked_beeper

theorem pi11_cabi_derives_finite_marked_beep
    (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat)
    (h : MarkedBeepAt M qMark symMark t) :
    Pi11CABI.Derives (L2.ofPA (markedBeepAtNumeralForm M qMark symMark t)) :=
  L2Logic.pi11_cabi_derives_finite_marked_beep M qMark symMark t h

/-! ## 7. Kernel Axiom Audit -/

#print axioms parse_pairedDetour59
#print axioms parse_pairedContext60
#print axioms buchholz59_beeps_infinitely_often
#print axioms buchholz59_beeps_infinitely_many_times
#print axioms buchholz59_not_eventuallySilent
#print axioms buchholz59_not_finiteEventTimes
#print axioms infiniteBeepingSentence59_exact
#print axioms infiniteBeepingManyTimesSentence59_exact
#print axioms notEventuallySilentSentence59_exact
#print axioms buchholz59_not_provable_infinitely_often
#print axioms buchholz59_not_provable_infinitely_many_times
#print axioms buchholz59_not_provable_notEventuallySilent
#print axioms buchholz59_pi11_cabi_independent_infinitely_often
#print axioms buchholz59_pi11_cabi_independent_infinitely_many_times
#print axioms buchholz59_pa_not_provable_infinitely_many_times
#print axioms buchholz59_pa_not_provable_infinitely_often
#print axioms buchholz60_beeps_infinitely_often
#print axioms buchholz60_not_provable_infinitely_often
#print axioms buchholz60_pi11_cabi_independent_infinitely_often
#print axioms pi11_cabi_sound
#print axioms pi11_cabi_consistent

end BuchholzBeeper

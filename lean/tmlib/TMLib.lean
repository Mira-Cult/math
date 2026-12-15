import TMLib.Beeping
import TMLib.Halting
import TMLib.Stream
import TMLib.Parse

/-!
# `TMLib`

Standalone Lean 4 library (`Init` / `Std` only, zero external dependencies) unifying
Turing machine models, observer conventions, stuttering refinements, stream emitters,
and verified `.tm` / `events.tsv` parsers across Mira repositories.

## Modules
- `Shared` / `TMLib.Beeping`: Total binary Turing machines, transition-flag masks
  (`singleMarked`, `exiting`, `entering`, `exitingStates`, `enteringStates`),
  cumulative `beepCount`, `BeepsInfinitelyOften` ↔ `BeepsInfinitelyManyTimes` ↔
  `¬ EventuallySilent` ↔ `¬ FiniteEventTimes`, state-entry ↔ state-exit equivalences,
  and stuttering `EventRefinement` / `SegmentSimulation`.
- `TMLib.Halting`: Partial / halting two-way binary Turing machines (`Halts`, `Nonhalting`,
  `BeepAt`, `MarkedBeepAt`, `beepCount`, `markedBeepCount`) with decidable `IsTotalMachine`
  and lossless isomorphism `toShared` / `ofShared` to `Shared.Beeping.Machines.Machine`.
- `TMLib.Stream`: Transition-labelled multi-symbol emitters (`WordEventSystem`,
  `machineWordSystem`, `emittedPrefix`) and `WordRefinement` / `WordSegmentSimulation`.
- `TMLib.Parse`: Pure-Lean parsers and decidable well-formedness predicates for `.tm`
  files (compact `entry=...` + `q w0d0n0 w1d1n1`, Busy Beaver `1RB0LA_...`, and row format)
  and `events.tsv` observer tables.
-/

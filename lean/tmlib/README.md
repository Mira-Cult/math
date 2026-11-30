# `tmlib` — Standalone Lean 4 Turing Machine & Observer Library

`tmlib` is a lightweight, zero-Mathlib Lean `v4.33.1` library unifying two-way binary Turing machine semantics, beeping and stream observer conventions, stuttering refinements, and verified `.tm` / `events.tsv` parsers across Mira formalization projects.

Because `tmlib` depends only on `Init` and `Std` bundled with Lean `v4.33.1`, adding it to any downstream Lake project compiles the entire package from source in **~5–10 seconds** without pulling heavy external dependencies, while mixing cleanly into projects that also require `mathlib`.

---

## Package Targets & Module Architecture

`lakefile.toml` exports two `[[lean_lib]]` targets (`defaultTargets = ["TMLib", "Shared"]`):

### 1. `Shared` — 100% Drop-In `Shared.Beeping` Compatibility
Provides exact drop-in module paths and signatures for existing `Mira-Cult/math` and `Mira-Cult/math-wip` developments:
- `Shared.Beeping.Events`: Total deterministic `EventSystem Config`, `run`, `BeepAt`, `EventuallySilent`, `FiniteEventTimes`, `eventuallySilent_iff_finiteEventTimes`, and shift invariance `eventuallySilent_iff_shift`.
- `Shared.Beeping.Machines`: Total binary two-way Turing machines (`Move`, `Row`, `Table`, `Machine`, `Config`, `Flags`) with static transition-flag masks (`withFlags`, `singleMarked`, `exiting`, `entering`, `exitingStates`, `enteringStates`) and blank-tape finite support (`Machine.run_finite_support`).
- `Shared.Beeping.Refinement`: Positive-segment stuttering refinement (`EventRefinement`, `SegmentSimulation`, `refl`, `trans`, `eventuallySilent_iff`, `infinitelyManyBeeps_iff`).
- `Shared.Beeping.RefinementEventCount`: Preservation of `HasBeep` and `AtMostOneBeep` (`hasBeep_iff`, `atMostOneBeep_iff`).
- `Shared.Beeping.RefinementIntervals`: Interval event preservation (`HasEvent`, `UniqueEvents`, `interval_event_iff`, `interval_unique_iff`).

### 2. `TMLib` — Unified Modern Umbrella (`import TMLib`)
- `TMLib.Beeping`: Re-exports `Shared.Beeping` and adds cumulative counting (`beepCount`), unbounded-count characterization (`BeepsInfinitelyManyTimes`), and complete asymptotic equivalences across observer conventions.
- `TMLib.Halting`: Standard partial / halting two-way binary Turing machines (`Dir`, `Trans`, `Machine`, `Config`, `initConfig`, `step`, `run`, `Halts`, `Nonhalting`, `BeepAt`, `EnteringBeepAt`, `MarkedBeepAt`, `RowBeepAt`, `beepCount`, `markedBeepCount`), decidable totality (`IsTotalMachine`), and a lossless step-for-step isomorphism (`toShared` / `ofShared`) with `Shared.Beeping.Machines.Machine`.
- `TMLib.Stream`: Multi-symbol and bitstream transition emitters (`WordEventSystem`, `emittedPrefix` / `prefixWord`, `TransitionLabels`, `BitLabels`, `machineWordSystem`, `SameOutput`, `WordRefinement`, `WordSegmentSimulation`, `ImplementationCertificate`).
- `TMLib.Parse`: Pure-Lean parsers (`parseTM`, `parseCompactTM`, `parseBB`, `parseRowTM`, `parseEventsTSV`), decidable well-formedness predicates (`ParsedTM.WellFormed`, `ParsedTM.WellFormedTotal`, `EventsWellFormed`), and verified compilation (`toHaltingMachine`, `toSharedMachine`, `toShared_toHaltingMachine_eq`).

---

## Observer Conventions & Proved Equivalences

Transition number `t : Nat` executes out of configuration `run t` and produces configuration `run (t + 1)`. Initial occupancy at `t = 0` before any transition is **not** a transition event.

| Convention | Definition at step `t` | Primary API |
| :--- | :--- | :--- |
| **Single-marked row** | `(run t).state = B ∧ (run t).tape (run t).head = sym` | `Machine.singleMarked B sym`, `Halting.MarkedBeepAt M B sym t` |
| **State-exit (`exiting`)** | `(run t).state = B` (transition `t` leaves `B`) | `Machine.exiting B`, `Halting.BeepAt M B t` |
| **State-entry (`entering`)** | `(run (t + 1)).state = B` (transition `t` lands in `B`) | `Machine.entering B`, `Halting.EnteringBeepAt M B t` |
| **Halting (`Halts`)** | `∃ t, (Halting.run M t).state = none` (`---` or `1RH`/`1RZ`) | `Halting.Halts M`, `Halting.Nonhalting M` |
| **Ordered stream (`Option α`)** | Transition `t` appends `(labels.at q read).toList` to `emittedPrefix` | `Stream.WordEventSystem`, `Stream.machineWordSystem` |

### Key Proved Equivalence Theorems

1. **Quasihalting / Infinite-Beeping Characterizations (`TMLib.Beeping`)**:
   For any `M : EventSystem Config`,
   ```lean
   M.BeepsInfinitelyOften
     ↔ M.BeepsInfinitelyManyTimes   -- ∀ n, ∃ t, n < M.beepCount t
     ↔ ¬ M.EventuallySilent         -- ¬ (∃ T, ∀ t ≥ T, ¬ M.BeepAt t)
     ↔ ¬ M.FiniteEventTimes         -- ¬ (∃ times : List Nat, ∀ t, M.BeepAt t → t ∈ times)
   ```
   (`beepsInfinitelyOften_iff_beepsInfinitelyManyTimes`, `beepsInfinitelyOften_iff_not_eventuallySilent`, `beepsInfinitelyOften_iff_not_finiteEventTimes`, `eventuallySilent_iff_bounded_beepCount`).

2. **State-Entry vs. State-Exit vs. Single-Marked Pigeonhole (`TMLib.Beeping`)**:
   Because `(M.entering B).system.BeepAt t ↔ (M.exiting B).system.BeepAt (t + 1)` (`entering_beepAt_iff_exiting_succ`), entry and exit differ at most at `t = 0`:
   ```lean
   (M.entering B).system.BeepsInfinitelyOften
     ↔ (M.exiting B).system.BeepsInfinitelyOften
     ↔ ¬ (∃ times : List Nat, ∀ t, (M.system.run t).state = B → t ∈ times)
     ↔ (M.singleMarked B false).system.BeepsInfinitelyOften ∨
       (M.singleMarked B true).system.BeepsInfinitelyOften
   ```
   (`entering_beepsInfinitelyOften_iff_exiting`, `entering_beepsInfinitelyOften_iff_infiniteStateVisits`, `exiting_beepsInfinitelyOften_iff_singleMarked_or`).

3. **Partial/Halting ↔ Total Beeping Machine Bridge (`TMLib.Halting`)**:
   `IsTotalMachine M` is decidable (`inferInstance`) and yields a strict roundtrip bijection (`toShared_ofShared`, `ofShared_toShared`) preserving configurations (`run_eq_toShared`) and exact step-by-step event traces and cumulative counts:
   - `beepAt_iff_toShared_exiting` / `beepCount_eq_toShared_exiting`
   - `enteringBeepAt_iff_toShared_entering` / `enteringBeepCount_eq_toShared_entering`
   - `markedBeepAt_iff_toShared_singleMarked` / `markedBeepCount_eq_toShared_singleMarked`
   - `rowBeepAt_iff_toShared` / `rowBeepCount_eq_toShared`

4. **Ordered Stream Determinism & Scalar Activity Bridge (`TMLib.Stream`)**:
   - `WordEventSystem.emitsAtPosition_unique`: At most one symbol can ever be emitted at stream index `k`.
   - `WordEventSystem.completeOutput_iff_beepsInfinitelyOften`: Under `AtMostOnePerStep` (satisfied automatically by `machineWordSystem_atMostOnePerStep`), infinite stream emission (`CompleteOutput`) is equivalent to `toEventSystem.BeepsInfinitelyOften`.

---

## Using `tmlib` in Problem Packages

Ensure `lean-toolchain` is set to `leanprover/lean4:v4.33.1`, then add a relative `path` dependency on `lean/tmlib` in `lakefile.toml` (for example from `problems/<id>-<slug>/code/<pkg>/lakefile.toml`):

```toml
[[require]]
name = "tmlib"
path = "../../../../lean/tmlib"
```

### Recommended Imports by Project

- **`p-equals-np-285` & `np-equals-conp`**:
  Drop-in replacement for local `Shared/Beeping/*` copies (`import Shared` or `import TMLib.Beeping`), providing `Machine.singleMarked`, `Machine.exiting`, `EventRefinement`, and `exiting_beepsInfinitelyOften_iff_singleMarked_or`.
- **`pa-soundness-236` (`M236` / ω-automata & `pa-fair-inplace-852`)**:
  `import TMLib.Stream` (and `import Shared.Beeping.Machines`) for `WordEventSystem`, `BitLabels`, `machineWordSystem`, `emittedPrefix` / `prefixWord`, `PhysicalBits`, `WordSegmentSimulation`, and `ImplementationCertificate`.
- **`collatz`**:
  `import TMLib.Halting` and `import TMLib.Parse` for standard Busy Beaver (`parseBB` on `1RB0LA_...` strings) and partial/total `Halting.Machine` execution and `toShared` bridging.
- **`beeper-pa-lean-engine`, `Mira-Cult/math`, & `Mira-Cult/math-wip`**:
  `import TMLib` for end-to-end `.tm` (`entry=...` + `q w0d0n0 w1d1n1`) and `events.tsv` (`state\tread\tlabel`) parsing (`parseCompactTM`, `parseEventsTSV`), decidable `WellFormed` / `WellFormedTotal` checks, and `EventRefinement` composition.

---

## Building & Verifying Locally

```bash
lake build
```

## License

Licensed under the Apache License, Version 2.0.

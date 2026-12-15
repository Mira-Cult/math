# Arithmetic clock calibration in Lean

Start with [Calibration.lean](src/Calibration.lean). It imports the complete proof,
states the finite and limit comparisons, and lists the 14 final axiom queries.
The logical inputs are the **literal** sequent checker and formulas below.
No external ordinal library, matrix system or assumption of well-foundedness of
the input relation is required.

## Replay

Use the official Lean **4.36.0** release and Python 3.9+ with its standard
library. The [toolchain file](lean-toolchain) gives the Elan pin. With this
toolchain already installed, run in this directory:

```sh
./check.sh
```

If Lean is not on `PATH`, set `LEAN_BIN` to the absolute path of its
`bin/lean`. No Lake project or downloads are needed. The checker verifies
[sources.sha256](sources.sha256) in import order, copies the sources to a fresh
directory, and builds there with `--trust=0 -DwarningAsError=true -j1
-DElab.async=false -s262144`. It checks the ordered `#print axioms` results,
allowing only `propext`, `Classical.choice` and `Quot.sound`. Success reports
**552 modules and 505 probes**, including repeated queries. The probes are
not a count of theorems. Run `./check.sh --verify-only` for the hash and import
checks alone, or `./check.sh --out-dir /absolute/new-directory` to retain
the clean build and use it as `LEAN_PATH` for `import Calibration`. See also the
[independent kernel check](INDEPENDENT.md) for the exact exported closure.

## What is compared

* [Z3Source.lean](src/Z3Source.lean) defines finite classical proofs `Pf`
  and `infer`. Despite the module name, `Ctx.empty k` is a **static** ceiling
  of `k` sorts: numbers, sets of numbers, sets of those sets, and so on.
  The finite-union system accepts one finite proof at some finite ceiling.
  It has no extra inference rule quantifying over ceilings.
* For a binary primitive-recursive expression `p`, the required end sequent
  is exactly `⟨[], [Bridge.WO (Formula.formula p)]⟩`. The
  [sentence](src/ApertureBridge.lean) uses a set coding a total, single-valued
  sequence. The [formula](src/ApertureFormula.lean) represents the edge
  `test p y x = 1`, with the new value first.
  [Levels.Present](src/ApertureHeightSup.lean) separately requires binary
  outputs, irreflexivity, transitivity and total comparability on **all** of
  ℕ. These order laws are not inferred from the proof of the sentence.
* [Tree.Below](src/ApertureRank.lean), written `≼`, compares ranks by matching
  each child on the left to a sufficiently high child on the right.
  [Same](src/ApertureOrder.lean) is comparison in both directions;
  `Earlier t u` means `¬ u ≼ t`. These are not tree identities. The
  [descent tree](src/ApertureDescent.lean) reads up to and including the
  first failed edge. Its upper and lower comparisons account for that edge.
* [Graded.cap](src/ApertureGradedRank.lean) is the tree of the
  [clock](src/ApertureGraded.lean) at grade `g` and width `d`.
  `full = true` keeps every physical transition; `false` keeps clock
  prompts. On a compiled program, the corresponding visible observation
  retains only queries. Define `L_k` by taking the rank supremum over
  widths at grade `k − 2`. No monotonicity in this raw width is assumed.

## Theorem map

Names below are relative to `Aperture`.

1. **Proof to budget.** [Tier.Source.derive](src/ApertureTierArithmetic.lean)
   interprets a checked derivation. [Target.budget?](src/ApertureTierProofBudget.lean)
   (in `Tier.Source`) checks the requested sentence and computes a launch
   grade and width before play. `Target.delivered` gives terminal traces
   with the same answers in order: if edge `m` is the first failure, the
   reader consumes exactly `m+2` answers. `Target.wellFounded` needs no order
   laws. [Static.gradeLimit](src/ApertureTierZeroGrade.lean) bounds the
   actual grade by `k − 2`, including grade zero at `k = 2`. This is the
   budget of this translation, not a minimum over equivalent proofs.
2. **Finite ceilings.** `Calibration.finite` gives the same upper bounds
   for `L_k`, all the presented orders, all their visible reader trees, and
   all fixed-width history orders, for each `k ≥ 2`.
   [Levels.Zero.sameMeasure](src/ApertureBasalResult.lean) spells this out
   at two sorts. The [two observation modes](src/ApertureBasalEnvelope.lean)
   have equal suprema, not necessarily identical individual ranks.
3. **One rooted order.** `Calibration.rooted` says that the sentence for
   `Graded.Wide.program g`, covering all widths at grade `g`, has a proof
   at ceiling `n` exactly when `g+3 ≤ n`. This differs from the
   [fixed-width orders](src/ApertureBasalComparison.lean), each available
   at `g+2`. [Levels.Zero.strictGrowth](src/ApertureGlassSeparation.lean)
   gives strict growth between consecutive finite levels.
4. **One rootless limit order.** `Calibration.omegaLimit` uses the single
   expression [Graded.Wide.rootless](src/ApertureWideOmega.lean).
   Its [blocks](src/ApertureOmegaOrder.lean) are ordered by index `r`,
   with the rooted order of grade `r+1` inside block `r` and no final
   element added. Its rank equals both the [union supremum](src/ApertureHeightHorizon.lean)
   and the two-launch clock rank. No finite ceiling proves its literal
   sentence. The [first m+1 blocks](src/ApertureOmegaFront.lean) have
   exact ceiling `m+4`. A second presentation, [Graded.Wide.literal](src/ApertureWideLiteral.lean),
   deletes just the empty history from the full clock's Kleene–Brouwer
   order; [exactLiteral and escapes](src/ApertureWideRawRank.lean) give the
   rank and exclusion for this presentation too.
5. **Intervals.** `PositivePort.Interval.allFiniteRanks` in
   [Calibration.lean](src/Calibration.lean) gives precisely the ranks
   `[ω, L_k)` for every `k ≥ 2`, using
   [initialStock](src/AperturePortSpectrum.lean) and the grade-zero-inclusive
   comparison. [unionRanks](src/AperturePortCertificates.lean) gives
   `[ω, sup_k L_k)`. The lower endpoint comes from using all of ℕ.
   The companion positive-certificate statements in that file use
   `k ≥ 3` and the finite union. These are pointwise existence statements,
   not procedures for choosing a proof from an abstract rank.

The comparisons are external Lean theorems about the specified checker.
They do not identify the hierarchy with a different presentation by
definition, prove an internal reflection principle, or calibrate one-sort PA.

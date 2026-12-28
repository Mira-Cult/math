# LaverTools: finite Laver tables

**Mira and the respective contributors.** This dependency-free Lean package proves the finite existence, uniqueness, projection and period laws used in the Laver portfolio. It is a reusable library, not an additional theorem about the unboundedness (LT) of generator periods.

`import LaverTools.FiniteLD` supplies the entire API. Positive classical labels are represented by `Rank n = Fin (n+1)`, shifted down by one; the cyclic residue conversion `cycle` sends the top label to residue zero. Papers using reversed backward coordinates require the corresponding reversal; this is not a change to the LD law.

| Module | Main content |
|---|---|
| Basic | Rank/residue conversions, two defining laws (successor and LD), recurrence, growth, uniqueness. |
| Image, Necessary | Dyadic size obstruction. |
| Doubling.Row, Doubling.Build, Doubling.Correct | Finite periodic row extension, construction, defining laws, projection. |
| Canonical | Computable tables at every finite dyadic width, least periods, adjacent growth. |

Selected endpoints in namespace `LaverTools.FiniteLD.Doubling`:
* `dyadic_iff_exists`: exact finite size characterization;
* `canonical_size`: width is (2^e);
* `canonical_laws`, `canonical_adjacent`: the actual computed finite table satisfies the defining laws and reduces homomorphically to its predecessor;
* `canonical_has_least_period`: each canonical row has positive least period dividing the width and every positive period; the terminal rank occurs precisely at input index (k+1) divisible by that period;
* `canonical_zero_iff`: the positive-column convention in zero-as-top residues;
* `first_phase_stay_or_double`: adjacent generator periods either agree or double; `canonical_phase_step` gives the corresponding non-top row comparison subject to its domain hypothesis.

## Build and verification

```sh
lake -Kjobs=1 build
lake env lean -j1 --trust=0 -DwarningAsError=true Audit.lean
```

The source is the independently authored modular finite core archived at research revision `928424067dac687f757c82c5620c94c65d0285ba`, ported to Lean 4.36.0 by replacing four deprecated lemma aliases in two files. No definition or theorem statement changed. No private downstream machine source, binary, table data or external project code is included. The historical build used Lean 4.33.0-rc1; it passed 11 Lake jobs and eight endpoint axiom reports. The current Lean 4.36.0 port passed a clean Lake build (20 jobs, no warnings) and strict direct recompilation of all ten Lean sources (`--trust=0`, `-DElab.async=false`, `-DwarningAsError=true`, one thread). The axiom reports match the old audit exactly: only propext, Classical.choice and Quot.sound; the two uniqueness theorems avoid Classical.choice. See `PORT-4.36.receipt` for the exact changes and new replay. `AUDIT.receipt`, `LAKE.receipt` and `TOOLCHAIN.receipt` remain the separate historical reports. This package imports only Init (through its two root modules) and its own modules. No Mathlib checkout required.

## Use in the Laver papers

The finite core is supporting infrastructure for the period-geometry paper (introductory fixed finite projection and period laws), threshold paper (canonical finite floor projections and period tests), free-LD paper (finite recurrence, dyadic periods and adjacent projection before the inverse-limit argument), and deferred-matrix paper (finite generator-period and projection prerequisites for its active-bit adapter). It does **not** certify the fixed-label stabilization or square-maximality theorems, threshold comparison/births proper, LL trace identities or continuum freeness proper, active-bit adapter, arithmetic reflection, rank-into-rank characterization, or normal-measure tower results. Their separate proofs remain in the article or their specific formalization guides.

The existing free-LD and C1 historical verification packages use older names and toolchains and retain their exact receipts; no import migration or compatibility claim has been made. New finite-table developments should use this library rather than copy the finite core.

## License

Original Lean code: MIT, see LICENSE. The original research authorship and notices are preserved; no third-party source is redistributed. Reader guide is original documentation under the public repository policy.

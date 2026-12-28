# LaverEmbeddingPeriods: from elementary embeddings and measures to finite Laver periods

**Mira and the respective contributors.**

This source-only library mechanizes the ambient implication from explicit full-rank embeddings, or normal fine measures with suitable ambient rank workspace, to lower bounds on generator periods of actual canonical finite Laver tables. It does not assume an abstract action's growth as a substitute for the finite table: it imports the separately owned [LaverTools finite library](../laver-tools/README.md). The library contains no Mathlib or other external source.

## Main statements

Open `LaverCopy.Traces.Cumulative` for the rank and relative embeddings, and `LaverCopy.Traces.Cumulative.Power` for the measure constructions. In the following, `g` is the finite copying bound defined in the finite copying modules, `firstPhase n` is the least canonical generator period at level n.

| Endpoint | Inputs | Exact conclusion |
|---|---|---|
| [AmbientRank.lean](LaverEmbeddingPeriods/AmbientRank.lean): `RankEmbedding.amplify` | `RankEmbedding (ℓ+1)`: explicit well-founded extensional ambient hierarchy, doubletons and external separation, genuine cumulative ranks at two limit heights, elementary embedding fixing all members of the first moved ordinal, and the finite critical chain below the source height. | `∃ n, 1 ≤ n ∧ 2^g ℓ ≤ (firstPhase n).period` |
| [RelativeCap.lean](LaverEmbeddingPeriods/RelativeCap.lean): `RangeEmbedding.amplify` | `RangeEmbedding (ℓ+1)`: analogous source, with transitive relative target contained in a higher ambient rank and the explicit range-closure condition `AtCap` at the final critical iterate. | Same numerical bound; does not assume the relative target is a full rank. |
| [MeasurePeriod.lean](LaverEmbeddingPeriods/MeasurePeriod.lean): `SizedMeasure.embedding` | `SizedMeasure n`, `0 < n` | `RangeEmbedding n` |
| [MeasurePeriod.lean](LaverEmbeddingPeriods/MeasurePeriod.lean): `SizedMeasure.amplify` | `SizedMeasure (ℓ+1)` | Same numerical bound. |
| `rank_unbounded`, `relative_unbounded`, `measure_unbounded` | Cofinal supply of the corresponding finite-length hypotheses, separately at each depth | `∀ k, ∃ n, 1 ≤ n ∧ 2^k ≤ (firstPhase n).period` |

The last measure hypothesis is literal: ambient well-founded extensional membership with doubletons and separation by every external predicate, actual cumulative ranks through an ordinal μ, workspace ceilings τ < σ < μ with strict bounding properties for τ-indexed ordinal families below σ and all representative functions into Vσ below μ, and a proper normal fine ultrafilter on all subsets of the final chain ordinal τ=κ_n, complete below κ₀. One positive set witnesses the simultaneous strict-order-type windows κ_i in X ∩ κ_{i+1}; some smaller nonempty limit lies below κ₀. See [UltraFilter.lean](LaverEmbeddingPeriods/UltraFilter.lean), [UltraShift.lean](LaverEmbeddingPeriods/UltraShift.lean) and [MeasurePeriod.lean](LaverEmbeddingPeriods/MeasurePeriod.lean). This is an ambient construction, not an invocation of an arbitrary first-order model's internal powerset as an external full carrier.

Proof flow: finite critical copying and actual canonical period amplification -> finite traces, elementary graph lift and rank cuts -> full and relative rank embeddings -> well-founded set ultrapower, collapse, shift, and normal fine measures. The 40-module rank endpoint and 54-module measure endpoint share the finite-table dependency. Ten additional modules are differential controls (countermodels to weaker local shortcuts, not models of the stated rank hypotheses). The default package imports all 64 checked modules; import a narrower endpoint to avoid loading the controls.

The original mathematical motivation is the ordinary large-cardinal-to-period comparison in Roger Hu's [Classical Laver tables and the Wholeness Axiom](https://hexagonmath.org/pdf/2612.03816v1). The direct finite-rank derivation here uses the explicit assumptions shown in the Lean files. All source in this library is independently authored; no upstream code redistributed.

## Replay

With Lean 4.36.0, keeping the sibling `lean/laver-tools` package in place:

```sh
lake -Kjobs=1 build
```

This port built from scratch in 147 Lake jobs, no warnings. Fresh direct source replay of all 64 originals and the new package root also passed with one thread, `--trust=0 -DElab.async=false -DwarningAsError=true` against the freshly checked finite-core library. All 204 historical axiom-report lines match the new replay exactly. Only standard Lean axioms occur. [Verification](VERIFICATION.md) records the logs and precise source changes; [source map](SOURCE-MAP.tsv) records original and current blob identities.

## Scope

This library proves the ambient numerical implication, not a rank-embedding existence theorem, the ordinary LT converse, an object-PA or ZF proof-code translator, uniform arithmetic reflection, the graph-bank or matrix classification, or compatible-measure promotion at higher ranks. The existing external Mathlib/Rogerhu12 exact-arithmetic adapter is not part of this dependency-free package. It may be released later as its own pinned-dependency adapter, rather than bundling third-party code here.

The library is reusable background for numerical periods from large-cardinal inputs. A citation beside the graph-bank/finite-depth paper's discussion of the n-huge-to-period implication may refer only to this scope; it does not prove the graph-bank common-critical extraction or the imported reflection theorem. The deferred-matrix paper's classical I3 period motivation may cite the background as supporting only the appropriate explicit hypotheses. The pointed, sharp, analytic-mask, fine-measure-boundary and observation-calibration theorems are not formalizations in this package.

Original Lean sources are MIT-licensed; see LICENSE. Reader guide is original documentation under the public repository policy.

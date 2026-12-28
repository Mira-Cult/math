# Verification of the Lean 4.36.0 port

Original source research revision `928424067dac687f757c82c5620c94c65d0285ba`. Historical strict replay: rank endpoint 54 modules and 47 receipts including 7 finite-core modules; measure endpoint 71 modules and 64 receipts including the same finite core. The present package includes the 64 actual original modules in those closures and one new library root. The exact source package has only the local LaverTools dependency; no external Mathlib or Rogerhu12 source.

Every original file was retrieved at its exact Git blob hash, then recomputed locally from its actual bytes before transformation. The new source differs only in 61 qualified local import headers (original bare modules -> LaverEmbeddingPeriods) and 26 deprecated `if_pos/if_neg/dif_pos/dif_neg` aliases in ten modules, replaced by the corresponding `ite_eq_left/ite_eq_right/dite_eq_left/dite_eq_right` names. No declaration statement changed. The original theorem namespaces are preserved. See SOURCE-MAP.tsv. All 204 historical axiom lines were compared exact line-by-line to the new direct receipts, and matched.

Compiler: Lean 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 (Release). Dependency: LaverTools port in the sibling package, staged at 446d96011c36a9c04675ac4dbc9a729bf85d7098.

## Clean verification

* Initial qualified-import port passed Lake with 26 deprecation warnings.
* After alias cleanup, direct source replay in a fresh output directory: all 64 original modules and package root PASS, one thread, zero trust, synchronous elaboration, warnings as errors; freshly checked seven-module finite dependency.
* Subsequent clean Lake build: 147 jobs, successful, zero warnings.
* New 204 axiom reports exactly match historical per-module receipts. Every reported dependency is standard. No source axiom, sorry or admit declarations introduced.

## Exact axiom reports

```text
AmbientRank
'LaverCopy.Traces.Cumulative.from_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.RankEmbedding.amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.rank_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
BoundedGraphPeriod
'LaverCopy.Traces.Tower.origin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.bounded_graph_period' depends on axioms: [propext, Classical.choice, Quot.sound]
CanonicalCopy
'LaverCopy.Canonical.actionLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Canonical.proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Canonical.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Canonical.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Canonical.million' depends on axioms: [propext, Classical.choice, Quot.sound]
Checklist
'LaverCopy.Traces.checklist_covers' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.tarski_vaught' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.union_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
CriticalOrbit
'LaverCopy.Traces.Cumulative.climb' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.proper' does not depend on any axioms
'LaverCopy.Traces.Cumulative.all_tall' depends on axioms: [propext, Quot.sound]
CriticalRegular
'LaverCopy.Traces.Cumulative.TallIn.initial' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.TallIn.lift' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.TallIn.lower' does not depend on any axioms
'LaverCopy.Traces.Cumulative.bounded_map' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.TallIn.countable' depends on axioms: [propext, Classical.choice, Quot.sound]
CriticalTop
'LaverCopy.Traces.Cumulative.critical_domain' does not depend on any axioms
'LaverCopy.Traces.Cumulative.live_image' does not depend on any axioms
'LaverCopy.Traces.Cumulative.Live.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.ShortRun.unique' depends on axioms: [Quot.sound]
'LaverCopy.Traces.Cumulative.ShortRun.injective' does not depend on any axioms
CutEscape
'LaverCopy.Traces.Tower.chain_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.chain_step' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Tower.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Tower.covers' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Tower.escapingCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
CutsControls
'LaverCopy.Traces.Controls.missing_residency' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Controls.finite_not_global' depends on axioms: [propext, Quot.sound]
CutsPeriod
'LaverCopy.Traces.elementary_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.cuts_period' depends on axioms: [propext, Classical.choice, Quot.sound]
DiscreteImage
'LaverCopy.Traces.image_chain' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.image_below' depends on axioms: [propext, Quot.sound]
FiniteCopy
'LaverCopy.rankAction' depends on axioms: [propext]
'LaverCopy.Laws.amplifier' depends on axioms: [propext, Quot.sound]
'LaverCopy.Laws.arbitrary' depends on axioms: [propext, Quot.sound]
'LaverCopy.traceIndex' depends on axioms: [propext, Quot.sound]
'LaverCopy.rankedAmplifier' depends on axioms: [propext, Quot.sound]
'LaverCopy.baseG' does not depend on any axioms
'LaverCopy.depthFive' depends on axioms: [propext]
FreshRange
'LaverCopy.Traces.Cumulative.absent_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.AtCap.shorter' depends on axioms: [propext, Classical.choice, Quot.sound]
GeometricPeriod
'LaverCopy.Traces.represented' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.geometric_period' depends on axioms: [propext, Classical.choice, Quot.sound]
HeightBound
'LaverCopy.Traces.Cumulative.first_screen' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.screen_image' depends on axioms: [propext, Quot.sound]
InverseRange
'LaverCopy.Traces.Cumulative.inverse_total' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.inverse_unbounded' does not depend on any axioms
'LaverCopy.Traces.Cumulative.carry_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.fill_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.rehouse' depends on axioms: [propext, Classical.choice, Quot.sound]
LayerRank
'LaverCopy.Traces.rank_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Tower.act' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.real_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.real_id' depends on axioms: [propext]
LeastRun
'LaverCopy.Traces.finite_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.build_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Run.unique' depends on axioms: [Quot.sound]
'LaverCopy.Traces.Run.exhausts' does not depend on any axioms
LevelBounds
'LaverCopy.Traces.Cumulative.start_bound' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.LevelBound.lift' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.own_graph' depends on axioms: [propext]
LevelControl
'LaverCopy.Traces.LevelDiagram.top_row_needed' depends on axioms: [propext]
LevelDiagram
'LaverCopy.Traces.LevelDiagram.names_code' depends on axioms: [propext]
'LaverCopy.Traces.LevelDiagram.agree' depends on axioms: [propext]
'LaverCopy.Traces.LevelDiagram.mono' depends on axioms: [propext]
'LaverCopy.Traces.LevelDiagram.diagram' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.LevelDiagram.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
LevelMotion
'LaverCopy.Traces.Cumulative.small_set' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Cumulative.make_id' depends on axioms: [Quot.sound]
'LaverCopy.Traces.Cumulative.Ranks.image' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.pointwise' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
LiftGraph
'LaverCopy.SetImage.scope_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.SetImage.Elementary.lift_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.SetImage.Elementary.lift_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.SetImage.Elementary.lift_whole' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.SetImage.Elementary.transitive' does not depend on any axioms
LiftSupply
'LaverCopy.Traces.Real.from_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.real_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
MeasureControl
'LaverCopy.Traces.Cumulative.Power.delta_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.delta_reject' does not depend on any axioms
'LaverCopy.Traces.Cumulative.Power.Measure.no_atom' depends on axioms: [propext, Classical.choice, Quot.sound]
MeasurePeriod
'LaverCopy.Traces.Cumulative.Power.SizedMeasure.embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.SizedMeasure.amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.measure_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
OrbitClosure
'LaverCopy.Trace.firstHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.Hit.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
OrdImage
'LaverCopy.SetImage.Elementary.rise' depends on axioms: [propext, Classical.choice, Quot.sound]
RankCut
'LaverCopy.Traces.Cumulative.Ranks.tower' does not depend on any axioms
'LaverCopy.Traces.Cumulative.Ranks.ord_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.names_all' does not depend on any axioms
'LaverCopy.Traces.Cumulative.Ranks.step' does not depend on any axioms
RankTowerPeriod
'LaverCopy.Traces.rank_tower_period' depends on axioms: [propext, Classical.choice, Quot.sound]
RelCert
'LaverCopy.Traces.Binary.Derives.sound' depends on axioms: [propext]
'LaverCopy.Traces.Binary.complete' depends on axioms: [propext]
RelControls
'LaverCopy.Traces.Binary.Controls.diagonal_needed' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Controls.descent_needed' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Controls.leaf_works' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Controls.closure_needed' does not depend on any axioms
RelJudge
'LaverCopy.Traces.Binary.Ambient.judge_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.send_judge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.receive_judge' depends on axioms: [propext, Classical.choice, Quot.sound]
RelNodes
'LaverCopy.Traces.Binary.Ambient.child_code' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Ambient.base_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Binary.Ambient.op_code' depends on axioms: [propext]
RelReflect
'LaverCopy.Traces.Binary.high' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.low' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.reflecting' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.supplying' depends on axioms: [propext, Classical.choice, Quot.sound]
RelScope
'LaverCopy.Traces.Binary.Controls.slots' does not depend on any axioms
'LaverCopy.Traces.Binary.Controls.sizes' does not depend on any axioms
RelSyntax
'LaverCopy.Traces.Binary.commutes' depends on axioms: [propext]
'LaverCopy.Traces.Binary.paired_target' depends on axioms: [propext]
'LaverCopy.Traces.Binary.paired_source' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Commutes.pair_map' depends on axioms: [propext]
RelTuple
'LaverCopy.Traces.Binary.Pack.map' depends on axioms: [propext]
'LaverCopy.Traces.Binary.Pack.get' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.compare_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.compile_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Binary.Commutes.elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
RelValid
'LaverCopy.Traces.Binary.Ambient.local_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Binary.Ambient.valid_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Binary.Ambient.derives_code' depends on axioms: [propext, Quot.sound]
RelativeCap
'LaverCopy.Traces.Cumulative.from_ranges' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.RangeEmbedding.amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.relative_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
RelativeLevels
'LaverCopy.Traces.Cumulative.relative_level' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.transported_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.fixed_pointwise' depends on axioms: [propext]
RelativeOrbit
'LaverCopy.Traces.Cumulative.moving' does not depend on any axioms
'LaverCopy.Traces.Cumulative.relative_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
RelativePieces
'LaverCopy.Traces.Cumulative.relative_piece' depends on axioms: [propext]
SequenceProjection
'LaverCopy.Traces.Cumulative.projection_code' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.projects_high' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.SequenceClosed.ranges' does not depend on any axioms
'LaverCopy.Traces.Cumulative.from_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.inverse_requires_injection' does not depend on any axioms
SetImage
'LaverCopy.SetImage.Elementary.discard' depends on axioms: [propext]
'LaverCopy.SetImage.Elementary.graph_eq' depends on axioms: [propext]
'LaverCopy.SetImage.Elementary.trace' depends on axioms: [propext]
'LaverCopy.SetImage.Elementary.diag' depends on axioms: [propext]
'LaverCopy.SetImage.Elementary.plain_trace' depends on axioms: [propext]
SharpEdges
'LaverCopy.Traces.Cumulative.Enumerates.bad_shortcut' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.strict_bound_needed' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.no_identity_in_ordinal' does not depend on any axioms
SmallWitness
'LaverCopy.Traces.small_code' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Real.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Layers.reflect' depends on axioms: [propext, Quot.sound]
SquareGraph
'LaverCopy.Traces.Cumulative.graph_code' depends on axioms: [propext]
'LaverCopy.Traces.Cumulative.resident_piece' depends on axioms: [propext]
SupplierControls
'LaverCopy.Traces.Controls.restricted_parameters' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Controls.finite_step' depends on axioms: [propext]
'LaverCopy.Traces.Controls.rogue_limit' depends on axioms: [propext]
'LaverCopy.Traces.Controls.stale_shift' depends on axioms: [propext]
'LaverCopy.Traces.Controls.no_countable_bound' depends on axioms: [propext]
TarskiCut
'LaverCopy.Traces.union_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.union_ranks' does not depend on any axioms
'LaverCopy.Traces.Run.limit' does not depend on any axioms
'LaverCopy.Traces.Run.gives_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.cuts_from_collection' depends on axioms: [propext, Classical.choice, Quot.sound]
TraceCarrier
'LaverCopy.Traces.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.left_distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.foundation' depends on axioms: [propext, Classical.choice, Quot.sound]
TraceControls
'LaverCopy.Trace.Controls.exact_possible' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.Controls.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.Controls.negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.Controls.no_rescue' depends on axioms: [propext, Classical.choice, Quot.sound]
TraceCritical
'LaverCopy.Traces.Tower.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Tower.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Tower.total_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
TraceEnd
'LaverCopy.Trace.finiteTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Trace.g_jump' depends on axioms: [propext, Quot.sound]
'LaverCopy.Trace.recoverPeriod' depends on axioms: [propext, Classical.choice, Quot.sound]
TraceGlue
'LaverCopy.Traces.Layers.product' depends on axioms: [propext, Quot.sound]
'LaverCopy.Traces.Layers.ld' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Layers.right_identity' depends on axioms: [propext, Quot.sound]
UltraCollapse
'LaverCopy.Traces.Cumulative.Power.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.Reading.laws' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraCritical
'LaverCopy.Traces.Cumulative.Power.Measure.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.Measure.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraFilter
'LaverCopy.Traces.Cumulative.Power.Measure.press' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.Measure.countable' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.Ultra.all_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraFoundation
'LaverCopy.Traces.Cumulative.Power.well' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.lower_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraRanges
'LaverCopy.Traces.Cumulative.Power.Dominates.room' depends on axioms: [Classical.choice]
'LaverCopy.Traces.Cumulative.Power.Measure.ranges' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraSemantics
'LaverCopy.Traces.Cumulative.Power.QuotientLaw.los' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Cumulative.Power.QuotientLaw.elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
UltraShift
'LaverCopy.Traces.Cumulative.Power.rigid' does not depend on any axioms
'LaverCopy.Traces.Cumulative.Power.Measure.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
UniformBound
'LaverCopy.Traces.uniform_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.ambient_bound' does not depend on any axioms
'LaverCopy.Traces.uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.Layers.collection' depends on axioms: [propext, Classical.choice, Quot.sound]
UpperTail
'LaverCopy.Traces.upper_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.AtHeight.period' depends on axioms: [propext, Classical.choice, Quot.sound]
'LaverCopy.Traces.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

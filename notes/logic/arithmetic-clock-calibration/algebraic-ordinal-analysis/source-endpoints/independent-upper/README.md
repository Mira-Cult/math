# Independent finite-sort upper bound: literal Stock well-foundedness proof existence

**Current source:** the checked present-day modules referenced below have moved to the [shared algebraic ordinal-analysis library](../../../../../../lean/algebraic-ordinal-analysis/README.md). Historical replay receipts and older source excerpts retain their original scope.

The short same-grade upper proof of the algebraic ordinal analysis is now
formalized in the original finite-order Stock calculus for a fully specified
raw finite-kind typed grammar. It proves an actual accepted Stock derivation
exists, not merely ambient Lean termination of a program. The proof
reuses the original numerical syntax, receipt rules and Stock Henkin
adequacy, not the previously calibrated paid-history rank cut.

## Exact endpoints

All names below are in `NativeLongAsk.FinitePlan.Numeric`.

| Theorem | Scope |
|---|---|
| [hRootStock](../../../../../../lean/algebraic-ordinal-analysis/NativeHRootStock.lean) | Every fixed closed `HTyped k` root (k ≥ 2), including higher finite-kind type abstraction/application and conversion, has a literal Stock proof of well-foundedness at exactly level k for the canonical marker comparison. |
| [hRootTraceStock](../../../../../../lean/algebraic-ordinal-analysis/NativeInitialTrace.lean) | Same conclusion after any fixed finite accepted canonical numerical source receipt trace. |
| [historicalRootStock](../../../../../../lean/algebraic-ordinal-analysis/NativeHistoricalCodec.lean) | Same conclusion for the extracted exact historical binary-tree codec and literal `markerNative` PR comparison at the final term of the trace. |
| [rawHistoricalRootStock](../../../../../../lean/algebraic-ordinal-analysis/NativeRawForwardBridge.lean) | Raw forward-typing certificate in the explicit grade-restricted grammar, literal closedness and an actual accepted finite initial receipt trace yield the historical numerical Stock well-foundedness formula. |
| [fRootStock](../../../../../../lean/algebraic-ordinal-analysis/NativeFRootStock.lean), [stressFStock](../../../../../../lean/algebraic-ordinal-analysis/NativeFStress.lean) | All fixed closed System F + ask roots in the star-only fragment; actual unbounded-depth canary queries n and then runs n fresh queries, using Church iteration. |

In particular the fourth result states, for each k ≥ 2, native raw term t,
raw type a and fixed quiet term q, the following (implicit namespace
qualifications omitted):

```lean
(hk : 2 ≤ k)
(ht : RawTypedFwd k (fun _ => 0) [] t a)
(hscope : tmScoped 0 0 t)
(htrace : LiteralSourceTrace (HistoricalCodec.tCode t)
                           (HistoricalCodec.tCode q)) :
∃ p : Pf, infer (Ctx.empty k) p =
  some ⟨[], [WO (formula
    (beforeCodePR HistoricalCodec.markerNative (HistoricalCodec.tCode q))) ]⟩
```

The numerical guard, syntax checks, and comparator are concrete PR terms.
The finite trace is a literal checked receipt premise, not a normalization
or well-foundedness assertion. The proof does not require a semantic
termination hypothesis or a standard model of arithmetic. It proves
existence of a source derivation via Stock Henkin completeness; it is not
an executable generator of serialized proof bytes.

## Proof organization

- [Internal KB extraction](../../../../../../lean/algebraic-ordinal-analysis/MarkerInternalKB.lean), [pruning projection](../../../../../../lean/algebraic-ordinal-analysis/NativeCanonicalPruning.lean),
  and [receipt tasks](../../../../../../lean/algebraic-ordinal-analysis/NativeReceiptTasks.lean): in an arbitrary Henkin
  model, a descending marker graph yields an internal canonical source
  pruning relation. Actual accepted macro and source receipt worklists
  satisfy all 45 guarded source-rule cases, including nonstandard
  receipt lengths. Every projected edge is canonical by the actual
  literal syntax flag parser; no legal path has been dropped.
- [Canonical constructors](../../../../../../lean/algebraic-ordinal-analysis/NativeCanonicalConstructors.lean),
  [type shift](../../../../../../lean/algebraic-ordinal-analysis/NativeTyShift.lean), [term shift](../../../../../../lean/algebraic-ordinal-analysis/NativeTmShift.lean),
  [type substitution](../../../../../../lean/algebraic-ordinal-analysis/NativeTySub.lean), [term substitution](../../../../../../lean/algebraic-ordinal-analysis/NativeTmSub.lean)
  and [term-type substitution](../../../../../../lean/algebraic-ordinal-analysis/NativeTmTySub.lean): totality, exact
  rule inversion, closedness and capture avoidance on canonical internal
  codes. [Instantiated term substitution](../../../../../../lean/algebraic-ordinal-analysis/NativeInstantiatedTermSub.lean)
  gives the syntax-environment equations for fixed host syntax with
  arbitrary internal closed environments.
- [Formula compiler](../../../../../../lean/algebraic-ordinal-analysis/NativeFormulaCompiler.lean),
  [canonical arrow](../../../../../../lean/algebraic-ordinal-analysis/NativeCanonicalArrow.lean),
  [canonical polymorphism](../../../../../../lean/algebraic-ordinal-analysis/NativeCanonicalPoly.lean),
  [Church adequacy](../../../../../../lean/algebraic-ordinal-analysis/NativeChurchAdequacy.lean): source-formula witnesses,
  candidate application and specialization, all internal Church numerals
  including nonstandard values, and the actual query rule.
- [Kind graphs](../../../../../../lean/algebraic-ordinal-analysis/NativeKindGraphs.lean), [graph comprehension](../../../../../../lean/algebraic-ordinal-analysis/NativeKindGraphBuild.lean),
  [type meaning](../../../../../../lean/algebraic-ordinal-analysis/NativeHTypeMeaning.lean), [conversion](../../../../../../lean/algebraic-ordinal-analysis/NativeHTypeConversion.lean),
  and [fundamental lemma](../../../../../../lean/algebraic-ordinal-analysis/NativeHFundamental.lean): kind K_n uses source
  sort n+1, admitted exactly when n+1<k. Higher candidate graphs have
  definable validity, unique fibers and extensionality. The derivation
  induction is on the actual finite typed grammar.
- [Raw long types](../../../../../../lean/algebraic-ordinal-analysis/NativeRawLongBridge.lean) and
  [raw forward typing](../../../../../../lean/algebraic-ordinal-analysis/NativeRawForwardBridge.lean): exact annotation
  and erasure, uniqueness of admitted annotation, lifting every public
  raw TyStep and its finite closure to HConv, and the full raw term
  constructor induction.

For each fixed root this is a direct same-sort proof, independent of the
old calibrated graph-rank upper. The proof and the ordinal calibration
are distinct theorems; the latter also uses the source compiler's cofinal
coverage.

## Independence audit

The [declaration traversal](../../../../../../lean/algebraic-ordinal-analysis/NativeUpperDependencyAudit.lean) inspected the types
and available proof/definition values, including opaque values, of all
reachable declarations in the checked environment. Its [receipt](UPPER-DEPENDENCY-AUDIT.log)
records 6,064 reachable declarations from `hRootStock` and 6,240 from
`rawHistoricalRootStock`; no missing references or unexpectedly unavailable
theorem/definition/opaque bodies. Neither reaches names matching the
historical `exactPlayRankCut`, `exactNativeAlgebraRankCut`, or paid-history
calibration. Those named historical declarations are not imported; the
positive control checks a simple theorem-value dependency. This audit is
about specific declaration dependencies, not about sharing no definitions
or source infrastructure.

## Historical scope and verification

The old description of a grade-g source root consists of a raw term,
`TypedFwd [] [] term CN` and `LongTerm g [] term`, with k=g+2. The
new explicit `RawTypedFwd` and `RawLongTy` predicates capture the described
finite-kind ladder $K_0=*$, $K_{n+1}=K_n\to *$, including the actual
raw type-beta step and binder-context checks. The grade admission
n+1<k is n≤g. The checked annotation adapter covers every constructor of
these explicit raw predicates, including type-level application and
forward conversion. The exact historical `TypedFwd`, `LongTerm` and
`GradedRoot` declaration bodies were not recovered, so no kernel-checked
implication from those unavailable declarations is claimed. For a
historical root, its closedness and finite accepted initial receipt
trace must be available as explicit syntactic data or recovered from
the corresponding historical source theorems. The numerical codec and
quiet guard are recovered and checked exactly.

All principal endpoints and their owner modules were strictly replayed
with Lean 4.36.0 (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
in the original-source model environment. The axiom reports are standard
only (`propext`, `Classical.choice`, `Quot.sound`).
[All-grade fundamental proof receipt](FUNDAMENTAL-H-REPLAY.log) ·
[Historical numerical comparator and raw adapter replay](HISTORICAL-BRIDGE-REPLAY.log) ·
[Grade-zero and stress receipt](FUNDAMENTAL-F-REPLAY.log).

The 80 proof-owner files and additional dependency audit source in this directory total approximately 548 kB of source. Their older dependency cone
uses original Stock Henkin adequacy, the original finite-order diagram
library and the shared exact PRA recoder model. The source excerpts are
not a standalone public Lake package: the historical providers named
in the imports must be supplied to replay the proof. No new kernel
verification of the unrecovered historical declarations or executable
proof-byte compiler is implied.

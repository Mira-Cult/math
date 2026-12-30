# Algebraic ordinal analysis of finite-order arithmetic

[Paper and mathematical guide](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md) · [Capability matrix](../ordinal-analysis-adapters/README.md)

This is the shared entry point for binary-tree Laver-algebra chart geometry, the independent typed-root upper bound, and direct intrinsic contradiction descent in object PRA. The selected import closure comprises 2,238 Lean modules across 16 reusable packages. The earlier geometric source bundle has moved into these libraries; it is not another Lake dependency.

## Use the library

Use Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. In a separate local Lake project:

```toml
[[require]]
name = "algebraic_ordinal_analysis"
path = "/path/to/math/lean/algebraic-ordinal-analysis"
```

Import individual modules to use specific theorems, or import `AlgebraicOrdinalAnalysis` for the full 54-root audit surface.

| Result | Source |
|---|---|
| Independent same-grade typed-root Stock proof existence | [NativeHRootStock](NativeHRootStock.lean), `NativeLongAsk.FinitePlan.Numeric.hRootStock` |
| Actual admitted raw typing and finite accepted trace | [NativeRawForwardBridge](NativeRawForwardBridge.lean), `NativeLongAsk.FinitePlan.Numeric.rawHistoricalRootStock` |
| Original Stock contradiction yields literal object-PRA descent | [GraphMarkerOriginalDirect](GraphMarkerOriginalDirect.lean), `Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent` |
| Intrinsic algebra, class products and order geometry | [AlgebraicProofArtifact](AlgebraicProofArtifact.lean) |
| Upper dependency audit | [NativeUpperDependencyAudit](NativeUpperDependencyAudit.lean) |

The same-grade proof-existence theorem uses the current explicit finite-kind grammar, not an unasserted adapter for older historical typing declarations. It is proof existence, not a serialization algorithm. The paper's exact rank calibration and the precise Lean endpoints are distinct from a sharp implementation cost bound.

## Verification

For a clean memory-bounded source replay, from this directory run:

```sh
python3 replay/replay.py /path/to/empty-output-directory
```

This validates source digests against actual library paths, fresh-compiles the selected import closure with warnings as errors, then imports all 54 roots together. Set `LEAN` to the pinned Lean executable if needed. The defaults are three workers, 2,100 MB per worker, with an isolated 5,000 MB retry for memory failures; adjust `STOCK_JOBS` and `STOCK_MEM` for available memory. The validated proof closure took about 69 minutes on its verification machine.

The [source replay receipt](replay/release-replay-receipt.json) records the original fresh replay and exact reverse-closure recheck after retiring four duplicates. The [package path import receipt](replay/package-replay-receipt.json) records a combined import using those checked objects. The [integration receipt](replay/integrated-tree.json) records the exact matching source bytes at their public owners. These are source replay and import checks, not a full Lake native IR/C build. An independent Lake client depending only on this package checked all three endpoints via the actual public package paths, both directly and through the umbrella; see the [consumer receipt](replay/public-consumer-receipt.json) and [example](replay/consumer.lean). This used the exact previously replayed objects, not an additional clean Lake native build.

The second, entirely fresh cold replay of the actual published source passed all 2,238 modules (zero reused modules) and all 54 roots. The separate fresh downstream client checked six direct and umbrella endpoint imports. See the [fresh source receipt](replay/fresh-public-replay-receipt.json), [fresh client receipt](replay/clean-public-consumer-receipt.json), [source audit](replay/fresh-public-source-audit.log), and [client audit](replay/clean-public-consumer-audit.log). No full Lake native IR/C build is claimed.

Original Lean sources and replay utilities are [MIT licensed](../../LICENSES/MIT.txt); original writing is CC BY 4.0.

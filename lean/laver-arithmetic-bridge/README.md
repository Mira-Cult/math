# Laver algebras and finite-order arithmetic

This library contains the substantive bridge between the intrinsic [Laver algebra](../laver-algebras/README.md), the typed query calculus, and arithmetic: finite-kind reducibility, literal numerical marker comparison, original-source adaptation, and object-PRA descent.

The intrinsic algebra does not import this package. The [ordinal-analysis adapter](../ordinal-analysis-adapters/laver-436/README.md) is only a small client of the bridge and neutral interfaces.

## Use

Lean 4.36.0 (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):

```toml
[[require]]
name = "laver_arithmetic_bridge"
path = "/path/to/math/lean/laver-arithmetic-bridge"
```

Import `LaverArithmeticBridge` for the joint audit surface; the legacy umbrella module `AlgebraicOrdinalAnalysis` remains a compatibility import within this package. The previous directory is no longer a Lake package.

| Result | Source |
|---|---|
| Independent same-grade typed-root Stock proof existence | [NativeHRootStock](NativeHRootStock.lean), `NativeLongAsk.FinitePlan.Numeric.hRootStock` |
| Actual admitted raw typing and finite accepted trace | [NativeRawForwardBridge](NativeRawForwardBridge.lean), `NativeLongAsk.FinitePlan.Numeric.rawHistoricalRootStock` |
| Original Stock contradiction yields literal object-PRA descent | [GraphMarkerOriginalDirect](GraphMarkerOriginalDirect.lean), `Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent` |
| Intrinsic algebra and order geometry | [laver-algebras](../laver-algebras/README.md) |
| Upper dependency audit | [NativeUpperDependencyAudit](NativeUpperDependencyAudit.lean) |

The same-grade proof-existence theorem concerns the explicit finite-kind grammar, not a historical missing raw typing declaration. It proves existence of object proofs, not a serialization algorithm. See the [paper](../../notes/logic/arithmetic-clock-calibration/algebraic-ordinal-analysis/README.md) for the mathematical calibration and precise scope.

## Verification

```sh
python3 replay/replay.py /path/to/empty-output-directory
```

The replay uses a source digest manifest, a complete acyclic ownership map and strict direct source compilation. Set `LEAN` to the pinned Lean executable if needed. It then imports the complete audit root set together. This is separate from Lake native-code compilation.

The [prior exact release and receipts](https://github.com/Mira-Cult/math/tree/1eba6afdc7d988e81af37f7101b65445771abd83/lean/algebraic-ordinal-analysis/replay) are immutable, including the checked 2,238-module source closure before reorganization. The updated manifest contains the extracted generic trees and query receipts, package entry points, and thin capability adapter. The post-refactor [fresh replay receipt](replay/fresh-layout-replay-receipt.json) verifies **2,252 of 2,252** source modules across 21 packages from zero reused objects, all 61 combined audit roots, 4,522 nonempty and 54 axiom-free module axiom reports (only standard Lean axioms), and 53 full-name rechecks. See the [strict replay log](replay/fresh-layout-replay.log) and [combined audit](replay/fresh-layout-combined-audit.log). A fresh package-path client requiring only the Laver ordinal-analysis adapter separately passed all [seven checks](replay/clean-laver-consumer-audit.log) using the freshly compiled objects and a clean `LEAN_PATH`; [consumer receipt](replay/clean-laver-consumer-receipt.json). This is source-only replay and client import verification, not a claim of complete native compilation through Lake.

Original Lean source and replay utilities are MIT licensed under the [repository policy](../../LICENSE.md).

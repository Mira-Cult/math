# Scoped ordinal-analysis transfer adapters

This optional adapter package exposes the non-aggregate part of the
scoped capability suite on the actual published mathematical systems.
Each instance fixes its admitted family, notation or presentation,
measurement, realization and named base. A capability witnessed in one
scope is not automatically a witness in a different scope.

```lean
import OrdinalAnalysisAdaptersTransfer436
```

The qualified modules preserve the original proof declarations while
avoiding flat module-name collisions. The caller-selected Stock editor
implementation is provided by the canonical editor package
`OrdinalAnalysisAdaptersEditor436.StockEdits`; its transport scope is
in `OrdinalAnalysisAdaptersTransfer436.EditsScopes`. The aggregate-only
scopes live in the separate `transfer-aggregate-436` package, so the
core dependency manifest does not include any aggregate package.

For actual scope names and lookup examples use the repository's
scoped capability guide. These are specific mathematical witnesses,
not universal per-theory checkmarks. Run `lake build` with Lean 4.36.0.

The two additional policy leaves are StockDriverActual (the
actual selected contradiction driver) and GraphReplayPolicy (the
actual interactive replay; all legal replies retained, some private
choices excluded). Their named Provides witnesses preserve exactly
those scopes.

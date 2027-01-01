# Aggregate extension of the scoped transfer adapters

```lean
import OrdinalAnalysisAdaptersTransferAggregate436
```

This imports the core qualified transfer suite and the three optional
scope modules that need the aggregate-clock and related libraries:
`CeilingsScopes`, `DecisionsScopes`, and `JustificationScopes`.
The core transfer package does not depend on the aggregate packages.

Run `lake build` with Lean 4.36.0. The witnesses retain the exact
scope and admission parameters of their individual contracts.

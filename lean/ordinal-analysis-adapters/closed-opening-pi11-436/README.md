# Fixed-cut closed-opening board (Π¹₁-CA₀)

The adapter uses the existing `Capability.Justification.ObjectWF`
contract for the original all-legal board order with exact numerical
padding, not a selected strategy or a proof-listed substitute.

```lean
import OrdinalAnalysisAdaptersClosedOpeningPi11436
open OrdinalAnalysisAdaptersClosedOpeningPi11436

#check fixedCutObjectWF
#check fixedCutDerives
#check fixedCutBaseProof
#check fixedCutProvides
```

For external natural numbers `n` (level) and `d` (width),
`historyOrder n d` is the actual order `K n d`; `historyBefore` ties
its comparison to the original primitive recursive comparator.
`fixedCutDerives n d` is a literal derivation in the Π¹₁-CA₀ Hilbert
calculus, and `fixedCutBaseProof n d` supplies an accepted certificate
for the closed well-ordering sentence. Its standard semantic meaning
is proved separately by `fixedCutMeaning`.

Use the explicit dictionary directly, or enable the scoped instance
with `open scoped OrdinalAnalysisAdaptersClosedOpeningPi11436`.
The profile fixes the exact level, width, order, and named base.

The metatheorem applies separately at every fixed external level and
width. It is not a single object-theoretic proof quantified over all
levels, a uniform primitive-recursive proof-data compiler, or an exact
per-level rank equality.

Run `lake build` with Lean 4.36.0.

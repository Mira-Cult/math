# Historical bare Stock checker to raw clock-native collapse

Optional specialization for the *original* numerical proof checker,
distinct from the current canonical checker in
[finite-order-collapsing-arithmetic](../finite-order-collapsing-arithmetic/).
It depends on the existing original source ingress package rather than
copying its 29-rule verification.

- [Reindex](FiniteOrderCollapsingOriginal/Reindex.lean): transport a
  literal arbitrary-model checker ingress into the raw collapse formula.
- [Original](FiniteOrderCollapsingOriginal/Original.lean):
  `originalClockCollapse`, literal empty-context object-PRA derivation
  of raw legality and strict descent, with the actual historical
  `StockSponsorOriginalRawProof.provesPR` and exact
  `one DescentReview.Raw.run01 StockSponsor.PRA.Recode.inputPR` launch.
  `launchExact` states this code identity.

The older ingress is an optional heavyweight dependency. No historical
calculus source is duplicated, and the ordinary raw-collapse package
does not have to import this dependency.

Lean 4.36.0, `lake build`.

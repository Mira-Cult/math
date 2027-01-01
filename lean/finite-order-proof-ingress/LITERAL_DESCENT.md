# Exact literal contradiction reduction

Import `FiniteOrderProofIngress.ContradictionDescent`.
This module gives the literal object-PRA formulas of the graded-clock
contradiction reduction; its proofs use the existing native proof/body
compiler and the actual 29-rule original-source ingress, not a source
proof enumeration or a new target order.

* `StockSponsor.PRA.Recode.literalContradictionDescent` proves
  `contradictionMatrix` in `Derives plain []`. The two free variables are
  the *original* raw Stock proof code and the numerical stage. The
  antecedent is exactly `StockSponsorOriginalRawProof.provesPR` and the
  conjunction is legality via `Wide.literalValid` and strict descent via
  `Wide.literal`.
* `literalMarkExact` identifies the very same primitive-recursive mark
  with `wide01(stage,inputPR proof)` in every PRA model. `literalChainSeat`
  exposes its exact grade, width and chronological history. `literalLocation`
  proves that the headers equal the computed `gradePR` and the width fixed
  by the launch, not bounds or independently supplied certificates.
* `literalExtension` proves `extensionMatrix`, with free variables proof,
  stage and earlier digit index. Both marks are legal, the two chronological
  history lengths are exactly the stage and its successor, every previous
  digit is preserved, and dropping the old length from the next history
  leaves the literal singleton of the actual next emitted digit. These
  facts hold in arbitrary PRA models, including nonstandard stages.
* `nativeLiteralContradiction g` and `nativeLiteralExtension g` prove the
  analogous exact conjunction and length/prefix/single-digit extension for
  the *separate* fixed-grade native source checker and `Bare_g`. The local
  comparator receives the packed width/history pair; its unchanged
  recognizer takes the successor of that pair, precisely as in `barePath`.
  No equivalence of the original and native source checkers is asserted.

The archived `StockSponsorPRARecodeFinal.lean` and companion
`StockSponsorPRARecodeImage.lean` and `StockSponsorPRARecodeLocation.lean`
provide a separate proof via the old certified wallet mark and a reserve
on malformed input. This module proves the stated direct `wide01` result
without depending on the historical paid-order reserve construction.
The final formula is the direct one displayed in the graded-clock article.

The complete build uses Lean 4.36.0, strict warnings-as-errors; all seven
exported audit endpoints report only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

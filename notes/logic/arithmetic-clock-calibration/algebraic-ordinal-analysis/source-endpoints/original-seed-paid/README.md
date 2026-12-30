# Original proof descent in the calibrated paid algebra

**Current source:** the checked present-day modules referenced below have moved to the [shared algebraic ordinal-analysis library](../../../../../../lean/algebraic-ordinal-analysis/README.md). Historical replay receipts and older source excerpts retain their original scope.

This directory complements the intrinsic marker-address formalization.
The two orders measure different positions. The intrinsic visible chart
compares same-chart class addresses, where one macro may contain many
private reductions. The calibrated paid comparison also admits the compressed
old numerical graph history. An original contradiction proof produces
a primitive-recursive sequence in that latter order.

## Source endpoints and replay scope

- [NativeOldSeatBridge.lean](NativeOldSeatBridge.lean): reproduces the
  exact historical `sourceGraphSeatPR` and `oldGraphDescentFormula`,
  proves equality in every PRA model of the native `wide01` chain
  and that seat (`exactSeat`), and obtains an actual
  `Derives plain []` object proof for the native bare 0=1 checker
  (`nativeDescent`). The reusable `oldGraphDescentFromIngress`
  accepts precisely the source-specific ingress statement already
  established by the original Stock recoder. A fresh strict Lean 4.36.0
  replay of this file passed against compiled shared-library
  dependencies, with no warnings or errors and four standard-only
  axiom reports.
- [NativeOldSeatActual.lean](NativeOldSeatActual.lean): small exact
  historical wrapper giving the original bare Stock instantiation
  `oldDescent` and `globalDescent`. The two historical endpoint
  imports have not been rebuilt together in this public artifact.
  This is a source-audited proof composition, not a freshly checked
  standalone module. Neither this file nor the checked bridge is
  part of the standalone geometry package.

The checked bridge imports `OriginalSeedRecoder.Arithmetic.PRANative`,
`OriginalSeedRecoder.Transport.NativeComplete` and
`PRALogic.Completeness`. The first two are shared recoder dependency
roots used by the replay. The historical wrapper imports
`NativeAbortGlobalInterface` and `StockSponsorPRARecodeImage`; these
are historical names, not a claim that their complete module closures
are distributed with this source excerpt.

## Exact proof map

1. Original recoder: `StockSponsor.PRA.Recode.nativeAccept` verifies
   the original bare Stock contradiction checker into
   `DescentReview.Q.uniformFor falseSeq`. Its `inputPR` contains
   the grade computed from the source level and the original proof
   number. `launchPR = one DescentReview.Raw.run01 inputPR`.
2. Original source trajectory: `StockSponsor.PRA.Recode.chain` is
   `two DescentReview.Raw.wide01 (.proj 1) (one inputPR (.proj 0))`;
   `graphStep` gives strict Wide.literal descent under original
   acceptance and `chainSeat` identifies its exact seat.
   The original recoder's `imageEq` also identifies the accepted
   tagged trajectory with this chain.
3. Algebraic source seat: `sourceGraphSeatPR launch =
   two allGrades (.proj 1) (one launch (.proj 0))`.
   Both expressions give, in every PRA model,
   `seat(F(G(launch(p))), F(launch(p)),
   History.word reverseDigits (launch(p)) n)`.
   The two seat constructors are identically `pairN g (consN d w)`.
   Hence the graph descent proves exactly `oldGraphDescentFormula
   provesPR launchPR`.
4. Guard: historical `graphAdmissionFromDescent` derives admission from
   descent using quantifier-free induction in the invalid natural-order
   initial block. `siblingAtZeroFromGraph` supplies the zero sibling
   via the exact all-replies law of the old kernel. There is no semantic
   well-foundedness assumption.
5. Paid trajectory: `oldFairIndexPR(i)=2*(triangle(i)+i)+1`;
   `oldAbortGuardTraceLive` proves its guarded compressed steps.
   `abortContradictionMarkPR reverseDigits sourceAbortGradePR first
   launchPR` is the fixed literal PR mark function of proof and stage.
6. Calibration: [NativeAbortGlobalInterface](../NativeAbortGlobalInterface.lean)
   states `globalCalibration` and `globalCalibrationWithDescent`.
   Its latter premise is exactly the object derivation from step 3.
   Its target uses the actual raw+compressed comparator
   `actualGlobalCode = abortGuardTaggedWideOrderPR
   (abortRawProgram oldAbortGuardActivePR oldAbortGuardNextPR) abortSeedCode`.
   It is not a history order chosen after seeing a contradiction.

The mathematical original-source guard obligation is thereby discharged.
Fresh reconstruction of the historical endpoint import closure remains a
separate artifact task. The result does not claim that the intrinsic
quiet-query chart decreases at private microsteps, or that verification
of an explicit normalization receipt implies PR generation of that
receipt. For the broader context and original recoder see the
[operational source-reader guide](../../../operational-ordinal-analysis/README.md).

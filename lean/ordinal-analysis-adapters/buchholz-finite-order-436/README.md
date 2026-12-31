# Ordinary full-index Buchholz: literal finite-order proof

This optional adapter binds the literal all-natural-number PR presentation of the generalized ordinary Buchholz terms (indices 0,1,…,ω) to the original Stock Z₂ proof checker. The underlying interpretation and order are in `buchholz-mathlib-436`; generic visible ν-fixedpoint preservation is in `finite-order-analysis`. The strict ordinal bound uses the independently verified native reader theorem in `laver-ordinal-mathlib`.

- `FullObjectWO.omegaIndexStock` constructs proof existence for the actual represented well-order formula, using completeness in arbitrary original Henkin models, with all nonstandard-code laws checked.
- `FullCalibration.exactPresentType` and `fullBenchmark_lt_Z2` identify the actual PR presentation with the ordinary full-index ordinal and bound it strictly below the Z₂ norm.
- `FullCapability.fullObjectWF` supplies the theory-neutral actual-base/actual-formula/actual-order proof contract; `fullMeaning` directly proves equivalence using standard formula semantics. This is proof existence, not a primitive-recursive proof printer.

The exported declarations are in namespace `ClassicalBuchholz.FullObject`. All statements refer to the same literal padded comparison. No second proof calculus is introduced.

## Generalized Buchholz source-visible preservation
The source-independent raw rules and PR index transformers are provided by `buchholz-mathlib-436`.
The actual generalized ν-fixed-point preservation is bound to a literal input PR comparator and PR mask interpreted in every named Henkin arithmetic model. The internal "TagLaws" cover trichotomy, transitivity, irreflexivity, top 0, admitted suffix and source-visible absence of descending sets, not external standard-model truth.
- The arbitrary-model comparison/generator/exposure equations preserve the fixed numerical raw syntax. The literal legality checker guards every node with its actual admitted tag mask.
- GeneralHenkinFrame.principalWF uses the actual generalized Henkin fixed-point theorem; GeneralWordWF.allWordWF transfers via exact flatten/unflatten.
- GeneralPadModel.paddedRelation and paddedNoBad separate an initial rejected numeric block from the admitted subset. paddedLaws verifies every internal tag-order premise.
- GeneralCollapseModel.collapseOrdered proves every restricted raw order law and no bad visible set for actual collapsedValid/RawCmp, including top 0. GeneralCollapseStock.collapseFromOrdered transports the same-source certificate to the next literal PR pair. collapseStock extracts a literal accepted original Stock proof for WO(collapsedCmp) in the **same** named order of arithmetic. This is a proof-existence result, not a uniform primitive-recursive proof printer.
- GeneralSeedModel and GeneralPrependOrder discharge the actual omega-seed and top-normalized prepend obligations in arbitrary named Henkin models. GeneralIterationStock.iterateStock and Z2iterateStock then prove the literal generated stage WO formula for every external finite iteration, in the original named sort, including Z₂. No new axioms or assumed output well-foundedness are introduced.
- GeneralIterationCapability.literalStageMeaning and literalStageObjectWF expose the actual stage formula/order/source-proof contracts using the existing Z₂ named base.

- `GeneralCalibration.acceptedType_lt_Z2` binds an actual accepted PR `Present 2` to the strict calibrated ordinal bound.

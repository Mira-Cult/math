# Direct clock bound for arbitrary native typed readers

Import `NativeReaderClockCalibration`. The namespace
`NativeQuery.NativeReaderClock` contains an independent direct upper proof
for the actual raw reader grammar, not just proof-compiler outputs.

The input is the original `RawTypedFwd (g+2) (fun _=>0) [] t a`
typing predicate. `RawDerivation` retains exactly these rule constructors
as finite derivation data. Its `checked` theorem proves the original
predicate and `derivationExists` recovers existence of this data from it.
`RawDerivation.normalize` is direct executable structural recursion;
`RawDerivation.width` is its static width calculation.

The type normalizer is the transparent `normalizeType`: neutral positive
variables use the actual `Tier.Alias.long`, positive type applications
use the actual hereditary `Tier.inst`, and universal bodies get an
unthunked closed ordinary-N dummy argument. Syntactic weakening,
substitution and forward type-conversion invariance are proved in
`NormalizerLaws` from arbitrary-model semantics and the intrinsic
`Aperture.Tier.Faithful` syntax-separation model. All three normalization
laws are discharged unconditionally. No proof search or ordinal comparison
occurs in constructing the normalized annotation derivation.

`NormalizedReader` translates the native type abstraction to a dummy
lambda: native gen must suspend its possibly effectful body. The actual
draw value has the unthunked N type, and is repacked to the thunked native
CN type using a grade-zero specialization. `PureShapeDialogue` reifies
the existing addressed closure machine, including its exact numerical
iteration and reply constructors; `ThunkShapeSimulation` relates native
selected beta, type-beta and reply steps to the thunked expression.
`DialogueInversion.nativeAccessible` obtains actual native step
accessibility directly from the target dialogue by taking transitive
closure and inverse image. It does not invoke a source receipt-order
well-foundedness proof.

`NativeReaderClockRank` proves that actual native quiet-state rank is
bounded by the selected target dialogue and thus by the corresponding
all-legal physical cap. `NativeReaderClockCalibration` exposes:

* `rawDerivationClockBound`: for actual finite data d, an actual
  initial quiet-state q with
  `sourceOrdinalRank source q ≤ rank (Graded.cap g d.width true)`;
* `everyRawTypedClockBound`: the same conclusion for every independently
  raw typed root, with finite derivation and width existence;
* `everyRawTypedNormStrictViaClock`: strict rank below the same
  `gradeNorm (g+2)`.

No arithmetic source derivation or proof of the reader's numerical
history order is a hypothesis of these theorems. The final strict norm
comparison uses the already established strict fixed-width clock bound.
The correspondence counts actual numerical replies; the thunk transport
deliberately inserts private dummy steps, so it does not assert identical
counts of private original native reductions.

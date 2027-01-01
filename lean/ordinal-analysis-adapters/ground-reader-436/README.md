# RCA₀ and WKL₀: bounded readers of arbitrarily large finite tuple rank

This is an optional Lean 4.36 package for the original restricted source checker, with concrete relative primitive-recursive register programs and their chronological query trees. It extends the existing public RCA₀/WKL₀ proof-certificate implementation by using the same checked well-order formula. The tuple comparison and decoding use the original Cantor pairing and original PR syntax.

## Main exact results

Import `OrdinalAnalysisAdaptersGroundReader436`.

| Declaration | Exact scope |
|---|---|
| `Ground.Tuple.Edge.allTupleDerives n` | A literal derivation in the original restricted RCA₀ Hilbert calculus of the exact original well-order formula for the `n+1` coordinate predicate. |
| `Ground.Tuple.Edge.allTupleChecks n` | There is a certificate accepted by both the original RCA₀ and WKL₀ checkers, for every finite dimension. |
| `Ground.Tuple.allCheckedInstall n` | The actual accepted certificate installs the independently defined bounded reader with exact ordinal query rank ω^(n+1), in either theory. |
| `Ground.Tuple.actualInstalledCofinal` | Every ordinal strictly below ω^ω is exceeded by the rank of such a proof-checked installed bounded reader. |
| `Ground.Tuple.calibrated` | The entire indexed bounded tuple-reader family has exact rank supremum ω^ω. |
| `Ground.Tuple.tupleCompiler wkl` | Executable checked compiler for the exact accepted tuple-production grammar, taking the original predicate AST and certificate as input and internally recognizing dimension. |
| `Ground.Tuple.Compiled.readRank` and `Ground.Tuple.compiledCalibration` | Every actual successful output has the certified chronological query-tree rank; the entire successful compiler image has exact supremum ω^ω. |
| `Ground.Tuple.Compiled.scheduledBounds`, `Ground.Tuple.compiledPromptCalibration`, `Ground.Tuple.compiledCountdownCalibration` | The actual installed boards have exactly calibrated fresh-request, scheduled-prompt and full countdown-step suprema ω^ω, including arbitrary finite startup delay at each compiler output. |
| `Ground.Tuple.coveredCompilerCofinal` | The general `Ground.Source.compile` image is cofinal if its independently stated normalization pass covers all accepted source derivations; the certificate-supply premise is now discharged. |

Each tuple has a least decoded row in every hypothetically total descending graph. The literal source proof chooses the first least coordinate with a prenex Σ₁ formula, then continues in the remaining coordinates. The finite Cantor-decoding witnesses are constructed in the original restricted calculus. The actual recursive binary predicate is proved to imply a lexicographic decrease between those exact decoded tuples, by comparison of the first coordinate and recursive use of the actual tail graph. The next graph record then supplies an earlier row, contradicting one of the selected least-coordinate conditions. No proof listing, model-truth-to-derivability shortcut, or externally supplied existence of a tuple proof enters the argument.

The separately reusable `ArithmeticCoding.PRStructuralCode` module provides exact executable binary-tree shape comparison and the actual syntax node count. Tuple recognition checks only the finite range of possible dimensions bounded by that count, using structural equality. It never enumerates proofs or evaluates predicate computations.

The fresh-request rank equals the actual chronological bounded-reader rank. Every installed board additionally has scheduled-prompt and counted countdown-step rank below ω^ω; the full successful compiler image is cofinal for both stronger measurements. The rank is that of the actual chronological bounded reader, not the ordinal height of a replacement host model. For every accepted certificate in this indexed family, the installed register program is the prescribed reader and has exactly the above rank. Certificate existence is kernel-checked; no primitive-recursive generator of proof certificates is asserted.

## Limits of the result

The uniform family is not an arbitrary accepted RCA₀/WKL₀ Hilbert derivation-to-bounded-reader translation. After a source derivation has been translated to the actual small-sequent calculus, `Ground.Small.extract` supplies an explicit bounded register program. Removing the assumption `Ground.Source.Covers` requires a genuinely general source normalization and witness extraction theorem (with the original checker, arithmetic graph representation, and restricted induction), not just a theorem of standard-model soundness. This package keeps that obligation separate from the exact cofinal family.

The reusable direct dependencies `ArithmeticCoding.RegisterCompiler`, `ArithmeticCoding.SmallExtraction`, `L2Logic.ArithmeticCertificates`, `L2Logic.SubsystemCertificates`, and `OrdinalAnalysisMathlib.{FreeScripts,Countdown,CacheService,RegisterSchedule}` have their original package names. The local symbolic PR proofs use the public `PALogic.PRPositiveComposition`, `PALogic.PRStableSubstitution`, `PALogic.PRParameterSafety` and `L2Logic.PRCompilerRenaming`, `L2Logic.PRCompilerShift` modules rather than copying them.

## Replay

From this directory use `lake build` with the pinned Lean 4.36 and local dependency lock. The declarations above have explicit axiom reports in their source modules. This is a separate optional package; importing it does not change the public baseline RCA₀/WKL₀ capability profiles.

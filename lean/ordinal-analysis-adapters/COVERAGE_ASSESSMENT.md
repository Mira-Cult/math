# Coverage assessment (not an installed adapter matrix)

Historical baseline: the later 11 transport-specific contracts are not included in these counts. See the [current matrix](GRANULAR_MATRIX.md) and [transport API](../ordinal-analysis/TRANSPORT.md).

Historical scope: 201 canonical IDs, superseded by the current 219-ID matrix. The assessment counts separately specified witnesses and plausible engineering, not a single aggregate instance. A capability has parameters and no theory intrinsically has a Boolean status independent of those parameters.

See [proved capability obstructions](OBSTRUCTIONS.md) for mathematical incompatibilities with specific requirements. Blank or unassessed entries do not assert impossibility.

## Current status and open-problem convention

The **[current generated matrix](GRANULAR_MATRIX.md)**, not the historical estimates below, is the authoritative record of installed witnesses. The live generated counts appear in the [adapter README](README.md). Its checkmarks carry exact parameters and source locations; a paper mark asserts a matching mathematical result, not that the Lean dictionary is already installed.

Three gaps must be kept distinct:

| Gap | Meaning | Example |
|---|---|---|
| Mathematically proved, further formalization | A paper proof or published classical result is available; the exact Lean contract may still be unfilled. | The finite-order edition's remaining partly checked claims are identified by its [claim index](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/EVIDENCE.md). |
| Separate mathematical objective | A stronger exact requirement is not established by the indicated theorem. It may have a different construction or may need a new proof. | Identification of the full exact α₂ with a previously established named collapsing hierarchy, beyond the verified classical benchmarks, is not obtained merely from cofinality. Nor does cofinality supply a fragment-preserving compiler into the exact lower-theory carrier. |
| Proved obstruction for fixed parameters | A named requirement is mathematically impossible on the stated input class, representation or base. It is not an unfilled engineering checkbox. | Decidable extensional equality of arbitrary whole Orbit values, or the target proving its own exact supremum well-founded: see [proved obstructions](OBSTRUCTIONS.md). |

A blank cell by itself means none of these. It does not say that its theorem is unknown in the literature, that an adapter is impossible, or that a proof-engineering task is research-level. We record specific open objectives or negative theorems instead of labelling all blanks as unsolved. The same theory can have multiple analyses, whose capabilities must not be conflated.

## Profiles and interpretation

- PA: conventional classical epsilon-zero ordinal analysis, PA(P) fresh-predicate induction for fixed well-orders (equivalently use ACA0 for WO via complement of descending range). No interactive reader or higher operator is part of this profile. The arrow-only comparison is an additional structural benchmark, not asserted to be the same as a full ACA0 proof compiler.
- Z2: grade-zero operational order, typed reader/controller, native grade-zero numerical contradiction driver; Zomega: finite-grade uniform union and original bare Stock recoder. Supplementary direct history-to-collapse comparison and independent reader strategy theorem are explicitly nominated only for corresponding capabilities.
- Weak-base arithmetic descent comparison uses PRA throughout. Plain PRA cannot express arbitrary second-order WO. Fixed-cut source-theory proof families and PA(P) alternate induction base are explicitly not PRA proofs. No full cofinal order is asserted provably WO in its target.
- L = directly matching checked Lean source theorem at nominated scope (may need a neutral wrapper); P = completed paper theorem or established mathematics; E = plausible routine encoding/transport/engineering route, not a verified theorem or promise of a short implementation; O = substantive further notation theorem in this particular profile; ? = exact chosen contract unassessed; N = no comparable protocol/presentation; X = incompatible with fixed chosen protocol/metric. Alternative choices can change all these statuses. These are estimates of matching capabilities, not the exact primary matrix checks.

|Profile|L|P|E|L+P|L+P+E|O|?|N|X|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|PA|18|15|97|33|130|0|7|64|0|
|Z2|26|61|66|87|153|7|17|21|3|
|Zomega|30|61|62|91|153|7|17|21|3|

## Evidence anchors

- PA canonical ordinal operations and classical CNF: [Ordinal.lean](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/pa-analysis/PAAnalysis/Ordinal.lean), [OrdinalProps.lean](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/pa-analysis/PAAnalysis/ProofTheory/OrdinalProps.lean); [PA infinitary embedding](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/pa-analysis/PAAnalysis/ProofTheory/PAEmbed.lean), [semantic translation](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/pa-analysis/PAAnalysis/ProofTheory/InfForm.lean), [witness bounds](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/pa-analysis/PAAnalysis/ProofTheory/Bounding.lean). PA object derivability is Prop, not proof bytes. [PA(P) exact fixed-cut spectrum and Cert](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/pa-vector-interval/README.md); [arrow-clock compatibility](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/pa-e0-compat/README.md). Classical Goodstein independence: [Kirby–Paris](https://doi.org/10.1112/blms/14.4.285).
- Arithmetic source syntax/checker [Derivation.lean](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/arithmetic-calculus/ArithmeticCalculus/Derivation.lean), [ArithmeticSource](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/graded-clocks-436/OrdinalAnalysisAdapters436/ArithmeticSource.lean); [audited soundness and exact validity](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/arithmetic-semantics/ArithmeticSemantics/Diagram/Audited.lean#L342), [Henkin completeness](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/arithmetic-semantics/ArithmeticSemantics/Diagram/Model.lean#L341). Validity means all nominated models, not standard truth.
- [Combined paper: scale, typed compiler, fixed-cut internal WO, uniform printer, collapse history order, native reader/editor](PAPER_EVIDENCE.md#finite-order-calibration) (search labels th:scale, prop:read, prop:internal, prop:generator, th:work, prop:local, th:cut; exact d=3H+6). [Actual controller](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/operational-controller/README.md). [Paid script physical port result](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/ordinal-analysis-adapters/paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean). [Independent reading strategy paper](PAPER_EVIDENCE.md#finite-order-calibration).
- Exact native fixed grade descent [NativeComplete.z2Contradiction](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/original-seed-recoder/OriginalSeedRecoder/Transport/NativeComplete.lean#L45), union [omegaContradiction](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/original-seed-recoder/OriginalSeedRecoder/Transport/NativeComplete.lean#L60); [native guide](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/native-descent/README.md). Original bare-checker union [Recode.descent](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41). The source support [levelPR](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/source-proof-transport/SourceProofTransport/Indexed/StockIndexedSourcePRSupportRoot.lean#L157) has floor THREE sorts; [gradeWidth](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-proof-ingress/StockSponsorPRARecodeAccepted.lean#L78) and [nativeAccept](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-proof-ingress/StockSponsorPRARecodeAccepted.lean#L110) use this. Thus the grade-zero theorem is presently exact for native admitted codes, not the original bare-checker restricted to two sorts. A grade-two source support/recoding theorem across PRA models is the missing route; likely proof engineering, not verified. Neither literal object-PRA Derives proposition is a stored proof term.

The 7 O entries concern traditional fundamental sequences and arithmetic operations **on the history notation itself**, rather than on the separate collapsing system. No mathematical impossibility or literature-wide open-problem claim is intended. No claim of extra higher-operator coverage or arbitrary effective embeddings follows from cofinal scalar calibration. The X entries concern finite worst-case cost for all unrestricted replies and the exact history quote not resetting to zero; separately specified cost models can differ.

## Row-by-row assessment


### Derivation

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Derivation.CheckerAccepts|E|L|L|Finite proof checker; PA Hilbert syntax needs executable reification; arithmetic infer and audited exact checking.|
|Derivation.CheckerExact|E|L|L|Finite proof checker; PA Hilbert syntax needs executable reification; arithmetic infer and audited exact checking.|
|Derivation.CheckerHostSound|L|L|L|Soundness in intended/model semantics; audited arithmetic checker and PA soundness.|
|Derivation.CheckerRecognizes|E|L|L|Finite proof checker; PA Hilbert syntax needs executable reification; arithmetic infer and audited exact checking.|
|Derivation.ClosedFormulaMeaning|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.ClosedTranslation|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.DerivationReification|E|E|E|Nominate explicit finite derivation-tree Type; recurse over syntax, not arbitrary host proof objects.|
|Derivation.DerivationSound|L|L|L|Soundness in intended/model semantics; audited arithmetic checker and PA soundness.|
|Derivation.FixedModelSoundness|L|L|L|Soundness in intended/model semantics; audited arithmetic checker and PA soundness.|
|Derivation.FormulaSemanticPreservation|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.FormulaSemanticReflection|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.FragmentConservation|P|?|?|PA/ACA0 arithmetic conservativity; finite-grade inclusion in union is not conservation.|
|Derivation.HostCompleteness|P|L|E|All-model Henkin semantics, never truth in one standard model; union uses finite grade support; fixed grade has audited completeness.|
|Derivation.HostReification|E|E|E|Classical choice from completeness is allowed by this Type contract, but is not a numerical reifier.|
|Derivation.ImplicitObjectCompleteness|P|L|E|All-model Henkin semantics, never truth in one standard model; union uses finite grade support; fixed grade has audited completeness.|
|Derivation.ImplicitObjectSoundness|E|E|E|Literal proof implies host provability through selected correspondence.|
|Derivation.JudgmentSemanticPreservation|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.JudgmentSemanticReflection|E|E|E|Explicit formula translation with standard canonical semantics; bind existing semantic equivalences to selected data.|
|Derivation.LiteralObjectDerivation|E|L|L|PRA numerical descent; PA Gentzen coding engineering; Z2 native grade-zero; Zomega original and native.|
|Derivation.LiteralProof|L|P|P|Single actual PA(P) Cert; paper-generated fixed-width object proof data in arithmetic. Not a materialized PRA descent proof.|
|Derivation.LiteralProofExists|L|P|P|Same nominated fixed cut/source proof family.|
|Derivation.MaterializationComplete|E|E|E|Proof-code search and checker readback, not already a concrete stored PRA proof.|
|Derivation.MaterializationSound|E|E|E|Proof-code search and checker readback, not already a concrete stored PRA proof.|
|Derivation.ObjectProof|L|P|P|Same nominated fixed cut/source proof family.|
|Derivation.ProofExistence|L|P|P|Same nominated fixed cut/source proof family.|
|Derivation.ProofFamily|L|P|P|PA(P) Section.prove; fixed-width arithmetic uniform printer paper.|
|Derivation.ProofTransformation|E|E|E|Actual proof transformation on nominated finite syntax; existential infinitary target alone is insufficient.|
|Derivation.SemanticCompleteness|P|L|E|All-model Henkin semantics, never truth in one standard model; union uses finite grade support; fixed grade has audited completeness.|
|Derivation.SemanticSoundness|L|L|L|Soundness in intended/model semantics; audited arithmetic checker and PA soundness.|
|Derivation.SourceAdmissionExact|E|E|E|Exact chosen source acceptance predicate, not merely membership in a source grammar; checker wrapper on existing infer.|
|Derivation.SyntacticPreservation|L|P|P|PA Prop embedding and guarded translation theorem, at respective chosen judgments; does not give a data producer.|
|Derivation.SyntacticProofTranslation|E|E|E|PA embed has Prop output; literal typed finite proof translation requires separate reification. Stock guarded syntax translation is scoped, not whole-source normalization.|
|Derivation.SyntacticReflection|?|?|?|Reverse derivability across exact chosen translation not implied by soundness.|
|Derivation.UniformProofFamily|L|P|P|PA(P) Section.prove; fixed-width arithmetic uniform printer paper.|

### Justification

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Justification.BaseImplication|N|N|N|PRA cannot directly express WO of arbitrary sets; no separately specified second-order weak-base premise.|
|Justification.BaseProof|?|?|?|Materialized fixed PRA derivation dictionary not verified; source proofs do not count here.|
|Justification.FormulaMeaning|E|E|E|Arithmetic descent formula in ordinary exact PRA syntax: standard code soundness binding.|
|Justification.ImplicationSemantics|E|E|E|Arithmetic descent formula in ordinary exact PRA syntax: standard code soundness binding.|
|Justification.ImplicitRelativeWF|N|N|N|PRA cannot directly express WO of arbitrary sets; no separately specified second-order weak-base premise.|
|Justification.LiteralArithmeticDescent|E|L|L|Classical Gentzen reduction engineering; native Z2 and original/native union actual Derives.|
|Justification.ObjectCheckerSound|E|E|E|Arithmetic descent formula in ordinary exact PRA syntax: standard code soundness binding.|
|Justification.ObjectDilatorPreservation|N|N|N|No dilator profile selected.|
|Justification.ObjectRelativeWF|N|N|N|PRA cannot directly express WO of arbitrary sets; no separately specified second-order weak-base premise.|
|Justification.ObjectWF|N|P|P|Alternate base Z_k fixed-width derivation, not literal PRA. Whole calibrated order cannot be proved WO by source theory.|
|Justification.RelativeWellFoundedness|?|?|?|Host relative WF implication is expressible even if PRA cannot express WO; no independently nominated whole-ceiling premise audited.|

### Notation

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Notation.CofinalEmbedding|E|?|?|Exact cofinal map into separate concrete order, not mere scalar calibration; PA(P) interval sheets provide fixed-cut route.|
|Notation.ComparisonCheckExact|L|E|E|PA checked canonical term comparison; grade/history legality and comparison exact dictionary wiring.|
|Notation.ComparisonPreserved|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.ComparisonReflected|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.FundamentalBelow|E|O|O|CNF below lemma checked but exact full capability dictionary wiring separate.|
|Notation.FundamentalCofinal|E|O|O|Fixed classic CNF cofinality lemma route; exact contract for chosen limit set.|
|Notation.FundamentalIncreasing|E|O|O|Classical CNF strict increase at genuine limits; checked nondecreasing alone not sufficient.|
|Notation.FundamentalSequence|E|O|O|CNF limit sequence dictionary assembled from checked operations and lemmas.|
|Notation.HostEmbeddingExists|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.LegalCheckExact|L|E|E|PA checked canonical term comparison; grade/history legality and comparison exact dictionary wiring.|
|Notation.MapCofinal|E|?|?|Exact cofinal map into separate concrete order, not mere scalar calibration; PA(P) interval sheets provide fixed-cut route.|
|Notation.MapInjective|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.NotationOperation|E|O|O|CNF addition/exponentiation routine correctness; closure of alpha does not supply operations on history codes.|
|Notation.NotationOperationDomain|E|O|O|CNF addition/exponentiation routine correctness; closure of alpha does not supply operations on history codes.|
|Notation.NotationOperationValue|E|O|O|CNF addition/exponentiation routine correctness; closure of alpha does not supply operations on history codes.|
|Notation.OrderComparable|L|E|E|CNF comparison laws checked; exact fixed-grade/union history order wrapper needs binding to chosen legal carrier.|
|Notation.OrderEmbedding|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.OrderIrreflexive|L|E|E|As above.|
|Notation.OrderIsomorphism|E|?|?|Exact cofinal map into separate concrete order, not mere scalar calibration; PA(P) interval sheets provide fixed-cut route.|
|Notation.OrderTransitive|L|E|E|As above.|
|Notation.StrictEmbedding|E|P|P|PA(P) sheet/fixed interval embedding; clock-to-collapse finite history decoration; no arbitrary recursive order embedding guaranteed.|
|Notation.WellFoundedSpec|L|P|P|Actual whole clock history WF externally; fixed-grade/union paper calibration; checked order laws not WF.|

### Reduction

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Reduction.ActualSourceEdit|N|P|P|Actual editor paper; local Lean edits are not promoted to full arbitrary schedule.|
|Reduction.CompiledEntry|E|P|P|Classical Gentzen compilation and source checker; clock static typed compilation theorem.|
|Reduction.CompiledTyping|E|P|P|Classical Gentzen compilation and source checker; clock static typed compilation theorem.|
|Reduction.CompilerExactDomain|E|P|P|Classical Gentzen compilation and source checker; clock static typed compilation theorem.|
|Reduction.CompilerOutputSound|E|P|P|Classical Gentzen compilation and source checker; clock static typed compilation theorem.|
|Reduction.ConsumptionMonotone|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.ContradictionAdmission|E|E|E|Must match specified input checker exactly; native admitted source vs original bare checker floor-three.|
|Reduction.ContradictionCannotFinish|E|P|P|No normal contradiction terminal under invariant is paper proof; native driver nonstopping checked separately.|
|Reduction.DescentLegal|E|L|L|Native grade0/union exact driver; full editor protocol separately scored.|
|Reduction.DescentSpec|E|L|L|Native grade0/union exact driver; full editor protocol separately scored.|
|Reduction.DescentStrict|E|L|L|Native grade0/union exact driver; full editor protocol separately scored.|
|Reduction.DriverInitialization|E|L|L|Native grade0/union exact driver; full editor protocol separately scored.|
|Reduction.DriverProgress|E|L|L|Native grade0/union exact driver; full editor protocol separately scored.|
|Reduction.EditJudgmentPreservation|N|P|P|As above.|
|Reduction.EditScope|N|?|?|Exact all-owed-edit general scope not audited.|
|Reduction.EveryLegalReply|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.EveryOwedEdit|N|?|?|Local/restricted correspondence does not establish complete full-editor protocol.|
|Reduction.FamilyAllStatesWF|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.FamilyIncludesSourceSteps|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.FamilyLaunchLegal|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.FamilyMoveClosed|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.FamilyRootLegal|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.HostDescentLabelExists|P|L|L|Gentzen ordinal assignment; native graph mark label.|
|Reduction.InitialInvariant|E|P|P|Classical reduction invariant; typed compilation and local actual legal-state proof.|
|Reduction.InitialValidity|E|P|P|Classical reduction invariant; typed compilation and local actual legal-state proof.|
|Reduction.InvariantPreservation|E|P|P|Classical reduction invariant; typed compilation and local actual legal-state proof.|
|Reduction.LimitChildDecreases|N|L|L|Paid-script physical query port fundamental theorem, not traditional limit scheme.|
|Reduction.LimitChildRealized|N|L|L|Paid-script physical query port fundamental theorem, not traditional limit scheme.|
|Reduction.LimitChildrenCofinal|N|L|L|Paid-script physical query port fundamental theorem, not traditional limit scheme.|
|Reduction.LimitChildrenIncreasing|N|L|L|Paid-script physical query port fundamental theorem, not traditional limit scheme.|
|Reduction.LimitReplyLegal|N|L|L|Paid-script physical query port fundamental theorem, not traditional limit scheme.|
|Reduction.NonemptyEditHistory|N|P|P|Paper actual finite editor traces, not an existential proof output alone.|
|Reduction.QuoteLegality|E|P|P|Native contradiction driver is checked; full clock runtime quote legality paper.|
|Reduction.ReplyAtWaitingPort|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.ReplyConsumption|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.ReplyFreshness|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.ReplyLegality|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.ReplyOwnership|N|E|E|Deterministic chronological request protocol; exact finite token/port bookkeeping routine.|
|Reduction.RestrictionLegalSubset|N|E|E|Natural restrictions of same clock rule grammar.|
|Reduction.RestrictionSameRoot|N|E|E|Natural restrictions of same clock rule grammar.|
|Reduction.RestrictionStepSubset|N|E|E|Natural restrictions of same clock rule grammar.|
|Reduction.RootedAccessibility|N|P|P|Rooted all-legal clock family and forward projected source moves.|
|Reduction.RuntimeCorrespondence|N|P|P|Paper typed controller step simulation and progress.|
|Reduction.RuntimeProgress|N|P|P|Paper typed controller step simulation and progress.|
|Reduction.StepSimulationComplete|N|?|?|Local/restricted correspondence does not establish complete full-editor protocol.|
|Reduction.StepSimulationForward|N|P|P|Paper typed controller step simulation and progress.|
|Reduction.StrictMachineDescent|E|P|P|Native contradiction driver is checked; full clock runtime descent paper.|
|Reduction.TerminalJudgmentPreserved|N|P|P|Paper exact returned source judgment, existing editor acts at local windows; full protocol scope claimed at paper level.|
|Reduction.TerminalNormalization|?|?|?|PA and Stock normalization exist to different target grammar; exact same-source target not audited.|
|Reduction.TerminalZero|N|X|X|Actual terminal history need not be least mark.|
|Reduction.ValidityPreservation|E|P|P|Classical reduction invariant; typed compilation and local actual legal-state proof.|

### Calibration

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Calibration.CalibratedStrictMap|E|P|P|Fixed cut actual order embedding; ordinal positions of histories in the host well-order; no effective embedding follows by this fact.|
|Calibration.CalibratedUpperBound|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.CofinalAttainment|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.CutExhaustion|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.ExactRankMap|?|?|?|No automatic pointwise comparison of different execution/notation ranks.|
|Calibration.NoLargerAttainment|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.PointwiseRankLower|?|?|?|No automatic pointwise comparison of different execution/notation ranks.|
|Calibration.PointwiseRankUpper|?|?|?|No automatic pointwise comparison of different execution/notation ranks.|
|Calibration.RankEquivalence|P|P|P|Scalar equality only. Arbitrary code-by-code rank map not credited.|
|Calibration.RankRecursion|E|P|P|Well-founded tree rank recursion; actual chronological reader rank formula.|
|Calibration.RestrictionBenchmark|P|P|P|Arrow-only epsilon0 and lower grade restrictions: independently defined benchmarks.|
|Calibration.SupremumCalibration|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.SupremumLeast|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|
|Calibration.SupremumUpperBound|P|P|P|Classical epsilon0 exact provability spectrum; finite-order scale and cofinality; fixed cuts separate full ceiling.|

### Realization

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Realization.AritySpec|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.CodecCanonical|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.CodecRoundTrip|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.ComputationDeterministic|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.EffectiveDescentLabel|E|L|L|Native raw PR descent driver; conventional PA ordinal assignment coding.|
|Realization.EffectiveEmbedding|E|P|P|Finite history decoration into collapse, PA fixed interval route.|
|Realization.FormulaCodec|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.FunctionRealization|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.GraphFunctionRealization|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.JudgmentCodec|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.NumericProofFamily|E|P|P|Fixed-cut source proof printer; no proof existence-to-PR shortcut.|
|Realization.NumericProofTranslation|E|?|?|Finite syntactic translation requires literal PR realization; guarded higher-order proof-to-proof translation all-raw-code not yet audited.|
|Realization.NumericReification|E|E|E|Nominate explicit typed finite derivation syntax and primitive-recursive structural conversion; not arbitrary Lean proof quotation.|
|Realization.NumericalCompare|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.NumericalCompareMeaning|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.NumericalComparison|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.NumericalCompile|E|?|?|Gentzen finite initial proof assignment; full arbitrary raw clock controller compiler not same as native contradiction compiler.|
|Realization.NumericalDescentLabel|E|L|L|Native raw PR descent driver; conventional PA ordinal assignment coding.|
|Realization.NumericalEmbedding|E|E|E|Finite explicitly defined term coding of nominated embedding; not arbitrary WO embedding.|
|Realization.NumericalInit|E|E|E|Native numerical graph driver components, exact full raw dictionary not audited.|
|Realization.NumericalLegality|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.NumericalMachineTranslation|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.NumericalQuote|E|E|E|Native numerical graph driver components, exact full raw dictionary not audited.|
|Realization.NumericalUpdate|E|E|E|Native numerical graph driver components, exact full raw dictionary not audited.|
|Realization.NumericalView|E|E|E|Native numerical graph driver components, exact full raw dictionary not audited.|
|Realization.PairDecoding|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.PredicateRealization|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.PrimitiveFunction|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.PrimitivePredicate|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.ProofCodec|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.ProofDecoderRealization|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.ProofEncoderRealization|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.RawArithmeticDecision|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.RawFunctionRealization|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|
|Realization.RawNumericalDescentLabel|E|L|L|Native raw PR descent driver; conventional PA ordinal assignment coding.|
|Realization.RawNumericalEmbedding|E|E|E|Finite explicitly defined term coding of nominated embedding; not arbitrary WO embedding.|
|Realization.RawProofCheck|E|E|E|Finite syntax and canonical encoding; exact codec/readback wiring; no automatic PR proof search.|
|Realization.TypedComparisonProgram|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.TypedLegalityProgram|E|E|L|Actual literal history comparator union; Z2 grade-fixed restriction wiring; PA raw PR syntax coding.|
|Realization.TypedNumericalRealization|E|E|E|Primitive recursive comparator/checker coding and deterministic evaluator; representation-specific realization not yet adapter.|

### Strategy

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Strategy.AllCorrectStrategyTreesWF|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.ExactStrategyRankRecursion|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.StrategyAnswersCorrectly|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.StrategyLowerBound|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.StrategyOptimality|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.StrategyRanks|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|
|Strategy.StrategyTerminates|N|P|P|Independent first-failure strategy protocol, arbitrary deterministic strategies.|

### Operator

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Operator.DilatorSpec|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.FiniteSupport|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.FunctorEmbedding|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherFiniteSupport|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherOperatorCompositionLaw|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherOperatorIdentityLaw|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherSupportExactRange|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherSupportNatural|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.HigherWellOrderPreservation|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.NaturalFunctorEmbedding|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.OperatorCompositionLaw|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.OperatorIdentityLaw|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.OperatorSupportExactRange|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.OperatorSupportNatural|N|N|N|No dilator or ptyx specified in these selected profiles.|
|Operator.WellOrderPreservation|N|N|N|No dilator or ptyx specified in these selected profiles.|

### Resource

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Resource.HistoryCostAttained|N|N|N|As for trace attainment; do not label the standalone existential claim mathematically false.|
|Resource.HistoryCostUpper|N|X|X|Finite uniform worst-case step bound per proof contradicted by unbounded replies.|
|Resource.StaticWidth|N|P|P|Static type-height scan d=3H+6.|
|Resource.TraceCostAttained|N|N|N|Attainment alone may hold for arbitrarily chosen bound; no finite upper bound here, so sharp finite-bound profile not applicable.|
|Resource.TraceCostUpper|N|X|X|Finite uniform worst-case step bound per proof contradicted by unbounded replies.|

### Strength

|ID|PA|Z2|Zomega|Scope / route|
|---|---:|---:|---:|---|
|Strength.IndependenceSpec|P|P|P|Goodstein/true full-order principle unprovability and semantic nonrefutability under soundness; fixed-cut statements are not independence subjects.|
|Strength.WitnessBound|L|?|?|PA checked Pi02 bound; exact general numerical witness-bound contract not assessed for clock.|

## Highest-leverage follow-up

1. Parameterize the original Stock recoder's source-support and native-admission bridge through grade zero, preserving the same raw accepted code, exact comparator and all-PRA-model correctness. This would extend the exact literal PRA scope, not change the ordinal result.
2. Connect the existing fixed-cut source proof printer, syntax codec and checker to the canonical numeric ABI, with malformed-code rejection. This should close multiple related E rows simultaneously without inventing new mathematical results.
3. Bind the actual typed controller to the whole live correspondence/progress interface, specifying all owed edits and replies, ownership, freshness, completion, and cost for a fixed admitted transcript or width rather than an impossible uniform natural-number cap over arbitrary replies.
4. Keep order-embedding/ordinal-operation claims distinct from rank-supremum equality. The new [direct relational scalar ordinal majorization and exact cofinal ordinal algebra](PAPER_EVIDENCE.md#finite-order-calibration) is important paper-level additional evidence for a *separate* pure ordinal representation. It does not automatically give exact arithmetic operations or traditional fundamental sequences on raw operational history codes. A verified comparison of both representations would be a high-value cross-profile improvement, particularly if effective, and should earn separate marks.

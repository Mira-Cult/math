# Aggregate finite-kind order-operator syntax

This adapter instantiates the theory-neutral formation-indexed aggregate
synthesis with actual finite-kind operator syntax. Each stage constructs
one potential term by joining rule alternatives at their result type,
and applying already aggregated premise terms before taking the next join.
It does not enumerate source expression outputs.

* `stageTerm`: one pure typed operator term at the bounded root signature.
* `stageTyped`, `synthTermPresent`: actual syntactic typing and exact
  presence iff a bounded formation exists.
* `treeBound`, `selectFormationExact`, `everyTreeHasAggregate`: every
  finite independent locally checked formation appears at a diagonal
  stage. The host selector uses classical choice; it is not an effective
  numerical compiler.

The root context contains a proper opaque order variable and the six
ordinary operator primitives (zero, one, sum, product, exponent words,
indexed sum). Type and term dictionary constructions reuse the existing
finite-kind syntax with no Ask constructor in formation. Type conversion
uses checked local type-beta edges, not an unverified normalization
algorithm. See the separate neutral `Aggregate` and
`OperatorArithmetic` modules for mathematical witness transport and
ordinary order semantics.

**Scope:** this adapter checks the concrete syntax layer. Its unit
relation deliberately does not assert semantic order embedding,
effective realization, or object-theoretic well-foundedness. Those
require a separate model with the actual embedding relation. The
paper-level theorem is not marked as kernel-verified by this adapter.


## Simply typed semantic aggregate

[SimpleProfile.lean](OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean)
instantiates actual semantic generation, well-foundedness and initial-cut
exhaustion for the simply typed order/arrow grammar, with genuine
order embeddings and pointwise joins, ordinary addition, product,
exponent words and Orbit at every simple state type. Its full stage
union is well-founded. This is a distinct host-level component, not
a full polymorphic finite-order or object-theory instance.
[Primitives.lean](OrdinalAnalysisAdaptersAggregate436/Primitives.lean)
also checks the ordinary primitive substitutions in actual typed syntax.

## All finite kinds: actual semantic aggregate (host)

The full `NativeLongAsk.OrderSemantic` development interprets the pure
finite-kind syntax into relational orders. A kind-indexed semantic species
is distinct from its actual executable dictionary payload. The kernel-checked
proofs use the actual erased evaluator, literal higher-type dictionary
terms, target-validity premises for all alternatives, and exact ground
order embeddings. They include:

- `Denote.total`, `Denote.unique`, `Denote.dictionary` and
  semantic substitution/local beta conversion;
- `sourceRuleValid`, `targetRuleValid`, `majorRule`,
  `majorJoinLeft`, `majorJoinRight`, and the actual `semanticAlgebra`;
- `everyOrderEmbeds`, `generation`, `fullWF`, `fullInitialCuts`,
  `intoFull` and `ordinarySemanticStageMeaning`.

For each external finite grade, every admitted finite formation tree
embeds in one diagonal aggregate, and the stage-tagged sum is well-ordered
with increasing exhaustive initial cuts. Every nonempty ordinary stage
is a computably synthesized pure term using only the original six
primitive operations. The wrapper's actual evaluation denotes the very
same target order used by the embedding proof.

`OrdinalAnalysisAdaptersAggregate436.SemanticProfile` exposes scoped
`Provides` witnesses for exact aggregate generation, host
well-foundedness, and grade-local initial cuts. These are **host** theorems.
No effective numerical address embedding, named-theory object proof of
each cutoff, source clock-history embedding, or exact Z_k calibration
is asserted by this profile. The simple-typed profile remains available.

## Finite numerical addresses and checked lower-translation components

`Addresses` and `StageAddresses` supply exhaustive finite structural
position names for actual order meanings and the actual generated
aggregate orders. `AddressCodes` gives an exact executable canonical
numerical codec using the shared arithmetic pairing and a structural
comparison independent of evaluating operators. Its semantic domain
uses actual indexed evaluation witnesses; literal primitive-recursive
receipt validity and effective embedding selection are not asserted.

The executable pure continuation compiler (`OrderCPSTypes`,
`OrderCPSBuilders`, `OrderCPSCompiler`, `OrderCPSShape`) is typed and
query-free, and its erased syntax agrees across type annotations.
`CPSErasure` identifies the exact same actual semantic order and
admissible positions. `CPSAskRuntime` and `CPSNumeralRuntime` verify the
actual query head sum, singleton marker, numeric child and Church
iteration equations. `ValueEquiv` composes actual closure relabellings
while preserving meaning and identical finite addresses.

The clock-side `GradedClocks.HistoryTrace` and
`NativeProofReaderSuspension` prove exact chronological prefix
comparison (including invalid padding), and actual next-query
reachability of every legal fixed-width history under the existing
accepted proof family. These are checked components: no global
selected-source CPS runtime-to-address correspondence, effective
history-to-aggregate address embedding, named-theory cutoff theorem,
or Z_k calibration is claimed in this supplement.

## Literal PR address comparison and Church iteration

`AddressComparePR` and `AddressValidityPR` prove that the concrete
syntax validity guard and comparator on all numerical addresses are
literal primitive-recursive terms, including rejection of malformed
syntax. `ExponentWordPR` gives a literal primitive-recursive conversion
of canonical exponent addresses to the shared packed-word encoding.
`ArithmeticCoding.IndexedCourse` supplies the reusable bounded
course-of-values recursion. These results are about structural syntax:
the semantic legality of indexed positions still requires appropriate
evaluation receipts.

`CPSIteratorRuntime` matches the actual pure dynamic numeral iteration
against the actual compiled literal source iterator, in both
directions, preserving closure equivalence. It does not assert a
global source-history embedding.

`GradedStage` checks grade membership of the actual existing `semanticAlgebra.synth` result and its `ordinarySemanticStage` wrapper. For the literal object-theory normalization of its auxiliary tagged traversal, see the optional [aggregate-traversal-436](../aggregate-traversal-436/README.md) adapter. This pure aggregate package does not depend on Stock or source proof generation.

## Exact literal numerical receipt order

The actual pure order evaluator and its admissibility relation have
executable finite fuel witnesses (`EvaluationFuel`, `AdmissionFuel`).
Annotation erasure preserves execution and admission exactly
(`ErasedRuntime`, `ErasedAdmission`, `ErasedAddresses`).
`RuntimeCodes` and `RuntimeCodeInjection` give injective structural
numeric codes; `NumeralCodePR` constructs the exact Church numeral code.
`EvaluationReceiptPR` and `AdmissionReceiptPR` implement literal
primitive-recursive validation of finite evaluation and order-position
receipts, with exact soundness and completeness for canonical inputs.
The reusable finite guard compiler and bounded least-receipt scanner
are in `ArithmeticCoding.ReceiptGuard` and `ArithmeticCoding.LeastReceipt`.

`NumericReceiptOrder` selects unique least valid receipts by a literal
primitive-recursive guard. Its valid numerical presentation is
order-isomorphic to the actual structural address order, and its total
comparison puts invalid numerical codes first. Host well-foundedness
is proved from the actual order meaning, not from any proof-listing
or ordinal-valued oracle.

`NumericReceiptNotation` instantiates the existing literal serialized PR
ABI for the actual fixed padded notation. Every emitted ordinary stage
has a least arithmetic evaluation receipt, whose result code supplies
the fixed comparator and this exact effective dictionary.

This is the exact numeric presentation of the host semantic order.
It does not yet establish the same-sort object-theory fixed-cut
derivability, or the global selected-reader-to-order effective embedding.


## Selected-reader history embedding

The local typed CPS bridge preserves every selected source step at its
original finite kind grade. Actual silent execution preserves structural
address admission; actual visible execution admits the terminal marker
and embeds the reply's order at the corresponding indexed child. The
dynamic Church numeral is related to the literal compiled source numeral
at its full polymorphic type, not just on saturated computations.
`HistoryAddress` composes these exact local maps over complete selected
traces, and `PureFormationTree` proves that every grade-checked pure
term is a finite formation tree of the existing grammar.

The optional [aggregate-clock-436](../aggregate-clock-436/README.md)
adapter assembles the full host order embedding of the original padded
clock-history comparators into an actual generated aggregate stage.
No recursive realization of the latter embedding or same-sort
object-theory fixed-cut proof is asserted by this host theorem.

## Faithful fair-orbit macro

[`OrbitMacro.lean`](OrdinalAnalysisAdaptersAggregate436/OrbitMacro.lean)
verifies the paper's fair Orbit operation as an actual same-grade pure
term of the independent indexed-sum grammar. It works at any proper
state type, and its exact native meaning is the indexed sum of the
successive observation orders with one singleton appended. The same-grade
formation theorem is literal. This is an inclusion of the Orbit macro;
the converse calibration for the paper's extended decorated syntax,
including G and its specific structural tags, is not claimed.

### Pure numerical controls and switch sums

`PurePrimitiveSyntax` verifies that literal numerical primitive recursion uses only ordinary grade-zero Church operations, at every fixed kind grade. `PureSwitchSum` constructs a pure indexed sum whose blocks independently choose a fixed order or zero by that numerical computation and append one separator. `switchG`, `switchPure`, `switchBranch`, and `switchAdmits` prove grade admissibility and the actual evaluator's exact structural addresses. The syntax itself has no Ask, proof or reader input; its evaluation proof uses the existing pure portion of the selected-step calculus as an auxiliary theorem.

`LiteralOrbitControl` specializes the existing Orbit macro with Church-numeral state, seed zero, successor and the same pure bounded test as observer. `orbitControlExact` is exact syntactic macro substitution, and `orbitControlAdmits` identifies the resulting actual pure evaluator's positions with those of the switch sum. The control does not execute a query or use an accepted proof.

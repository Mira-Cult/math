# Effective embeddings into generated ordinal operators

Optional Lean 4.36.0 / Mathlib adapter. The theory-neutral ordinal-analysis,
pure aggregate syntax and semantics, and chronological clock libraries are
unchanged.

- `EffectiveAddressEmbedding` witnesses an embedding of actual structural
  positions by an independent Mathlib partial-recursive code. It is total
  on admitted source positions, reflects comparison and is injective.
- `effectiveFormationMajorized` refines the original finite formation
  synthesis and proves exact projection to the unchanged aggregate algebra.
  The witness carries a single recursive higher-type evidence transformer;
  the impredicative case uses a uniform dictionary-witness producer.
- `effectiveEveryOrderEmbeds` closes the actual root context, including
  addition, product, exponentiation and uniformly indexed sums, on the
  existing pure ordinal expressions. It gives an actual recursive position
  map to the independently generated finite stage.
- `fixedClockRecursiveReceiptEmbedding` specializes to every fixed
  grade and width of the original chronological clock. It gives a
  generated finite stage, a canonical accepted evaluation receipt, an
  actual Mathlib code total on all numerical history codes, injectivity,
  admitted canonical least position receipts, and equality with the
  original padded primitive-recursive comparison.

The last theorem is pointwise in the grade and width. It does not yet
assert one uniform stage/code-selection algorithm in those two parameters,
a primitive-recursive final embedding, or named-object-theory
well-foundedness of the cuts. The ordinary source map, independent
structural comparator and receipt validators are the already published
ones.

All result theorems are stated under `NativeLongAsk.OrderSemantic`.

## Same object-certified presentation

`fixedClockRecursiveObjectStageEmbedding` now composes the effective
embedding with independent native constructor-traversal receipts.
Its conclusion contains the exact same literal PR comparator used
by the object finite-order arithmetic upper theorem, namely
`TraversalPosition.paddedPositionBefore q`, where
`q = TraversalPathHost.code (OrderTraversal.traversal t)`.
The final conjunct is an actual accepted object proof:

```lean
∃ proof : Pf,
  infer (Ctx.empty (g+2)) proof =
    some ⟨[], [WO (formula (paddedPositionBefore q))]⟩
```

See [the exact theorem](OrdinalAnalysisAdaptersAggregateRealizerMathlib436/ClockRecursiveObjectStage.lean).
The recursive embedding and the accepted proof concern one identical
numerical presentation. The finite-stage/code choice is still pointwise
in fixed grade and width.

## Uniform stage and code selection

[`compileUniformClockFamily`](OrdinalAnalysisAdaptersAggregateRealizerMathlib436/ClockExecutableCompiler.lean)
is one executable Lean algorithm of the grade and width, given a single
fixed finite tuple `ClockCompilerConstants` of certified numerical
recursive code constants. The tuple is independent of the grade, width
and positions. `actualClockCompilerConstants` is executable code data,
constructed directly from numerical recursive code constructors and an
independent, literal finite receipt minimizer (see
[`ExplicitUniversalMachine`](../../arithmetic-coding-mathlib/ArithmeticCodingMathlib/ExplicitUniversalMachine.lean)).
The convenience entry point `compileUniformClockDefault g d` uses this
canonical instance; no externally chosen numerical constants remain.
`compileUniformClockDefaultCorrect` proves its exact output specification.
The construction gives a mathematical executable algorithm, not a practical
runtime bound for the universal evaluator or the selected embedding.

`compileUniformClockFamilyCorrect` proves that the actual selected output
has the original generated stage, exact native traversal code, a total
independent recursive embedding of the original clock history order into
valid canonical traversal receipts, and the accepted object
`Z_(g+2)` proof of well-foundedness of that identical PR comparator.
`compileAcceptedClockEmbeddingCorrect` proves the same for any actual
accepted Stock input with the exact nominated comparator. The existing
terminating numerical proof search selects such an input. This is an
input-location bridge only; the independently generated ordinal
operator aggregate is unchanged. No uniform primitive-recursive final
embedding is asserted.

## Runnable compact signature demonstration

From this package, after building the dependencies, run:

```sh
lake --wfail env lean --trust=0 -DwarningAsError=true examples/CompactGeneratedStage.lean
```

The example uses the exact existing independent aggregate generator on the
small signature `[star]; [I] |- I`, bound 1, round 3. The observed emitted
term is `I+(I+I)`. Evaluating with I equal to the ordinary countable sum of
singletons gives three copies of omega. The existing ground join's
left-tag numerical code executes through the conservative fast interpreter:

| Source index | Source code | Image code | Actual code output | Admitted |
|---:|---:|---:|---:|:---:|
| 0 | 16 | 153 | 153 | true |
| 1 | 23 | 300 | 300 | true |
| 2 | 40 | 861 | 861 | true |
| 3 | 73 | 2775 | 2775 | true |
| 4 | 131 | 8778 | 8778 | true |

The underlying order meaning, all-input code evaluation, injectivity,
admission, and exact comparison are kernel-checked. The concrete emitted
term is an actual runtime observation, not a kernel-certified equality;
`stageThreeEvaluates` proves the evaluation from that equality. This is a
small signature demonstration, not execution of the full clock-width map.
The full root has six context entries and the original type pool contains
doubly-exponentially many entries (including repetitions), so enumerating
its first fitting stage is not a practical demo. The uniform correctness
theorem is unchanged.

## Decorated finite-rank obstruction

[`FiniteRankMajorantAdapter.lean`](OrdinalAnalysisAdaptersAggregateRealizerMathlib436/FiniteRankMajorantAdapter.lean)
combines the verified decorated finite-value test and the exact returned-tree
rank-loss obstruction. `firstSeenLiteral` is a literal PR bounded detection
circuit and `boundedCountRep` compiles its count using the actual grade-zero
Church numeral compiler. The outer native reader query count is verified by the dynamic reader
results below.

### Native finite-rank loss

`DynamicFiniteReaderComputable` proves that the actual grade-zero reader family is recursively computable in the historical term-code ABI, using a fixed syntax template and recursive substitution. `NativeRankLoss.nativeRankLossExact` (namespace `OrdinalAnalysis.Continuation`) identifies the historical selected-source ordinal rank with the bounded-halting tree rank, and `nativeRankFinite` proves that every family member has a finite rank. `nativeRankLoss` proves that a computable assignment of valid decorated majorants with an effective finite-value test must assign an ordinal at least ω to some actual rank-one reader. This does not assert undecidability of comparing arbitrary physical clock microstep ranks or an unprovided extensional comparator.

### Extensional comparison obstruction for actual pure orders

`PureExtensionalObstruction` proves that the actual grade-zero pure order expressions with ordinary values ω and ω·ω implement a recursively computable bounded-halting family in the historical term-code ABI. Thus `noPureRootEquality` rules out a computable extensional-equality decision for this pure grammar. `pureRootCofinal` uses the calibrated aggregate-stage theorem, and `noPureExtensionalMajorant` rules out computable extensional majorants below its exact arithmetic ceiling for every fixed grade, with no cofinality assumption at the endpoint. Structural position comparison is not refuted. The proof is for the released pure indexed-sum grammar, in which ordinary Orbit has the separately verified macro interpretation; it does not claim a complete syntax isomorphism to the paper's extended decorated tags.

`LiteralOrbitObstruction` strengthens the above obstruction by supplying recursively coded witnesses which are literal Orbit macro instances: `literalOrbitOrd`, `literalHaltComputable`, `noLiteralOrbitEquality`, and `noPureExtensionalMajorantOrbitWitnesses`. The equality theorem needs correctness only on pairs of these literal Orbit-controlled expressions; the majorant theorem uses all pure roots in each grade, with the counterexample families generated by the literal macro and the actual calibrated cofinality. This is not a claim that the full extended paper syntax and every decorated index are isomorphic to the released structural-address grammar.

## Actual histories inside the ordinary independent trace collapse

Import `OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClockIntoOrdinaryCollapse`.
For every fixed grade and width, `actualClockIntoOrdinary` supplies a total
partial-recursive numerical machine whose outputs are admitted zero-child
terms of one finite open aggregate BH cut. It composes the actual closed-stage
executable compiler with the witnessed open-stage formation majorant,
recodes closed indices as odd structural indices (no atom coordinates),
and searches the literal successful canonical flat trace receipt. Its
comparison on every pair of padded history codes equals the original
history comparison, and the same fixed cut has an accepted Stock
well-ordering derivation at the original grade. The theorem
`clockExtensionOrdinary` gives strict descent at each legal one-step
history extension. The cutoff and code are existential at fixed external
grade and width, not a primitive-recursive or object-PRA compiler claim.

The underlying two numerical constructor modules live in
`aggregate-traversal-436`: `ClosedOpenAddress` and `ClosedOpenNumeric`.

## Executable uniform ordinary-collapse compiler

`compileUniformOrdinary g d : OrdinaryClockOutput` is the actual
proof-erased executable cutoff and recursive-machine selector.
`compileUniformOrdinaryCorrect` proves that its selected machine is
total on every numerical history code and has the exact comparison,
zero-child legality and same-grade fixed-cut Stock proof advertised
above. The open formation is selected by decidable exact term match
and a certified terminating numerical search, rather than choice.
The selected witness's numerical code is executed at runtime by the
returned machine. The direct alternative
`compileAcceptedOrdinary g d i hexact` accepts an actual supplied
original Stock proof of the nominated width's history-ordering
sentence. Its correctness is the same and does not search for a
source proof. The generic `composeClockWithOpenCorrect` and
`compileClockToOrdinaryCorrect` are reusable on checked closed/open
compiler data. These are executable Lean definitions with exact
kernel-checked correctness. No separate Mathlib `Computable` theorem
for the whole selector, primitive-recursive proof producer, or literal
PRA derivation is asserted.

The optional `compileUniformCertifiedOrdinary` and
`compileAcceptedCertifiedOrdinary` return the actual selected cutoff,
the same embedding machine, and a numerical code of an accepted
Stock derivation of that cutoff's exact well-ordering formula.
The extra certified least search prints a proof of the already
selected cut; it does not generate the ordinal notation, choose
the cutoff, or enter the embedding computation. Correctness is
`uniformCertifiedCutAccepted` / `acceptedCertifiedCutAccepted`.

`assembleGeneratedCodePrimrec` verifies primitive-recursive code
assembly from the already generated closed machine, aggregate witness,
and canonical gate/constructor machine codes.
`assembleOrdinaryCodeExact` identifies assembly with the actual
selected machine. The separate generic
`Aperture.Code.leastSearchComputable` proves Mathlib computability
of the certified least-search operation given a computable guard.
These are components of a recursion-theoretic characterization,
not a primitive-recursiveness or Mathlib `Computable` proof for
the entire selector.

`OrdinaryProofSearchComputability` verifies the actual normalized
raw proof acceptance guard primitive recursive, with exact output for
every numerical proof index. The theorem `cutProofCodeComputable`
reduces recursion-theoretic computability of the exact optional cut
proof printer to that of `cutTargetCode` (actual generated target
sequent code). It does not assert that remaining premise.

The finite-stage generator has an exact erased synthesis implementation
using explicit bounded-depth finite frontiers, without semantic data.
`erasedStageExact` identifies its entire output with the original
dependent semantic aggregate's stage term. The generic
`FiniteBranchingFold` library verifies exact primitive-recursive
and total-recursive first-order implementations of bounded finite
branching evaluation and structural recursion with decreasing size.
`AggregateStageComputability` isolates computability of the actual
synthesis in two concrete local operations, dependencies and joins.
The actual canonical type-field decoder, finite-kind inference,
capture-safe type renaming and substitution, type pool and immediate
beta-conversion edges, and finite formation shape coding have separate
unconditional computability or primitive-recursiveness theorems.
These do not yet prove computability of the entire emitted stage.

The remaining local dependencies and joins are now closed:
`AggregateStageTotality.actualOpenStageTermComputable` and
`actualSemanticTermComputable` give unconditional Mathlib
total-recursive computability of the original independently generated
open stage and, more generally, semantic aggregate term at every grade,
bound, depth, and finite signature. The actual ordered roster is
preserved, including duplicates, and the right-associated join is
computed without any semantic oracle or proof search. This concerns
emitted terms; the additional traversal substitution, generated
numerical comparator syntax and full proof-to-ordinal selector remain
separate obligations.

The actual open-traversal term and historical numerical term code are total recursive (AggregateTraversalComputability). Capture-safe type and simultaneous term substitution are verified for arbitrary computable variable families, retaining the original binder depths. This result does not claim the subsequent comparator-code generator or full witness selector is primitive recursive.

The actual padded comparison PR syntax and target Stock sequent are total recursively generated. The exact finite-cut accepted proof index is total recursive, by the literal normalized proof-acceptance guard and certified terminating least search for the already fixed cut. No complexity bound or primitive-recursive claim for this emitter is made.

The exact original chosen clock proofReader term, closed finite placement stage and final open finite cut selected by compileUniformOrdinary are total recursive. These use the actual original normalized proof search and annotation-erased CPS shape compiler, and the exact finite formation enumeration projected to terms, retaining order and duplicates. This finite enumeration places the source term; it does not generate the independent aggregate notation. The complete machine-code emitter is separate.

The complete original uniform ordinary compiler, including its literal numerical machine code, is total recursive. OrdinaryMachineComputable.actualUniformOrdinaryCodeComputable and actualCertifiedOrdinaryOutputComputable verify the exact (stage, machine index) and (stage, machine index, accepted source proof code) of the existing executable functions. The witness roster projection retains the original source-term order and selected-rule domination codes, including absent alternatives and right-associated join transport. The numerical proof search prints the already selected finite cut; the independent target grammar uses no source-proof list. This is total recursiveness in Mathlib's fixed computation model, not primitive recursiveness or a literal PRA proof of this uniform emitter.

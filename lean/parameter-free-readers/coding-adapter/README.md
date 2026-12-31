# Numerical reader coding adapter

Uses the shared ArithmeticCoding package, not a duplicate coding library.
The reproducible reference for ArithmeticCoding is public math commit
`758959da46ae9e6a96e8f4905ddf12b66160e561`, directory
`lean/arithmetic-coding`. Place that package as a sibling of
parameter-free-readers (matching the release library tree). The parent
parameter-free-readers package itself has no external dependencies.

Numerical comparison uses literal Cantor-packed word codes and the
actual executable legal-history checker:

- `Numeric.compare_iff` identifies all numerical comparisons with the
  invalid-first padded KB order.
- `Numeric.compare_wf` and `Numeric.positive_compare_wf` prove ambient
  WF for the actual parameter-free and acyclic-positive typed readers.
- `Numeric.wordComparePR` is a literal PR2 term for unpadded word KB,
  with `wordCompareAll` proving correctness for every pair of numbers.
- `Numeric.paddedComparePR` is a literal PR2 padding combinator;
  `paddedCompareExact` requires a supplied PR1 zero-on-rejection
  history validity test, which the subsequent runtime modules supply.

The initial two modules passed standalone Lean 4.36.0 strict replay with exactly
the public ArithmeticCoding.Primitive, Pairing, PrimitiveOps and Word
imports; every axiom report uses only standard Lean axioms. The Lake
configuration assumes the sibling dependency layout. These statements
do not yet establish object ID/second-order arithmetic derivability
or ordinal calibration.

Two additional modules close the runtime obligation.
`Numeric.runtimeExact` computes one actual transition as a literal
PR2 program on an encoded configuration and a reply. It proves equality
to the option code of the actual evaluator, by exhaustive constructor
cases. `Numeric.legalPRDecides` runs this transition by bounded packed
word iteration; it supplies the validity test, not a hypothesis about
that test. `Numeric.historyPRExact` gives the
resulting PR2 history order for all natural pairs. Its host WF theorems
are `Numeric.historyPRWellFounded` and
`Numeric.positiveHistoryPRWellFounded`. Primitive operations are
given by a PR3 dispatcher; `Numeric.dispatcherExact` builds it for any
finite roster of literal binary primitive-recursive operations.
This establishes the actual PR history presentation for the formalized
binary-primitive reader language, not a literal object-system derivation
of its well-foundedness or its exact ordinal.

`Numeric.historyPR_step` proves strict descent of the actual PR2
comparator for each legal extension by one charged runtime transition,
including every private transition. `Numeric.topPR` adjoins a new
greatest element (zero), shifting each original history code by one;
`Numeric.topPRExact` checks its comparison and
`Numeric.positiveTopPRWellFounded` proves its ambient well-foundedness.

The sibling-layout Lake build and strict replay of all five runtime
adapter modules passed on Lean 4.36.0, with 46 build jobs. Run
`sh verify.sh` from this directory. The `constant` PR constructor is
imported from the common ArithmeticCoding.Numeric module.

## Conventional finite-cut numerical presentation

The `BuchholzCode`, `BuchholzComparison`, `BuchholzGenerators` and
`BuchholzLegality` modules supply literal primitive-recursive code
programs for the conventional finite-index words, comparison, both
generator-membership relations, O_i and legal terms. Every program is
checked on all numerical inputs against the corresponding mathematical
syntax, not merely on sampled terms. `BuchholzEnumeration.enumPR` is a
bounded numeric enumerator of each strict cut below D0 D_m^k 0; the
bound is the code of n copies of D0 0. Its injectivity, surjectivity and
exact domain are proved; `presentationPR` is the resulting literal
PR2 order on natural numbers (m,k>0), and `presentationWF` its host WF.
`LiteralRows` constructs the actual literal arithmetical operator
formulas, with PR arithmetic symbols and earlier-row predicate names.
`guardExact`, `rowBodyExact`, `guardAvoid`, `rowBodyPositive` and
`rowBodyMonotone` verify the definitions, positivity and monotonicity;
`actualRowTI` instantiates the finite first-order leastness-based
derivation at these formulas.

The ambient finite-cut/PR and object row-rule results are now checked,
but the full finite-ID arithmetic derivation of the cut and its complete
reader extraction, classical ordinal valuation, and Appendix A.1 proof
normalization remain separate obligations.

`ChronologicalStore` realizes the actual numerical service using
literal PR2 operations for needed suffix length, append, indexed
lookup, adjacent failure test, failure index and successor.
`lookupExact`, `appendExact`, `failureExact` check these operations
on every finite prefix; `dispatcherSource` and `dispatcherService`
verify appending the six service primitives without changing any
earlier source operation codes. Conventional order presentation
theorems `presentationInj`, `presentationSurj`, `presentationOrder`,
`presentationLinear`, `presentationIrrefl`, `presentationTrans`
give an explicit order-isomorphism to each legal strict cut.

`ChronologicalExecution.readServiceCorrect` proves the concrete
typed chronological numerical service correct at every valid stored
prefix, using the same deterministic operational evaluator as the
reader. Its successful read obtains the addressed reply after consuming
only the necessary consecutive extension of the prefix, and its failure
branch returns the first failing adjacent pair's index. The theorem
is complemented by the complete chronological simulation below.

`LiteralRowCompiler.actualRowTIReaderTyped` and
`actualRowTIReaderReal` compile the materialized finite TI
derivation for each actual row guard and arbitrary predicate formula.
The derivation discharges its two literal leastness instances and
has zero free runtime numerical-variable demand; both the typing
and realization theorem use an empty environment. This checks the
logical fragment's compiler, not the full finite-ID arithmetic
derivation or realization of every arithmetic axiom.

## Chronological CPS simulation

`ChronologicalCombinators` verifies actual return, sequencing,
suffix-fill reading and the first-failure finalizer.
`ChronologicalIteration` verifies determinism and the actual accumulated
computation closures created by the recursor.
`ChronologicalSimulation.evalChronological` proves the complete
addressed-to-chronological semantic simulation by mutual induction on
the source evaluation, application, and numerical iteration relations.
The closure relation handles arbitrary finite environments and
variable renamings. Its `chronologicalCorrect` consequence states that
if a closed addressed reader evaluates to any failing adjacent index,
the literal checked CPS target evaluates to the first failing index,
consuming exactly the required consecutive replies. Together with
`chronologicalLevelTyped` and `Stream.evalTrace`, this gives actual
grade-preserving execution, not a strategy-only simulation.
The full finite-index arithmetic cut induction reader is now materialized by RNAllRows. The remaining source obligation for a positive-index CutTIProgram is the addressed failure-predicate specialization and ABI bridge. The abstract ordinal rank of finite-cut first-failure strategies is checked separately in the rank adapter.

`OmegaCut.omegaCutProgram : CutTIProgram 0 1` is an actual closed grade-zero program for the first conventional cut. `omegaCutCompare` verifies its literal PR order equals natural order; `omegaCutReaderDraws` verifies the exact actual chronological draw transcript tree. The positive-index cut formula reader compiler is now complete; the addressed failure-predicate specialization remains separate.


## Positive finite Buchholz cut induction reader

[RNAllRows.lean](ParameterFreeReadersCoding/RNAllRows.lean) implements `ObjectID.finiteCutTIProgram (m k : Nat) (hm : 0<m) (P : Formula)`, returning a computed `RowProgram m (transfinite (finiteCutFormula m k) orderTemplate P)`. The checked `finiteCutTIProgramLevel` and `finiteCutTIProgramReal` statements verify the literal reader's grade and realization under every answer candidate and numeric valuation of the concrete m-row interpretation.

The compiler constructs explicit finite source proofs, actual primitive-recursive arithmetic witnesses, numerical induction terms, and executable finite proof rosters. `WordTI.wordTISchemaLevel/Real` lifts a single explicit principal induction instance to native legal words. The principal-sector and `RNInduction` modules recursively combine the actual earlier row readers and the preceding cut. `RNAllRows` uses actual code-size strong numerical induction and row closure to obtain the internal generator conditions, then `FinalCutProgram` closes the genuine finite cut.

There is no assumed TI, ordinal rank, or well-foundedness proof in the constructor. The arithmetic graph and witness correctness are proved in Lean; no claim is made that every arithmetic theorem has been recoded as a literal PA derivation. The indexed first-failure stream specialization, positive-cut actual query rank, and whole-hierarchy cofinal calibration are separate obligations. The existing grade-zero `OmegaCut.omegaCutProgram` and conventional finite-union results are unchanged.

## Concrete positive finite-cut readers

`PositiveCutReader.lean` constructs the literal term `positiveReader m k hm`; `positiveReaderLevel` checks it at level `m`, and `positiveReaderCorrect` proves its actual chronological evaluation finds precisely the first failed strict test of the supplied cut presentation sequence, for every stream and `m,k>0`. The source uses conventional finite-index terms rather than a proof search.

The reusable model layer (`ParametricRowArithmetic`, `NumericWitnessTransport`, `PrefixModels`) interprets the **same executable finite-cut proof** in an extended arithmetic base. It preserves arithmetic decision syntax and all PR witness syntax exactly. The core generic `ReadPlan` reduces the original direct and decoded addressed readers to the same continuation proof. `ChronologicalDrawTree` gives the exact draw-prefix characterization for any checked first-failure reader, including both the existing omega endpoint and the new positive family.
 
## Actual source proof trace

The executable finite row compiler now retains its literal typed finite source proof: RowProgram.term is the executable projection of ProofTrace (links are the actual ScopedProof objects with typed proof rosters). The trace contains exact source axiom instances (closure, leastness, induction, equality and the numerical witness plans). ProofTrace.term uses the same original emitted code; the original word, slice, union and row-TI assemblies have checked literal projection equalities. finiteCutProofTrace returns the concrete proof trace of finiteCutTIProgram. finiteCutArithmeticRoster and finiteCutArithmeticStatements enumerate the actual arithmetic leaves, allowing separate literal object-language proof production. No arithmetic truth theorem is silently converted into an object proof.

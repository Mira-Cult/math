# Explicit parameter-free readers (Article 6)

Initial standalone Lean 4.36 checkpoint for Article 6 of the [research edition](https://github.com/Mira-Cult/math/tree/758959da46ae9e6a96e8f4905ddf12b66160e561/notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition).

- Language: finite type syntax with explicit restrictions on universal bodies, type substitution, closedness and nesting level. The evaluated terms retain type introduction/opening; every CBV frame, counted iteration and draw choice is a transition. Fixed binary numerical primitive codes use a total operation parameter; arbitrary arities may be represented by coded tuples. This covers the core evaluator, not its numerical cost equivalence to any particular legacy clock microsteps.
- Semantics: value candidates, continuation goodness, semantic renaming and substitution, parameter-free universals independent of older assignments.
- Fundamental: ambient Lean accessibility of the complete explicit transition tree for each admitted closed reader, including arbitrary numerical replies. No additional termination or rank hypotheses.

The statements ParameterFreeReaders.fundamental and ParameterFreeReaders.closedReader_accessible use only propext and Quot.sound in the present strict replay. The semantic independence theorem also uses Classical.choice. This is a host-level result, not a proof in literal object Π¹₁-CA₀ or finite ID. The exact rank calibrations, history comparison realization, grouped alias formalization and conventional Buchholz labels are separate remaining targets; the existing legacy closed-opening graph-clock files do not establish those exact claims for this reader grammar.

Run sh verify.sh with Lean 4.36.0. No Mathlib or other external dependencies.

## Numerical histories and finite-row infrastructure

The additional History, Comparison and Execution modules prove that the numerical-label relation is functional and covers every actual step, that the explicit next-state computation agrees with that relation, and that executing a finite word is exactly the legal-history test. The generic KB proof is axiom-free. The concrete closedReader_history_wf and closedReader_padded_wf endpoints use the standard Lean axioms only; the latter covers the invalid-first convention for any supplied decoder to legal histories, not an unproved concrete PR encoding. KB comparison is strict, transitive, trichotomous and has a Boolean decision function. The numerical recognizer is executable relative to the given primitive operation; an arity-indexed PR coding theorem is still separate.

Accessibility and LeastNumber formalize the disjoint tagged union of independent accessibility rows, individual slice leastness, the closure of a slice path's complement with all other slices included, and uniform least-child path construction from nonaccessibility. The path function is defined by numerical iteration of a uniquely characterized least child, not a supplied selector. These are host-level lemmas about actual predicates and relations. They do not assert an object ID proof of a reader's accessibility or the ordinal bound.


## Positive named types and checked history orders

`NamedTy.localType/general` are the local/general grammars of Article 6 §6.
`Acyclic.resolve` resolves a finite, closed, backwards-only declaration list;
`Declarations.lookup_eq` checks that resolution realizes each declared
outermost conversion, and `PositiveTyped.expand` erases these conversions
without changing a single runtime instruction. `positiveReader_accessible`
and `positiveReader_history_wf` prove ambient accessibility and history
order well-foundedness for these actual derivations. The ambient proof
uses unrestricted candidate quantification via `RawTyped`; it does **not**
establish the finite-ID or Π¹₁-CA₀ object-theory bounds in Theorem 6.1.
`Accessibility.Tagged.leastSlice` proves the grouping of disjoint tagged
accessibility rows at the predicate level, not their derivability in ID.

## Conventional Buchholz finite cuts (Article 6 §§3–4)

`BuchholzSyntax` defines the actual finite-index words of principal
terms, legal comparison, (F_i) and (G_i) generators. Its proofs
check the generator inclusions, nested-generator implication and
size decreases used in the row construction.
`DecreasingWords` proves lexicographic induction for nonincreasing
finite words over any well-founded alphabet.
`BuchholzRows` constructs the actual least guarded accessibility rows
(W_i), checks closure and leastness, and proves legality of the towers
(B(m,k)=D_m^k0) and cuts (D_0B(m,k)).
`BuchholzWords` handles finite ordered sums of principal slices and
their sorted words. `BuchholzCuts` proves `N_wf`, the simultaneous
row lemma `N_allrows`, `internal_N`, and the resulting exact
`finiteCutWF`. The additional `collapsedTowerCofinal` theorem checks
syntactic cofinality of these cuts below (D_0D_{m+1}0), and
`freshCutWF` checks that whole cut's ambient comparison.

These are genuine kernel-checked host mathematical proofs of the
finite-cut induction, not merely imported ordinal bounds. They do
**not** yet establish encoded finite first-order (ID_m) derivability,
classical ordinal valuation by (psi_0), extraction to addressed
readers, or Appendix A's finite-ID proof normalization and labelling.

## Typed row realizers

`RowReaders.closureTyped` and `leastnessTyped` verify the actual
De Bruijn closure and leastness λ/Λ terms from Article 6 §4 in the
parameter-free language; no new runtime constructor is added.
`RowRealizability` supplies deterministic addressed big-step semantics
with arbitrary total primitive dispatcher, including numerical recursion.
The theorems `closureReal` and `leastnessReal` prove semantic realization
for all answer predicates, indexed candidate families and stable
formula substitutions. The same module checks the logical stability
terms `stBotReal`, `stJReal`, `stArrowReal`, and `stNumReal`
against the typed terms of `RowReaders`. These are the concrete row-rule
and stability cases, not yet a compiler for every finite ID derivation.
Chronological read service and full cofinal extraction are separate.

## Literal first-order row derivations

`ObjectID.Formula` is finite first-order implicational/universal
syntax with variable and numeral arguments. `ObjectID.Derives` is a
natural-deduction derivability relation on that syntax; its structural
numerical-variable shift is a fixed operation. `rowSubset`,
`rowProgress` and `rowTI` construct actual finite derivations from
specified leastness instances, not from semantic accessibility.
This is a checked logical fragment needed by the finite-ID source
argument, not yet a complete arithmetic ID proof calculus or a full
derivation of the finite cut in that theory.

## Actual proof data and grade-clean chronological translation

`ObjectIDSemantics.derivesSound` (namespace `ObjectID`) verifies
the first-order logical derivability relation over arbitrary model
carriers and numeral interpretations. `ObjectIDCompiler.Proof` is
finite data with computable context-index selection. `Proof.compile`
recurses over those data and produces actual reader terms;
`Proof.compileTyped` and `Proof.compileReal` check typing and semantic
realization from compatible realizing environments. `ProofData.rowTI`
constructs a finite proof term for the row induction derivation, and
`ProofData.rowTIReader` compiles it directly, not by proof search.

`ChronologicalCPS` contains the actual CBV state-and-abort translation
and proves V-level preservation, type substitution and reader typing.
`ChronologicalLevel` defines the full per-derivation finite level
guard; `translateLevelTyped` proves every inserted type fits the
original level. `ChronologicalService` defines the actual level-zero
read service, lazy two-branch conditional, immediate abort, and final
fill continuation; `chronologicalLevelTyped` checks the complete
translated syntax at the original grade. `StreamSemantics.evalTrace`
connects terminating big-step evaluations to all actual physical
reader microsteps and numerical draw labels.

The coding adapter checks complete chronological simulation. The positive finite-cut induction formula now has a materialized reader compiler; the separate connection to the addressed failure predicate is not yet asserted.

## Countable conventional Buchholz union

[BuchholzFiniteUnion.lean](ParameterFreeReaders/BuchholzFiniteUnion.lean)
proves global well-foundedness for every legal countable word below
D₁0 with arbitrary finite indices, by its occurrence in a finite
fresh-marker cut. Each fresh-marker cut has its own natural cofinal
tower sequence. Limit words and successors are characterized in the
intrinsic syntax. The [coding adapter](coding-adapter/ParameterFreeReadersCoding/BuchholzFiniteUnion.lean)
provides exact PR recognition and comparison, plus a computable
increasing cofinal sequence at every nonzero limit by code scanning.

The materialized first conventional-cut reader is in `FuelInduction` and the coding adapter. It is a grade-zero actual failure-stream instance. Positive finite-index cut induction formulas are now realized by the coding adapter described below; their addressed failure-stream specialization is separate.


## Positive finite Buchholz cut induction reader

The coding adapter's [RNAllRows](coding-adapter/ParameterFreeReadersCoding/RNAllRows.lean) implements `ObjectID.finiteCutTIProgram (m k : Nat) (hm : 0<m) (P : Formula)`, returning a computed `RowProgram m (transfinite (finiteCutFormula m k) orderTemplate P)`. The checked `finiteCutTIProgramLevel` and `finiteCutTIProgramReal` statements verify the literal reader's grade and realization under every answer candidate and numeric valuation of the concrete m-row interpretation.

The compiler constructs explicit finite source proofs, actual primitive-recursive arithmetic witnesses, numerical induction terms, and executable finite proof rosters. `WordTI.wordTISchemaLevel/Real` lifts a single explicit principal induction instance to native legal words. The principal-sector and `RNInduction` modules recursively combine the actual earlier row readers and the preceding cut. `RNAllRows` uses actual code-size strong numerical induction and row closure to obtain the internal generator conditions, then `FinalCutProgram` closes the genuine finite cut.

There is no assumed TI, ordinal rank, or well-foundedness proof in the constructor. The arithmetic graph and witness correctness are proved in Lean; no claim is made that every arithmetic theorem has been recoded as a literal PA derivation. The indexed first-failure stream specialization, positive-cut actual query rank, and whole-hierarchy cofinal calibration are separate obligations. The existing grade-zero `OmegaCut.omegaCutProgram` and conventional finite-union results are unchanged.

## Exact positive finite-cut query ranks

For every positive finite level and cut parameter, the actual finite row proof compiler now constructs a closed typed chronological first-failure reader on the primitive-recursive Buchholz presentation. The proof program is unchanged by the addressed vocabulary extension: its arithmetic primitive slots are immutable, its numerical witnesses retain exactly the original syntax, and the new equality predicate records the decoded oracle reply. No well-foundedness or rank premise is needed by the reader constructor.

The rank adapter proves exact actual draw-prefix trees, exact query ranks, and their least upper bounds at each finite level and across the entire conventional finite-index countable union. See the coding and rank adapter README files. This formalizes the lower-bound construction of Article 6; the conventional identification of the union with `ψ₀(Ωω)`, the global all-reader upper bound at that ordinal, and arbitrary finite-ID proof-to-label extraction remain separate mathematical statements.

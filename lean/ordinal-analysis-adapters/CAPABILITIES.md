# Capability catalogue

The [granular capability matrix](GRANULAR_MATRIX.md) is now the primary index: each row is one exact, separately instantiable Lean contract, with compact links to scoped evidence. The old aggregate witnesses below remain useful for consumers and API compatibility, and projection lemmas recover their individual fields.

For an individual explanation and exact Lean declaration for each of the 214 canonical contracts, use the [complete capability guide](CAPABILITY_GUIDE.md).

The structures below are independent contracts, not a mandatory checklist for every ordinal analysis. A theory can have several analyses using different source calculi, ordinal presentations, runtimes, and verification bases. A witness is an actual value of the specified Lean structure, or separately cited mathematics matching its hypotheses. Do not infer one contract from a similarly named theorem.

All individually scored capability IDs now use the single prefix `OrdinalAnalysis.Capability.`, followed by a descriptive domain and name. For current evidence, canonical source anchors and operational dictionaries use the [granular matrix](GRANULAR_MATRIX.md). Historical composite implementation records and metadata below retain their original API names solely for compatibility; they are not additional individually scored rows.

## Ordinal representation

| Lean capability ID | Definition and purpose |
|---|---|
| [Order](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Supplied type of codes, legality predicate and comparison. A traditional notation, program, graph clock or other representation can fill this input. Merely constructing it does not prove well-foundedness. |
| [Notation.WellFoundedSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L13), [Reduction.RootedAccessibility](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L17) | No infinite descent through legal codes; or accessibility of a specified initial state, weaker than global well-foundedness. |
| [DecisionOps](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [CodeEncoding](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [ArithmeticDecision](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.TypedNumericalOrder](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Exact decidability, round-trip numerical encoding, and literal primitive-recursive program witnesses for legality/comparison. Typed numerical syntax can instead enforce arity. Makes the representation available for weak-theory computation. |
| [Operational.LinearSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Notation.StrictEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L16), [Notation.OrderEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L22), [Notation.CofinalEmbedding](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean#L19) | Transitivity and total comparability of legal codes; exact injective preservation/reflection of comparison; cofinality adds coverage of the target order. Combined with order hypotheses, these compare notations without collapsing distinctions. |

## Source transport and fragment restriction

See the [source transport guide](../ordinal-analysis/TRANSPORT.md) for the data model, generic pullback theorems, and actual executable profile dictionaries. All eleven names are in the canonical `OrdinalAnalysis.Capability.Reduction` namespace and are listed separately in the primary matrix. Forward admission, reflection, exact inference, judgment injectivity, contradiction preservation, fragment-preserving compilation, terminal lift, normalization reflection, quiet-step retention, reply retention, and contradiction-driver retention are independent claims. A translated proof does not itself assert any of them, and exact calibration and base-theory proofs are separately witnessed.

## Derivations, programs and reductions

| Lean capability ID | Definition and purpose |
|---|---|
| [Derivation.ProofTransformation](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L12), [Derivation.ProofExistence](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L15), [Derivation.ProofFamily](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L21) | Construct target data with correctness; or prove existential output/accepted-proof families. An existential proof furnishes no executable data constructor. |
| [CheckedCompiler](../ordinal-analysis/OrdinalAnalysis/Compilation.lean), [Operational.SourceSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Exact source admission with a checker, and a partial, source-indexed compiler defined precisely on admitted inputs whose returned output is correct for that same input. |
| [Operational.CompilationSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.CorrespondenceSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Admitted sources compile to typed programs and initial states; concrete machine updates implement the declared labeled steps, and conversely. Real replies belong to the right waiting port, are legal, and are consumed exactly once. |
| [Operational.ProgressSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.CertificateSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.OperationalSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | A valid run can take a quiet step, await a legal query reply or finish with a normal proof of the same judgment. The invariant is initialized and maintained; contradiction sources cannot finish successfully. The aggregate operational spec combines these properties. |
| [Reduction.DescentSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L14), [Operational.RankSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Assign and strictly decrease legal ordinal codes at each specified step. External well-foundedness is a separate condition, needed to infer termination. |
| [Operational.DriverSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Reduction.TerminalZero](../ordinal-analysis/OrdinalAnalysis/Capability/Reduction.lean#L20) | A specified contradiction driver follows actual selected machine transitions; an optional terminal-zero law requires the least ordinal code at successful finish. |
| [Operational.GentzenSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | An actual source proof edit is tied to a nonempty valid labeled history, preserves the inferred sequent, and supplies an edit whenever one is owed. Stronger than existence of a cut-free derivation of the same sequent. |

## Numeric and weak-base realization

| Lean capability ID | Definition and purpose |
|---|---|
| [NumericABI](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.MachineEncoding](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Independently specified program notation and interpreter, and injective encodings at relevant source/runtime boundaries. Interface data, not correctness theorems. |
| [Realization.FunctionRealization](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L13), [Operational.NumericalSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.NumericDriver](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | The actual functions (compile, initialize, view, update, quote, compare, and chosen driver when supplied) have checked numerical program codes and exact denotations. A total host-language function is not automatically primitive recursive. |
| [Realization.PredicateRealization](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L16), [Realization.PrimitivePredicate](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L22), [Realization.PrimitiveFunction](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L25), [Realization.AritySpec](../ordinal-analysis/OrdinalAnalysis/Capability/Realization.lean#L19) | Literal numerical predicate/function symbols are accepted, have the claimed arity, and compute the exact specified truth test/output. |
| [Derivation.ObjectProof](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean#L18), [Operational.WeakBasePresentation](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.WeakBaseSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Independently fixed weak-base formula and proof checker, and actual accepted object proof of that formula; e.g., a literal PRA derivation of a numerical descent assertion, rather than a theorem in Lean's ambient logic. |

## Strength and sharpness

| Lean capability ID | Definition and purpose |
|---|---|
| [Operational.UpperCalibration](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Maps legal codes below an independently supplied ceiling and preserves strict descent. It may overestimate the theory's actual strength. |
| [Operational.ExactCalibration](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Calibration.SupremumCalibration](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L13) | Excludes larger attained strengths and gives cofinal actual source realizations; or directly characterizes an exact supremum via equality of upper-bound cuts. Rank equivalence instead of equality of codes suffices in a preorder. |
| [Calibration.RankEquivalence](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L16), [Calibration.CutExhaustion](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean#L19) | Mutual rank comparison and exhaustion of every position below a ceiling by actual representatives. They do not themselves provide a computable exact-rank extractor. |
| [Calibration.ExactRankSelector](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean) | Actual selection map from independently specified legal names to admitted programs, exact rank equivalence, and parameterized realization evidence. Host data, deterministic interpreted recursive code, a specified numerical ABI, or an object-certified code can use the same contract. Cut exhaustion and cofinality do not supply such a map or code. |
| [Operational.LimitSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | An actual limit query has legal children produced by machine updates, increasing and cofinal in the independently specified ordinal interpretation. Notation fundamental sequences are related, but this contract additionally requires actual runtime children. |

## Quantitative and independence applications

| Lean capability ID | Definition and purpose |
|---|---|
| [Strength.WitnessBound](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L11) | Each accepted sentence in a specified class has witnesses bounded by a parameter from a given family. Useful for provably total function classification; no primitive-recursive extractor implied by this proposition. |
| [Operational.AccountingSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.HistoryAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Bounds the chosen cost of actual admitted traces or histories as a function of input. The count is tied to execution rather than inferred merely from rank. |
| [Operational.SharpAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.SharpHistoryAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Every asserted upper bound is attained by an admitted trace/history. Sharpness is an extra property, depending on resource convention. |
| [Strength.IndependenceSpec](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean#L14) | For the exact sentence and fixed model semantics, truth and both non-provability and non-refutability in the specified theory. Assumptions, particularly soundness, must be stated. |
| [Registry.Entry](../ordinal-analysis/OrdinalAnalysis/Registry.lean) | Registers a named theory/analysis together with a typed witness, not an unsupported Boolean status. |

## Reading the matrix responsibly

- A well-founded representation plus exact ordinal calibration need not provide an effective order embedding, a runtime, or an internal derivation in a weak base.
- A proof of existence in Prop is not automatically materialized data. Even a function in Type can be noncomputable in Lean; numerical realization and actual execution are distinct evidence.
- Different classical analyses may fill different contracts. Cite a theorem at its actual scope, rather than every checkmark a familiar theory might plausibly support. Literature evidence and a reusable Lean instance should be visibly separated.
- A protocol-specific capability can be not applicable to conventional ordinal notation. It is inappropriate to call PA's classical analysis incomplete merely because it does not implement the particular graded-clock query or wallet protocol.

## Additional contracts (theory-neutral extension)

These contracts add more precise ways to compare analyses. They are **optional, separately evidenced**, and do not define ordinal analysis by a universal checklist. The objects and predicates mentioned in their types are supplied before the witness. A missing adapter entry means that the particular contract has not been instantiated, not that the mathematical question is unsolved.

| Lean capability ID | Exact scope |
|---|---|
| [Justification.RelativeWellFoundedness](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L10), [NamedBase](../ordinal-analysis/OrdinalAnalysis/Justification.lean), [Justification.BaseSoundness](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L24), [Justification.FormulaMeaning](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L31) | Host implication from a separately fixed principle to well-foundedness of the same legal comparison; named object syntax/proof checker, explicit interpretation/soundness and exact meaning of separate formulas. No object proof follows merely from the host implication. |
| [Justification.ObjectRelativeWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L47), [Justification.ObjectWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L56), [Justification.BaseImplication](../ordinal-analysis/OrdinalAnalysis/Justification.lean#L40) | An accepted object derivation of the fixed implication, or of the stronger unconditional WF formula. The semantics of the two named formulas and the exact order are part of the dependent contract. Neither an implication certificate nor its host transfer proves the premise. `ObjectRelativeWF.toHost` and `ObjectWF.toHost` explicitly require soundness. |
| [RuleFamily](../ordinal-analysis/OrdinalAnalysis/Families.lean), [Reduction.AllLegalFamily](../ordinal-analysis/OrdinalAnalysis/Families.lean#L25) | Independently specified index, root, legal states and child relation; root legality, closure under every move, and well-foundedness of every legal state at that index. This is stronger than exhibiting a chosen terminating driver. |
| [Resource.StaticWidth](../ordinal-analysis/OrdinalAnalysis/Families.lean#L45), [Reduction.ResourceReduction](../ordinal-analysis/OrdinalAnalysis/Families.lean#L53) | Resource statistic fixed on source proofs, width bounded by a function of that statistic, launch in the selected family and inclusion of all specified reduction steps from legal states. `ResourceReduction.terminates` transfers all-legal accessibility to the reduction. No unspoken restriction on source proof length is imposed. |
| [Reduction.StructuralRestriction](../ordinal-analysis/OrdinalAnalysis/Families.lean#L84), [Calibration.RestrictionBenchmark](../ordinal-analysis/OrdinalAnalysis/Families.lean#L95) | Explicit subfamily of legal states and moves; exact recursive rank of its roots and equality of the upper-bound cuts with a separately nominated benchmark. The mathematical definition of the restriction and comparison with an independently known ordinal remain essential. |
| [Notation.FundamentalSequence](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L11) | A traditional increasing cofinal sequence strictly below each nominated limit code. Unlike Operational.LimitSpec it need not be a runtime question or actual machine transition. |
| [Notation.NotationOperation](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L22) | Exact partial realization of a separately interpreted conventional ordinal operation (e.g. successor, addition, exponentiation or collapse). Its domain and semantic value are fixed independently; no automatic closure of a notation cut is assumed. |
| [Calibration.RankRecursion](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L33), [Calibration.ExactRankMap](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L40), [Notation.OrderIsomorphism](../ordinal-analysis/OrdinalAnalysis/Notation.lean#L72) | Exact upper-bound recursion for every immediate child; mutual pointwise rank comparison across mapped states; bijective strict order embedding of legal carriers. `RankRecursion.unique` and `OrderIsomorphism.exactRanks` prove equality with the explicit hypotheses on well-foundedness and monotone successor, not merely on cofinal suprema. |
| [Derivation.UniformProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L12), [Realization.NumericProofFamily](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L43), [Realization.RawFunctionRealization](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L25) | Proof data producer for each independently given formula, checked numerical program reproducing it on canonical raw indices, specified rejected output on malformed input. Canonical encodings ensure actual numerical output can be decoded (`RawFunctionRealization.readback`). A Type-valued function alone makes no executable or PR claim. |
| [Realization.PairDecoding](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L57), [Realization.RawArithmeticDecision](../ordinal-analysis/OrdinalAnalysis/Realization.lean#L65) | Exact all-natural-code numerical legality/comparison bits, requiring legality of both components and a canonical pair decoder. Malformed pairs and illegal codes are rejected with zero; `toArithmeticDecision` recovers the existing image-of-encoding contract. |
| [ReadingProblem](../ordinal-analysis/OrdinalAnalysis/Strategies.lean), [Strategy.StrategyRanks](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L47), [Strategy.StrategyOptimality](../ordinal-analysis/OrdinalAnalysis/Strategies.lean#L55) | Fixed oracle/problem/request types, all deterministic strategy functions, correct terminal answers along each actual oracle conversation, and actual consistent transcript tree. Rank recursion and well-foundedness tied to that tree. Optimality is against **all** correct strategies, not just a supplied compiler or computable readers. The oracle type and request model fix the task. |
| [Registry.Profile](../ordinal-analysis/OrdinalAnalysis/Profiles.lean), [Registry.ProfileEntry](../ordinal-analysis/OrdinalAnalysis/Profiles.lean) | A named profile with one fixed target, plus individually typed evidence whose contract depends on that target. Entries can be Prop or data; no aggregate requiring irrelevant protocols and no Boolean assertions in lieu of proofs. |
| [OrderFunctor](../ordinal-analysis/OrdinalAnalysis/Operators.lean), [Operator.FiniteSupport](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L47), [Operator.WellOrderPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L58), [Operator.DilatorSpec](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L64) | Functor on strict linear orders/embeddings, identity and composition, natural finite support with exact range law, and preservation of well-foundedness. Mathematical WOP, not an automatically provable object WOP. |
| [Operator.FunctorEmbedding](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L69), [HigherOperator](../ordinal-analysis/OrdinalAnalysis/Operators.lean), [Operator.HigherFiniteSupport](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L116), [Operator.HigherWellOrderPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L129), [Justification.ObjectDilatorPreservation](../ordinal-analysis/OrdinalAnalysis/Operators.lean#L135) | Natural embeddings between order functors, higher functorial operator, optional higher finite-support/range law over independently fixed test orders, preservation of dilators, and an exact named-base implication for the applied operator. The last uses fixed formulas and interpretation, with no assumption that the input dilator principle is already proved. These are ingredients relevant to ptykes, not a definition of every published ptyx variant or a solution to recursion-on-ptykes. |

### Sanity checks and limitations

The generic proofs and examples are in [Examples.lean](../ordinal-analysis/OrdinalAnalysis/Examples.lean), with [CapabilityAudit.lean](../ordinal-analysis/CapabilityAudit.lean) reporting their axioms. The ordinary sequence $n \mapsto n$ below the distinct $\omega$ code checks the fundamental-sequence contract. The identity order functor has singleton supports and preserves well-orders; the identity higher operator preserves this dilator structure without constituting an ordinal analysis. The countdown family checks every legal state and every move. A tiny numerical successor code decodes to the exact value on accepted raw inputs and to the specified failure on malformed input.

**Why there is no Boolean `notProofListing`.** Suppose a sound recursively axiomatized theory has provable fixed-cut well-orderings closed under finite ordered sums. For each natural $d$, let $L_d$ be the sum of the well-orderings with accepted proof codes at most $d$, in their enumeration order. The sum is itself provably well-founded: it has finitely many provable blocks. Every individually certified order is included as a block in a later $L_d$. Thus the ranks of the $L_d$ attain the same supremum in the sense of cofinal upper-bound cuts. The proof `boundedListingCalibration` isolates this observation (transitivity, the certified family, finite-list upper bounds, and coverage). Even `constantCalibration` satisfies the unqualified abstract calibration contract. The exact-check and separate accepted-proof-family facts do not eliminate this construction. Conversely, positive structural restriction and independent benchmark evidence may show why a particular analysis is informative. There is **no formal criterion of naturalness** in this library.

`ceilingNotAttained` separately proves the elementary obstruction: if the ranks of provable orders are bounded by an exact ceiling and the accepted ranks are closed under strict successor, that ceiling cannot itself be provable. An object-WF proof in a stronger named base, or a relative proof subject to a principle, is a different claim.

## Derivation semantics, explicit proofs and granular projections

The theory-neutral core also exposes `OrdinalAnalysis.Calculus`,
`CalculusSemantics` and [Capability.Derivation](../ordinal-analysis/OrdinalAnalysis/Capability/Derivation.lean).
They independently identify formula, judgment and proof types, the chosen
closed-judgment encoding, exact checker directions, soundness relative to a
specified implicit host derivability predicate, and soundness relative to
quantified model semantics. HostCompleteness is a **stated completeness
theorem** from the specified predicate to existence of accepted concrete
object proof codes; SemanticCompleteness is the instance whose predicate
is validity in the nominated class of models. Neither follows from a Lean
theorem or from the name of the base. `HostReification.ofCompleteness` is
explicitly noncomputable classical choice. An actual data reifier consumes
a supplied host evidence type, while its NumericReification requires a
fixed numerical program and correct raw encodings. LiteralProofExists
and a materialized ObjectProof are separate.

The syntax-calculus comparison is independently parameterized by source
and target judgments and the map between them. SyntacticPreservation,
SyntacticReflection, FragmentConservation, SyntacticProofTranslation,
NumericProofTranslation and the formula/judgment semantic preservation
and reflection clauses are separate. `syntacticPreservation_of_host`
states the exact source soundness, host transfer and target completeness
hypotheses needed to mediate syntactic derivability via host judgments.

[EffectiveComparison](../ordinal-analysis/OrdinalAnalysis/EffectiveComparison.lean)
separates host-existential embeddings and decreasing label assignments,
actual recursive-machine realizations and checked total numeric syntax
codes, including all-raw variants. It takes a named computation model
with a possibly partial halting graph and a separate determinism property.
A numerical language must have an explicit NumericalMachineTranslation
before a checked code in it is claimed computable in that external model.
No comparison of scalar ranks, even exact rank equality, implies any
effective embedding or descent labeling.

[Capability umbrella](../ordinal-analysis/OrdinalAnalysis/Capability.lean) exposes the
individual clauses of the older composites, fixed to the relevant data.
Legal and comparison checks, compiler typing and entry, runtime correspondence
directions, reply wait/ownership/legality/freshness/consumption/preservation
and coverage, invariant initialization/preservation, terminal normalization
and sequent preservation, contradiction exclusion, actual local edit and
nonempty trace, rank legality and strict descent, exact upper calibration
and cofinal attainment, each genuine limit child property, per-function
numeric implementations, accounting upper bounds and attainment, family
root/closure/WF/static width, structural restriction and exact benchmark,
fundamental-sequence clauses, order-functor support/identity/composition
laws, and arbitrary strategy correctness/rank/lower-bound requirements
can each be filled separately. Projection lemmas avoid duplication where
old aggregate evidence is available. Certain basic aggregates can be
reassembled from their distinct clauses.

The catalogued [matrix](GRANULAR_MATRIX.md) normalizes the **applicable
numerical weak-base comparison to literal first-order PRA** with stated
presentation and formulas; stronger-base, second-order-WO and relative
principle statements take their own parameters and are not credited as
PRA descent. No new concrete theory instance is asserted merely because
a new contract or projection has been added. The checked granular
adapter declarations are linked individually in the matrix.

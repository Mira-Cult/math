# Capability catalogue

The structures below are independent contracts, not a mandatory checklist for every ordinal analysis. A theory can have several analyses using different source calculi, ordinal presentations, runtimes, and verification bases. A witness is an actual value of the specified Lean structure, or separately cited mathematics matching its hypotheses. Do not infer one contract from a similarly named theorem.

See the [theory × analysis matrix](README.md) for current evidence. Names starting with Operational are in the namespace OrdinalAnalysis.Operational; other names are in OrdinalAnalysis.

## Ordinal representation

| Lean capability ID | Definition and purpose |
|---|---|
| [Order](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Supplied type of codes, legality predicate and comparison. A traditional notation, program, graph clock or other representation can fill this input. Merely constructing it does not prove well-foundedness. |
| [WellFoundedSpec](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.RootedAccessibility](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | No infinite descent through legal codes; or accessibility of a specified initial state, weaker than global well-foundedness. |
| [DecisionOps](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [CodeEncoding](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [ArithmeticDecision](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.TypedNumericalOrder](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Exact decidability, round-trip numerical encoding, and literal primitive-recursive program witnesses for legality/comparison. Typed numerical syntax can instead enforce arity. Makes the representation available for weak-theory computation. |
| [Operational.LinearSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [StrictEmbedding](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.OrderEmbedding](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [CofinalEmbedding](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Transitivity and total comparability of legal codes; exact injective preservation/reflection of comparison; cofinality adds coverage of the target order. Combined with order hypotheses, these compare notations without collapsing distinctions. |

## Derivations, programs and reductions

| Lean capability ID | Definition and purpose |
|---|---|
| [ProofTransformation](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [ProofExistence](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [ProofFamily](../ordinal-analysis/OrdinalAnalysis/Calibration.lean) | Construct target data with correctness; or prove existential output/accepted-proof families. An existential proof furnishes no executable data constructor. |
| [CheckedCompiler](../ordinal-analysis/OrdinalAnalysis/Compilation.lean), [Operational.SourceSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Exact source admission with a checker, and a partial, source-indexed compiler defined precisely on admitted inputs whose returned output is correct for that same input. |
| [Operational.CompilationSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.CorrespondenceSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Admitted sources compile to typed programs and initial states; concrete machine updates implement the declared labeled steps, and conversely. Real replies belong to the right waiting port, are legal, and are consumed exactly once. |
| [Operational.ProgressSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.CertificateSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.OperationalSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | A valid run can take a quiet step, await a legal query reply or finish with a normal proof of the same judgment. The invariant is initialized and maintained; contradiction sources cannot finish successfully. The aggregate operational spec combines these properties. |
| [DescentSpec](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.RankSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Assign and strictly decrease legal ordinal codes at each specified step. External well-foundedness is a separate condition, needed to infer termination. |
| [Operational.DriverSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.TerminalZero](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | A specified contradiction driver follows actual selected machine transitions; an optional terminal-zero law requires the least ordinal code at successful finish. |
| [Operational.GentzenSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | An actual source proof edit is tied to a nonempty valid labeled history, preserves the inferred sequent, and supplies an edit whenever one is owed. Stronger than existence of a cut-free derivation of the same sequent. |

## Numeric and weak-base realization

| Lean capability ID | Definition and purpose |
|---|---|
| [NumericABI](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.MachineEncoding](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Independently specified program notation and interpreter, and injective encodings at relevant source/runtime boundaries. Interface data, not correctness theorems. |
| [Operational.FunctionRealization](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.NumericalSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.NumericDriver](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | The actual functions (compile, initialize, view, update, quote, compare, and chosen driver when supplied) have checked numerical program codes and exact denotations. A total host-language function is not automatically primitive recursive. |
| [Operational.PredicateRealization](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.PrimitivePredicate](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.PrimitiveFunction](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.AritySpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Literal numerical predicate/function symbols are accepted, have the claimed arity, and compute the exact specified truth test/output. |
| [ObjectProof](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [Operational.WeakBasePresentation](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.WeakBaseSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Independently fixed weak-base formula and proof checker, and actual accepted object proof of that formula; e.g., a literal PRA derivation of a numerical descent assertion, rather than a theorem in Lean's ambient logic. |

## Strength and sharpness

| Lean capability ID | Definition and purpose |
|---|---|
| [Operational.UpperCalibration](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Maps legal codes below an independently supplied ceiling and preserves strict descent. It may overestimate the theory's actual strength. |
| [Operational.ExactCalibration](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [SupremumCalibration](../ordinal-analysis/OrdinalAnalysis/Calibration.lean) | Excludes larger attained strengths and gives cofinal actual source realizations; or directly characterizes an exact supremum via equality of upper-bound cuts. Rank equivalence instead of equality of codes suffices in a preorder. |
| [RankEquivalence](../ordinal-analysis/OrdinalAnalysis/Calibration.lean), [CutExhaustion](../ordinal-analysis/OrdinalAnalysis/Calibration.lean) | Mutual rank comparison and exhaustion of every position below a ceiling by actual representatives. They do not themselves provide a computable exact-rank extractor. |
| [Operational.LimitSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | An actual limit query has legal children produced by machine updates, increasing and cofinal in the independently specified ordinal interpretation. Notation fundamental sequences are related, but this contract additionally requires actual runtime children. |

## Quantitative and independence applications

| Lean capability ID | Definition and purpose |
|---|---|
| [WitnessBound](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | Each accepted sentence in a specified class has witnesses bounded by a parameter from a given family. Useful for provably total function classification; no primitive-recursive extractor implied by this proposition. |
| [Operational.AccountingSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.HistoryAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Bounds the chosen cost of actual admitted traces or histories as a function of input. The count is tied to execution rather than inferred merely from rank. |
| [Operational.SharpAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean), [Operational.SharpHistoryAccounting](../ordinal-analysis/OrdinalAnalysis/Operational.lean) | Every asserted upper bound is attained by an admitted trace/history. Sharpness is an extra property, depending on resource convention. |
| [IndependenceSpec](../ordinal-analysis/OrdinalAnalysis/Spec.lean) | For the exact sentence and fixed model semantics, truth and both non-provability and non-refutability in the specified theory. Assumptions, particularly soundness, must be stated. |
| [Registry.Entry](../ordinal-analysis/OrdinalAnalysis/Registry.lean) | Registers a named theory/analysis together with a typed witness, not an unsupported Boolean status. |

## Reading the matrix responsibly

- A well-founded representation plus exact ordinal calibration need not provide an effective order embedding, a runtime, or an internal derivation in a weak base.
- A proof of existence in Prop is not automatically materialized data. Even a function in Type can be noncomputable in Lean; numerical realization and actual execution are distinct evidence.
- Different classical analyses may fill different contracts. Cite a theorem at its actual scope, rather than every checkmark a familiar theory might plausibly support. Literature evidence and a reusable Lean instance should be visibly separated.
- A protocol-specific capability can be not applicable to conventional ordinal notation. It is inappropriate to call PA's classical analysis incomplete merely because it does not implement the particular graded-clock query or wallet protocol.

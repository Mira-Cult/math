# Seven dimensions of an ordinal analysis

An ordinal analysis is more than a number, and not every analysis needs
to supply every conceivable property. The following seven dimensions are
a way to describe what a particular analysis actually gives us. The
[capability matrix](GRANULAR_MATRIX.md) then answers detailed questions
without treating a whole dimension as one yes/no checkbox.

| Dimension | The question it answers | Representative reusable Lean interfaces |
|---|---|---|
| 1. **Notation and operations** | What are the ordinal expressions, how are they compared, and what can we compute with them? | [OrdinalNotation](../ordinal-analysis/OrdinalAnalysis/Notation.lean), [WellOrderedNotation and EffectiveWellOrderedNotation](../ordinal-analysis/OrdinalAnalysis/VerifiedNotation.lean), [fundamental sequences and operations](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean), [open terms and contexts](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean) |
| 2. **Intrinsic ordinal structure** | What structural laws, operations and closure constructions explain the order independently of enumerating the target theory's proofs? | [OrderFunctor, DilatorSpec, higher operators](../ordinal-analysis/OrdinalAnalysis/Operators.lean), [IntrinsicOperatorGeneration and AutonomousCalibration](../ordinal-analysis/AUTONOMOUS.md) |
| 3. **Exact calibration** | What is the proof-theoretic strength, and do the upper and lower comparisons meet? | [SupremumCalibration, CutExhaustion](../ordinal-analysis/OrdinalAnalysis/Calibration.lean), [ExactRankSelector and pointwise maps](../ordinal-analysis/OrdinalAnalysis/Capability/Calibration.lean), [ExactCalibration](../ordinal-analysis/OrdinalAnalysis/Operational.lean) |
| 4. **Proof transformation and descent** | Can we turn an actual derivation into a reduction or ordinal assignment? What steps are covered and what normal form is reached? | [CheckedCompiler](../ordinal-analysis/OrdinalAnalysis/Compilation.lean), [ProofTransformation and DescentSpec](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [OperationalSpec, GentzenSpec](../ordinal-analysis/OrdinalAnalysis/Operational.lean) |
| 5. **Formal justification** | In exactly which theory can we prove the relevant reduction or well-foundedness assertion? What independent principles remain assumptions? | [NamedBase, ObjectWF, ObjectRelativeWF](../ordinal-analysis/OrdinalAnalysis/Justification.lean), [LiteralArithmeticDescent](../ordinal-analysis/OrdinalAnalysis/Derivations.lean) |
| 6. **Uniformity and transfer** | Does the same construction work across fragments, larger theories and alternative representations, including a uniform union? | [UniformTheoryHierarchy and InitialSegmentExhaustion](../ordinal-analysis/OrdinalAnalysis/Autonomous.lean), [family and restriction contracts](../ordinal-analysis/OrdinalAnalysis/Families.lean), [source transport](../ordinal-analysis/TRANSPORT.md), [strict embeddings and isomorphisms](../ordinal-analysis/OrdinalAnalysis/Notation.lean) |
| 7. **Mathematical consequences** | Can the analysis yield consistency, reflection, independence, bounds on witnesses or optimality of strategies? | [WitnessBound and IndependenceSpec](../ordinal-analysis/OrdinalAnalysis/Spec.lean), [strategy ranks and optimality](../ordinal-analysis/OrdinalAnalysis/Strategies.lean), [strength contracts](../ordinal-analysis/OrdinalAnalysis/Capability/Strength.lean) |

The dimensions overlap. For example, an exact selector involves
calibration, computation and transfer; proving the selector correct
in PRA adds a formal-justification result. They are not seven
disjoint categories of declarations.

## Reading an interface

A mathematical capability specifies a particular property together with its
parameters. Some have data, such as an ordinal assignment or a proof
compiler; others are propositions about previously chosen data. An
**interface** can bundle several coherent witnesses when they are routinely
used together. For example, `EffectiveWellOrderedNotation N ABI` extends
`WellOrderedNotation N`, so code that just needs the latter can use an
effective instance automatically. The [Provides API](../ordinal-analysis/OrdinalAnalysis/Adapters.lean)
can carry any individual contract through local typeclass inference, or
callers can pass the evidence explicitly. Multiple presentations and
implementations are supported; their precise parameters are not inferred
from a theory name.

Realization (host proof, general recursive code, primitive-recursive code,
object-certified implementation) and the choice of formal base are
cross-cutting parameters. A mathematical result does not become an
effective algorithm simply by being expressed as Lean data. Conversely,
an executable comparison is not automatically a proof that the ordering
is well-founded.

The scope of any checked theorem should be read using the exact
[capability declaration](CAPABILITY_GUIDE.md) and
[mathematical comparison matrix](MATHEMATICAL_MATRIX.md). Not scoring a
particular optional interface is not an assertion that its mathematical
result is false or unknown.

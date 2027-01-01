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

## Stress tests for capability definitions

A capability can be valid even when a deliberately uninformative
construction satisfies it. A listing of certified well-orders, for
example, can have exact calibration. Its defect concerns independent
generation and explanatory structure, not the equality of suprema.
The following tests separate the mathematical dimensions rather than
treating naturalness as a new Boolean flag. Article 1, Section 10 of
the [ordinal-analysis edition](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/01-methodology/manuscript.tex)
gives the mathematical definitions and arguments.

| Dimension | What the major contracts should fix | Degenerate or impossible test | Additional evidence to distinguish the intended use |
|---|---|---|---|
| Notation and operations | Legal domain; well-order; exact comparison and ordinary value interpretation; substitution; designated limit class and below/cofinal fundamental sequence | Arbitrary orbit values can encode halting; even a known PR order type need not permit recognition of all limits | Exact executable operation on the nominated legal syntax; designated-limit completeness only if independently proved |
| Intrinsic ordinal structure | Actual independent grammar and comparison; finite supports and exact image; naturality and normality; least closure; exact expansion in a nominated basis | Lookup, hidden Veblen seed, one full trace per positive arity with arbitrary hidden arity comparison, indistinguishable finite diagrams | Trace-comparison law derived from stated structural operators; independent WOP; natural restrictions with calibrated benchmarks. No universal finite-observation or decidable naturalness test |
| Exact calibration | Fixed source-certified upper orders; cofinal lower embeddings on admitted presentations; exact rank realization; chosen selector in the specified computational class | Proof listing passes calibration; cofinality does not imply pointwise equality or effective selection; total proof-free cut selection on arbitrary recursive indices can diagonalize | Actual proof-directed effective lower maps, rank-exact maps where meaningful, independent structural evidence; source proof of each fixed cut, not of the whole ceiling |
| Proof transformation and descent | Exact admission and judgment meaning; source/target step relations; actual proof compiler and strict labels; normal forms and output | Empty admission domain makes soundness vacuous; same rank and coarse length can hide a noncomputable translation; selected surrogate reductions may omit original steps | Exact source checker, proof output and coverage, actual decrease on every nominated step, explicit relation between private and visible moves |
| Formal justification | Target theory versus base; actual formula meaning; literal derivation or relative implication; program code and model semantics | Ambient host well-foundedness is not an object proof; assuming the desired WO is circular as an independent justification; uniform internal ceiling proof is obstructed | Named base and original object checker; literal source formula; separate proof of premises; fixed-cut proof family distinct from an internal uniform derivation |
| Uniformity and transfer | Realization class of maps; coherence, exact initial exhaustion; fragment-preserving compiler; proof and judgment transport | Isomorphic recursive orders need not admit effective embeddings; a larger-theory upper bound is not an exact smaller-fragment calibration | Explicit natural and commuting maps, certified domain, preservation and reflection, actual smaller fragment sharpness; external finite-stage uniformity distinct from internal union WO |
| Mathematical consequences | Reflection/consistency direction and fragment; witness and independence theorem; actual optimization metric and demand | Certified-program roster yields reflection and eventual dominance; finite feasibility need not imply global coherence; countdown subdivision changes exact prefix cost without changing WF | Theory-specific adequacy, actual compatible witnesses, independently justified reductions; nominated observation and step unit; optimality over all correct strategies |

Some additional checked controls are useful across several dimensions.

- [Finite trace obstruction](../ordinal-analysis-examples/OrdinalAnalysisExamples/FiniteTraceObstruction.lean):
  no positive certifier restricted to a finite transcript of finite diagrams
  can soundly accept the natural baseline, because a reverse arity tail
  is invisible through its maximum probe size.
- [Uniform selector obstruction](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/UniformSelectorObstruction.lean):
  a general-recursive diagonal self-index contradicts a total selector
  on arbitrary comparator indices, under explicit source-equality and
  acceptance transport premises. This does not rule out proof-directed
  compilers or every partial selector.
- [Reflection and growth controls](../ordinal-analysis-examples/OrdinalAnalysisExamples/ReflectionGrowthAdversary.lean):
  exact generic reflection/growth witnesses, feasibility without coherence,
  and receipt-cost inflation show the limits of those individual contracts.
- [Finite conflict deadline](../ordinal-analysis/OrdinalAnalysis/FiniteConflictDeadline.lean):
  min over hyperedges of maximum first-failure prefix equals max over
  hitting lists of minimum first failure. The one-pass executable
  scan realizes the exact nominated least-witness cost.
- [Countdown metric obstruction](../ordinal-analysis/OrdinalAnalysis/FiniteConflictDelay.lean):
  genuine step subdivision scales the exact measured prefix while
  preserving all intersection well-foundedness conditions.
- [Unsettled-tree rank](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/FiniteConflictRank.lean):
  for a finite conflict family, the exact rank of the unsettled
  prefix tree is the maximum of the constituent descent-tree ranks.
  This is not its Kleene–Brouwer order type or a bound on finite lengths.

For each new capability, give the exact object, quantifier domain,
assumed hypotheses, realization class, and formal base. If a
counterexample satisfies a capability while omitting another useful
property, keep its valid witness and state the missing property as
a separate contract. The complete list of precisely parameterized
declarations is in the [capability guide](CAPABILITY_GUIDE.md);
the [obstruction catalogue](OBSTRUCTIONS.md) records the precise
impossibility hypotheses. A checkmark is not a certification of the
entire dimension, and the number of checkmarks is not a measure of
the mathematical naturalness of an analysis.

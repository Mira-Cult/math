# Arithmetic-model proof of the arrow-only clock upper

The intrinsic restriction and executable history comparator live in
[graded-clocks](../graded-clocks/GradedClocks/ArrowFloor.lean).
This optional arithmetic package proves that the actual comparison
has the least-element property in **every** number model with the
primitive-recursive arithmetic equations and ordinary first-order
induction, allowing free unary predicate parameters.

The proof does not invoke host accessibility as a hypothesis, assume
a well-founded comparison, use higher-sort comprehension, or depend
on the original proof-recoder package.

| Module | Main verified theorem |
|---|---|
| NumericalMachine | Local primitive-recursive execution equations and packed order laws in arbitrary PRA models, using the common packed arithmetic library |
| Candidate | Finite-depth continuation safety and launch from two model-valued induction instances |
| CandidateModel | Exact fixed-width restricted numerical transitions and terminal closure |
| CandidateLocal | Every local candidate equation for the actual clock, including numerical (possibly nonstandard) digits |
| CandidateFormula | The literal finite arithmetic formulas for safety, builds and loops, with exact model meaning and an arithmetical-syntax proof |
| CandidateSignature | All candidate fields instantiated by the actual PR symbols; arithmetic launch |
| ArithInduction | Parameterized strong induction, least witnesses and induction over packed finite words |
| ModelWords | Exact concatenation and actual transition-history scans |
| ModelCones | Literal comparator, invalid-prefix case, least occupied child and defect descent |
| ModelUpper | Model-relative least-element theorem for the full literal padded numeric order |

The endpoint is
`Aperture.Graded.ArrowFloor.Model.modelLeastFormula`. Its formula
`leastF d X` is a concrete `L2Logic.Arithmetized.Relation 0`;
`leastArithmetic` verifies its compiled L2 formula is arithmetic.
Its hypothesis is `FullInduction B`, precisely the first-order
arithmetic-formula induction schema for the assignment of unary
predicates `B`, with arbitrary model-valued numeric parameters.
No assumption of induction over externally supplied arbitrary subsets
occurs.

**Scope.** This is semantic validity in all the indicated arithmetic
models, including nonstandard ones. It is not yet a constructed
accepted object-Hilbert or LK derivation. Accordingly no literal
ACA₀ certificate or unconditional kernel proof of the ε₀ upper
ordinal is claimed here. Ordinary first-order completeness and the
classical ordinal theorem give the mathematical implication. The
separate Mathlib host transfer in `ArrowFloorUpperTransfer` reduces
both physical rank upper bounds to the upper bound on these exact
numeric history types.

Run `lake build` with Lean 4.36.0. All sources are checked with
`warningAsError`; the endpoint axiom audits contain only Lean standard
axioms.

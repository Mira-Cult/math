# A collapsing ordinal notation for finite-order arithmetic

**Mira**

For each finite order of arithmetic, we give a finite ordinal notation defined by a single Bachmann–Howard collapsing operator. Its exact ordinal is the supremum of the primitive-recursive well-orders provable in the corresponding theory. The same syntax handles the union of all finite orders.

The notation is generated from typed functional expressions and their finite-support cost operators. It has no predicates for arithmetic proof search or semantic rank queries. An actual checked proof compiles to a finite ordinal bound; each reduction of its compiled source program can also be assigned a strictly smaller term. These two operations permit the study of particular proofs as well as the overall calibration.

## Result

Write |Z_k| for the supremum of the order types of primitive-recursive linear orders whose well-foundedness full k-th order arithmetic proves, with k ≥ 2. Let g = k − 2, and also allow the master grade ω. We construct a computable term order B_g and a closure-defined function ψ_g on an uncountable argument order with a distinguished final argument τ_g. Then

```math
\mathrm{otp}(B_g)=|Z_{g+2}|=\psi_g(\tau_g),\qquad
\mathrm{otp}(B_\omega)=|Z_\omega|=\psi_\omega(\tau_\omega).
```

Each individual bounded operator cut is provably well-founded at the corresponding finite order, and every provable well-order embeds into the structural positions used by the construction. The proof does not assert that the theory proves well-foundedness of its entire cofinal notation system.

The [mathematical proof](proof.md) gives the structural cost interpretation, the finite-support dilators, the upper and lower cuts, and the single closed collapsing-function expression. We use the computable Bachmann–Howard principle of [Anton Freund](https://arxiv.org/abs/1809.06774v3) and the existing [finite-order arithmetic clock analysis](../arithmetic-clock-calibration/README.md) to calibrate the new notation. Related developments include Arai’s [analysis of Π_N-Collection](https://arxiv.org/abs/2311.12459v4) and Towsner’s [proof-tree ordinal-analysis approach](https://arxiv.org/abs/2403.17922) and [polymorphic ordinal notations](https://arxiv.org/abs/2504.02131v2). Our calibration uses neither proposed identification nor any result from those works; a comparison between the actual notation systems is separate from the equality of the calibrated suprema.

### A uniform proof in third-order arithmetic

For the grade-zero order $B_0$, [a single proof in $Z_3$](uniform-z3-b0.md) establishes well-foundedness of the entire collapsing notation, not just each finite-weight cut. The argument constructs a coherent class of semantic candidate tables and uses it to verify that the real-coded grade-zero operator preserves every countable well-order. The computable Bachmann–Howard principle then applies internally in $Z_3$. The [exact primitive-recursive presentation](uniform-z3-pr-presentation.md) uses canonical finite computation transcripts. A [Lean theorem](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Structural/GradeZeroProjection.lean) verifies the precise grade-zero reduction of the original typing checker to System F syntax, preserving the executable source. The uniform object-theory argument is proved mathematically, rather than emitted as a literal Stock derivation.

## What the ordinal terms look like

The generic syntax has two constructors: natural constants and collapsed trace labels with their finite supports. For a fixed admitted typed operator e, the empty-support label `endpoint e` gives a closed upper bound for its positions. A term `ψ(trace; a₀, …, aᵣ₋₁)` records the trace and the actual smaller ordinal terms filling its support. There is no independent stage number in this syntax.

Comparison first checks whether either term is at most one of the other's supports; otherwise it compares their trace labels with the supplied support comparison. The weight of each operator is just a finite syntactic complexity and determines a finite cut of the notation. It is not an ordinal rank.

### A concrete third-order proof

The set of all well-founded binary relations on the natural numbers, coded as a class of reals, exists by class comprehension. This is a genuinely third-order construction: the literal source checker accepts the proof in Z₃ and rejects it in Z₂. The compiled operator uses specialization grade 1.

For the proof realizer with the supplied constant reply 2, the complete tested source run has 20 states and 19 strict decreases, ending at an empty continuation. A compact view of the successive trace labels is

```text
[1,5] [1,4,5] [1,4,4] [1,4,3]
[1,4,2,5] [1,4,2,4] [1,4,2,3] [1,4,2,2]
[1,4,2,1] [1,4,2,0,1] [1,4,2,0,0] [1,4,1]
[1,4,0,1] [1,4,0,0] [1,3] [1,2]
[1,1] [1,0,1] [1,0,0] [0]
```

These paths are labels inside the actual finite ψ terms, not ordinal ranks. The [example](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Examples/GeneralProofExample.lean) checks the source proof, produces the bound, and evaluates the entire reduction trace. This test is not an independence claim about an arithmetic sentence over Z₂.

### Further worked examples

The [least-closed-class proof and branching higher-kind computation](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Examples/Worked/README.md) illustrate two distinct aspects of the compiler. The first starts with an explicit 285-rule third-order proof containing 21 cuts. The second starts with a typed polymorphic iterator, for which the observer's replies drive nested iterations. Its 162-state constant-reply execution gives 161 strict comparisons of literal collapsing terms, including nonempty supports below one fixed closed endpoint.

## Reader's guide to the Lean formalization

The intrinsic package [CollapsingOrdinals](../../../lean/collapsing-ordinals/README.md) is independent of arithmetic. Its main declarations are:

- **`SingleBH.Config.cutoff`** and **`SingleBH.Config.masterWF`** in [SingleBH.lean](../../../lean/collapsing-ordinals/CollapsingOrdinals/SingleBH.lean): the finite-weight slices are initial segments; given their well-foundedness, accessibility extends to the complete order. The latter is a conditional transfer theorem, not the theorem that each slice is provably well-founded in Z_k.
- `SingleBH.Surface.Term` in [Syntax.lean](../../../lean/collapsing-ordinals/CollapsingOrdinals/Syntax.lean): a two-constructor type with no stage field, and exact inverse-map checks against the generic finite comparator.
- **`CollapseBoundary.Collapse.generatedIff`** in [Boundary.lean](../../../lean/collapsing-ordinals/CollapsingOrdinals/Boundary.lean): an abstract least-closure collapse generates exactly the interval below the empty-support terminal argument. The existence of the uncountable collapse and its calibration are mathematical arguments in the proof note.

The separate [FiniteOrderCollapsing](../../../lean/finite-order-collapsing/README.md) package supplies the arithmetic interpretation and compiler. In [GeneralProof.lean](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Lazy/GeneralProof.lean), `FlatBH.GeneralProof.lazyBound?` accepts an actual closed Stock derivation, and `lazyTrace` produces finite ψ terms in exactly the same syntax as the bound. **`FlatBH.GeneralProof.literalDescent`** checks legal strict decrease for each reachable original source-program step, below the fixed bound. The typed source proof is retained, and the theorem does not assume its conclusion. The numerical presentation supplies explicit primitive-recursive programs, not just terminating Lean code: `FiniteTrace.LazyNumeric.monitorCorrect` [checks strict marker descent](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Numeric/LazyNumericDescent.lean), and `legalityMonitorCorrect` [checks numerical marker legality](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Numeric/LazyCostCheckNumeric.lean) for every finite reply prefix of a closed source. The [canonical raw-input guard and combined theorem `monitorAllCodes`](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/Numeric/LazyClosedSource.lean) make the numerical theorem literal over natural codes. These exact numerical theorems are checked in Lean. Both numerical monitors also have literal object-PRA derivations: see below.

The public source and build instructions are in the two libraries. The code proves finite syntax, comparison equations, source marker descent, executable proof entry, and the mathematical closure lemmas at their stated scopes. The all-grade same-sort candidate argument, exact proof-theoretic upper and lower cuts, and ambient uncountable interpretation are conventional mathematical proofs, not a claim that all those object-theory arguments have been translated into Lean proof terms. The code does not claim arbitrary raw sequent edit reduction or a literal object-PRA proof of the full proof-to-source compiler.


## Weak-base descent

In [the object-PRA proof](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean), `literalDescentDerives` is a derivation in object PRA with empty extra theory and empty context. It proves that the actual primitive-recursive descent monitor evaluates to 1 for every raw source code, finite reply-prefix code and next reply. The monitor accepts a stopped configuration; if a transition succeeds, the literal numerical comparator on the new and old markers is strictly decreasing. There is no well-foundedness, typing or receipt-validity premise. This result is proved for arbitrary PRA models, including nonstandard models, using quantifier-free induction, and converted by the checked completeness theorem into an object derivation.

The [object-PRA legality theorem](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRASemanticProtocol.lean), `literalClosedLegalityDerives`, derives marker legality for every packed reply prefix provided the original canonical closed-source PR checker returns 1. Its finite semantic invariant validates the actual receipt-dependent markers; no well-foundedness premise is used. For well-typed closed sources the host-level legality theorem connects these numerical markers to valid collapsing terms. See the [proof guide](../../../lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/README.md) for the invariant and precise endpoint.

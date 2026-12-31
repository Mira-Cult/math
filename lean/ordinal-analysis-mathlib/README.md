# Concrete ordinal-analysis capabilities using Mathlib

Optional Lean 4.36.0 package, leaving the neutral ordinal-analysis core free
of Mathlib and of particular theories.

[ReadingRanks.lean](OrdinalAnalysisMathlib/ReadingRanks.lean) instantiates the
actual ordinal rank of well-founded relations, the chronological singleton
strategy, finite private-work bounds, and the optimal finite-batch strategy.
For every infinite well-order on the natural numbers of type λ and every
correct deterministic strategy with nonempty finite requests, the optimal
batch rank is 1 + (λ / ω), with ordinal division on the left. The selected
strategy returns the first failure. Ordinal block coordinates are constructed
from the actual order type, not assumed. The host strategy selection does not
claim computable position information.

[ReadingCapabilities.lean](OrdinalAnalysisMathlib/ReadingCapabilities.lean)
provides separately named exact optimality, termination, and answer
interfaces for use in the matrix. These are cross-cutting reading results;
they are not another ordinal analysis of finite-order arithmetic.

To build:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
MATHLIB_CACHE_DIR="$PWD/.mathlib-cache" lake exe cache get Mathlib.SetTheory.Ordinal.Rank Mathlib.Computability.RecursiveIn
lake build
lake env lean --trust=0 -DwarningAsError=true -DElab.async=false OrdinalAnalysisMathlib/ReadingRanks.lean
lake env lean --trust=0 -DwarningAsError=true OrdinalAnalysisMathlib/ReadingCapabilities.lean
lake env lean --trust=0 -DwarningAsError=true OrdinalAnalysisMathlib/SingleRanks.lean
```

[SingleRanks.lean](OrdinalAnalysisMathlib/SingleRanks.lean) proves the exact single-question optimum on every infinite numerical well-order, with a selected earliest-failure strategy and its restricted optimality. It verifies the equivalent formula B = 2 + γ, U = ω + γ using actual ordinal addition. [RelativeComputability.lean](OrdinalAnalysisMathlib/RelativeComputability.lean) proves the relative recursive minimization helper; the full oracle-relative reading theorem is still separate.

The exact Mathlib release is pinned in the manifest. The optional package
contains legacy imports into the mathlib module system (Lake may display
a module-system recommendation); strict source checks passed using the
same Lean toolchain and actual cached Mathlib imports. The complete package Lake build also passed (1,937 jobs; shared cached Mathlib dependencies).

## Structural obstructions

[LimitPosition.lean](OrdinalAnalysisMathlib/LimitPosition.lean),
[LimitPositionPR.lean](OrdinalAnalysisMathlib/LimitPositionPR.lean) and
[HaltingPivot.lean](OrdinalAnalysisMathlib/HaltingPivot.lean) prove Article 1,
Proposition 9.7. The concrete order has the rank of lexicographic triples of
naturals, a literal primitive-recursive comparator, and no computable
successor/limit classifier. The optional
[arithmetic-coding-mathlib](../arithmetic-coding-mathlib/) dependency supplies
the general translation from Mathlib primitive-recursive witnesses to the
repository's arity-indexed numerical syntax.

For a focused build, obtain the cache for `Mathlib.Computability.Halting`
and `Mathlib.Computability.Primrec.List`, then run
`lake build OrdinalAnalysisMathlib.HaltingPivot`.

## Effective reading and recurrent costs

[EffectiveOptimality.lean](OrdinalAnalysisMathlib/EffectiveOptimality.lean)
proves the full oracle-relative restricted optimum for every computable
copy of omega+1, using the actual strategy computation relation. It
selects a rank-two batch strategy when the oracle computes a bound on
finite positions; otherwise it proves the omega lower bound and gives
an effective strategy attaining it. The ordinary effective singleton
minimum is omega. [ReadingRecurrent.lean](OrdinalAnalysisMathlib/ReadingRecurrent.lean)
gives the exact recurrence conditions. [ReadingOrders](OrdinalAnalysisMathlib/ReadingOrders.lean),
[ReadingSpectrum](OrdinalAnalysisMathlib/ReadingSpectrum.lean) and
[NumericalReindex](OrdinalAnalysisMathlib/NumericalReindex.lean) provide
host primitive-recursive numerical order operations and exact spectra
under independently stated attained-order closure data.
Object-theory admissibility of those operations remains a separate proof.
The [mathematical examples](../ordinal-analysis-examples/) include the
literal timestamp-block specialization.

## Certified families and proof-output strategies

[VectorOrdinal](OrdinalAnalysisMathlib/VectorOrdinal.lean) and [PrimeVector](OrdinalAnalysisMathlib/PrimeVector.lean) implement an actual PR presentation of ω^ω on all naturals, using bounded prime exponent extraction. [CertifiedReading](OrdinalAnalysisMathlib/CertifiedReading.lean) uses concrete cut/product/sum constructors to prove realized rank spectra and cofinality under explicitly stated certificate closure.

[ProofOutputRanks](OrdinalAnalysisMathlib/ProofOutputRanks.lean) proves that requiring output certificates leaves the optimal batch, singleton and chronological ranks unchanged for a supplied sound finite-cell calculus. This is independent of any particular proof calculus; see the neutral [ProofOutput](../ordinal-analysis/OrdinalAnalysis/ProofOutput.lean) contract and the actual [transcript transport](../ordinal-analysis/OrdinalAnalysis/ProofOutputTransport.lean).


## Arithmetic roster closure

[`OmegaLexClosure.lean`](OrdinalAnalysisMathlib/OmegaLexClosure.lean)
proves well-ordering preservation for weakly decreasing finite exponent
lists in an arithmetic-comprehension roster, with explicit graph closure
for coordinates, least strict-drop paths, and eventual coordinate values.
The component well-order is assumed well-founded in the roster, not in
an unrestricted ambient powerset. This is a semantic theorem independent
of any particular ordinal notation or theory-specific object proof.

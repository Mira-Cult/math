# Ordinal-analysis adapters

An ordinal analysis can provide different things: a notation, an exact
ordinal, a proof-to-reduction compiler, a weak-base proof, or further
structural and quantitative consequences. This library makes these
requirements independently usable and comparable.

**[Full capability matrix](GRANULAR_MATRIX.md) · [Mathematical-only matrix](MATHEMATICAL_MATRIX.md) · [Capability guide](CAPABILITY_GUIDE.md) · [Seven dimensions](ANALYSIS_INTERFACES.md) · [Typed scope index](SCOPED.md)**

## Published Lean witness matrix

<!-- PROFILE SUMMARY START -->
**240 independent capability IDs; 1550 populated theory-profile cells.**

| Theory and particular analysis | Checked cells | Mathematical evidence only | Refuted only | Total populated |
|---|---:|---:|---:|---:|
| PRA | 50 | 0 | 0 | 50 |
| PA (ε₀) | 131 | 3 | 0 | 134 |
| RCA₀ | 151 | 0 | 0 | 151 |
| WKL₀ | 151 | 0 | 0 | 151 |
| ACA₀ | 141 | 3 | 0 | 144 |
| ATR₀ | 114 | 3 | 0 | 117 |
| Π¹₁-CA₀ | 121 | 3 | 1 | 125 |
| Π¹₁-CA + BI | 39 | 0 | 0 | 39 |
| KP (BH benchmark) | 60 | 0 | 0 | 60 |
| Zₖ / Zω clock | 206 | 0 | 2 | 208 |
| Zₖ / Zω Laver | 182 | 1 | 0 | 183 |
| Zₖ / Zω collapse | 185 | 3 | 0 | 188 |

Counts report linked evidence at its stated scopes, rather than a completeness score. A mixed cell counts once as checked; separate scopes are linked in the full matrix. Cross-cutting and component profiles are tabulated separately.
<!-- PROFILE SUMMARY END -->

For RCA₀ and WKL₀, the
[ground-reader compiler](ground-reader-436/README.md) checks the
original source certificate and directly recognizes the cofinal
Cantor-tuple grammar. Its chronological, fresh, prompt and countdown
image suprema equal ω^ω. The scope is that grammar, not an arbitrary
admitted-proof normalizer. A separate [refutation of natural-valued
descent labels](ground-reader-436/OrdinalAnalysisAdaptersGroundReader436/TupleNaturalObstruction.lean#L53)
holds for the actual accepted two-coordinate relation.

The [direct Stock physical driver](stock-physical-436/README.md) supplies
source-indexed progress and contradiction nontermination, with a genuine
ordinary terminating trace as a nonvacuity check. These are host-level
physical-protocol capabilities, not a proof-output normalizer or object-PRA
claims.

A checkmark is a Lean-verified witness at its linked, stated parameters.
A filled paper mark cites the corresponding mathematical result.
An empty cell is unassessed/unpopulated, not an unsolved problem. A negative mark (✗) is an actual refutation at specified parameters, with no implication for other scopes.
A notation benchmark does not automatically prove a theory's exact
calibration; neither does host well-foundedness prove object-theory
well-foundedness. See [proved obstructions](OBSTRUCTIONS.md) and
[scope-specific research questions](COVERAGE_ASSESSMENT.md) (historical
estimates, not the current matrix).


The [closed-opening board adapter](closed-opening-pi11-436/README.md) gives
an accepted literal Π¹₁-CA₀ well-ordering proof for the exact all-play
numerical order at every fixed external level and width. Its named-base
`ObjectWF` witness includes the literal comparator's meaning; it is not
a uniform object assertion over all levels and widths.
The [direct conventional comparison](closed-opening-reader-436/README.md)
proves that both the full physical rank and the padded numerical history
order lie strictly below ψ₀(Ωω), without importing a theory-norm theorem.
For its precise typed scopes, see the independent upper-bound theorems.

The [guarded ordinary controller](guarded-controller-436/README.md)
actually publishes the independently audited cut-free guarded proof tree
for an original checked Stock input. Its terminal-normalization contract
has a reachable finished state; it does not assert a cut-free proof in
the original axiom-leaf grammar.

The [guard-extended Stock equation fragment](guarded-stock-transport-436/README.md)
transports each accepted closed numerical-equation proof to an actual
published guarded normal certificate, reflecting the original equation.
The original one-cut proof of 0+0=0 is a worked example; the original
literal cut-free Stock obstruction is unchanged.

The [literal edit-selection example](editor-436/OrdinalAnalysisAdaptersEditor436/StockEditCoverage.lean)
separates coverage of every owed edit from actual discharge and decreasing
proof measures: all owed sites have an accepted changed edit, yet the same
selector can retain a cut and increase its count. Both stronger requirements
are recorded as scoped refutations, not as unproved or inapplicable cells.

The [canonical ACA₀ program-totality reflection tower](reflection-progression-436/README.md)
uses separately specified finite reflection extensions of the literal ACA₀
proof calculus, with exact checker and totality meaning and actual later-stage
proofs of each earlier reflection sentence. It is a distinct comparison
profile, not an assertion of reflection progression for the graded clock.

The [intrinsic graded Stock reflection progression](controlled-reflection-436/README.md)
proves that every later grade proves the earlier grade's reflection sentence
for the independently generated numerical Π₁ fragment, in literal bounded-matrix
arithmetic syntax. Strict derivability inclusion follows by the original
checker-specific incompleteness theorem. This scope is not blanket Π₂ reflection.

## Standard systems and representations

| Analysis | Main verified interfaces |
|---|---|
| PRA | [Actual quantifier-free source calculus](pra-436/README.md), exact arbitrary-model soundness/completeness, [typed finite checker, executable canonical codecs and exact all-number raw checker](pra-436/OrdinalAnalysisAdaptersPRA436/Certificates.lean). |
| PA | [ε₀ numerical notation and literal Hilbert certificates](pa-436/README.md); [ordinary ordinals, fundamental sequences and bounded cut elimination](pa-mathlib-436/README.md); [intrinsic finite-tower exhaustion](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/TowerExhaustion.lean); [canonical operator grammar and symbolic comparison](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/IntrinsicCNF.lean); [arbitrary-arity PR arithmetic formulas](../pa-logic/PALogic/PRRepresentation.lean). |
| RCA₀, WKL₀, finite induction fragments | [Effective ω^ω/finite ω-tower notation cutoffs](pa-436/README.md). [Actual source proof checkers, numerical codecs and coded-model soundness](rca0-wkl0-436/README.md). [Exact finite-power exhaustion and operations on the same ω^ω carrier](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/TowerExhaustion.lean). Ordinal proof transfer remains separate. |
| ACA₀ | [Actual arithmetic-comprehension Hilbert calculus and certificate checker](aca0-436/README.md); [ε₀ notation](pa-436/README.md), [intrinsic finite-tower exhaustion](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/TowerExhaustion.lean), [canonical operator grammar](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/IntrinsicCNF.lean); [literal uniform ω^X well-ordering preservation](aca0-wop-436/OrdinalAnalysisAdaptersACA0WOP436/Dictionary.lean#L23). |
| ATR₀ | [Actual Γ₀ Veblen notation](veblen-436/README.md), PR legality, comparison, operations, fundamental sequences and exhaustion; [actual ATR₀ source checker and coded-model soundness](analytical-436/README.md). |
| Π¹₁-CA₀ classical notation | [Effective finite-index Buchholz cuts and countable union](parameter-free-readers-436/README.md); [independent ordinary ψ interpretation, including the full-alphabet ψ₀(Ωω) identity](buchholz-mathlib-436/README.md). [Actual Π¹₁-CA₀ source checker and coded-model soundness](analytical-436/README.md). [Literal well-ordering proofs for all positive finite Buchholz cuts](buchholz-pi11-proof-436/README.md). [Actual full ω-index Stock Z₂ well-ordering and strict bound below α₂](buchholz-finite-order-436/README.md). For every closed original parameter-free reader with an actual typing derivation and every primitive-recursive ternary operator, the [literal Π¹₁-CA₀ object-WF dictionary](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryCapability.lean#L27) proves well-foundedness of its exact padded history comparator on all natural-number codes. The [proof family](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryFamily.lean#L15) supplies existence of accepted Hilbert certificates, indexed by the program, term, type and actual typing derivation. The dictionary selects proof data noncomputably; neither an executable or primitive-recursive proof printer nor cofinal calibration of the whole theory follows. No claim here of calibration for unrestricted readers. |
| Π¹₁-CA + BI | [Actual textbook licensed infinitary proof theory](buchholz-proof-theory-436/README.md): embedding, cut-free proof existence, collapse and Π⁰₂ witness bounds. Distinct from Π¹₁-CA₀. |
| KP (Bachmann–Howard benchmark) | [Exact independent ordinary ψ interval](buchholz-mathlib-436/README.md) with PR comparator and fundamental sequences; not a new literal KP proof-calculus theorem. |
| Goodstein application | [Exact ε₀ descent, Hardy bounds and coded-model theorem](goodstein-mathlib-436/README.md); [literal source-certified diagonal](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/ClosedSourceDiagonal.lean), [exact fixed-extra raw PR checker](aca0-mathlib-436/README.md). |

The [conventional ordinal benchmark table](CONVENTIONAL_BENCHMARKS.md) records exact classical boundaries, fixed-cut source justification, and the independently proved simple-type and polymorphic separations. The conventional ordinals are mathematical benchmarks, not an inference
from the existence of a Lean representation. See [standard profiles](STANDARD_PROFILES.md)
for scope and source links.

## Finite-order arithmetic

The [research edition](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/ordinal-analysis-research-edition.pdf)
presents the operational, algebraic, and collapsing analyses through Zω.
Its [theorem-to-source evidence map](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/EVIDENCE.md)
distinguishes exact checked endpoints and completed paper proofs.

- **Operational:** [graded-clock adapter](graded-clocks-436/README.md),
  [guarded normalization](guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436.lean), and
  [controlled reflection](controlled-reflection-436/README.md).
  Reusable [Stock provability tools](../stock-provability/README.md)
  and [intrinsic reflection](../graded-clock-reflection/README.md) contain
  the source mathematics rather than bloating the adapter.
- **Algebraic:** [native Laver charts](laver-charts-436/README.md) and
  [ordinary-ordinal interpretation, exact selectors and visible/physical grade
  and union calibration](laver-ordinal-436/README.md).
  The [direct native source compiler](../laver-arithmetic-bridge/NATIVE-COMPILER.md)
  is separate from the physical rank comparison.
- **Collapsing:** [clock-native notation](collapse-436/README.md),
  [literal canonical object-PRA descent](collapse-arithmetic-436/README.md), [exact original-checker transport](../finite-order-collapsing-original/README.md),
  the [independent finite-kind aggregate operator](aggregate-436/README.md), and [effective structural ordinal positions](orbit-positions-436/README.md), with [exact ordinary ordinal values of G](orbit-positions-buchholz-436/README.md).
  The latter has actual pure semantic generation, order embeddings,
  well-foundedness and initial cuts for each grade. The
  [fixed-stage traversal adapter](aggregate-traversal-436/README.md)
  checks exact numerical order presentations and literal object-theory
  well-ordering proofs. The [exact calibration adapter](aggregate-clock-mathlib-436/README.md)
  verifies the norm equality for each grade's full ordered sum, the
  exact grade-union supremum, and the fixed-prefix PR comparators with
  their literal same-sort WO proofs and exact ω padding. This is a
  separate pure aggregate profile within the collapsing analysis;
  it neither assumes single-master initial grades nor asserts that
  any fixed Zₖ proves its whole grade-union order well-founded.

The [conventional ordinal basis and least-closure regression](pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/ConventionalCNF.lean) checks the ordinary first-order interpretation and least closed ordinal for PA/ACA₀; [the new generic contracts](../ordinal-analysis/OrdinalAnalysis/Conventional.lean) also express uniform object operator preservation at any specified base. These do not yet certify a full finite-order first-order ordinal notation.

The [actual independent ordinal-operator problem and its contracts](../ordinal-analysis/AUTONOMOUS.md)
explain the distinction between a rule-generated order, proof enumeration,
and a canonical extensional normal-form system.

## Use the interfaces

The theory-neutral [ordinal-analysis library](../ordinal-analysis/OrdinalAnalysis.lean)
defines separate capabilities and typed profiles. A selected profile's
Provide dictionary is an actual proof/data value, not a global Boolean.
The [notation typeclasses](../ordinal-analysis/OrdinalAnalysis/VerifiedNotation.lean)
provide convenient bundles; the [source-transport API](../ordinal-analysis/TRANSPORT.md)
transports appropriate capabilities along an explicitly checked source map.

Each subdirectory is an independent Lake package. Use its pinned
toolchain and run lake build **inside that subdirectory**, not at the
parent adapter directory. The [shared literal PR ABI](arithmetic-coding-436/README.md)
and optional Mathlib interpretations are separate from the core.

## Classical Peano arithmetic

### Known mathematical references

The standard Big Five ordinals and initial-segment results are listed in [Simpson's *Subsystems of Second Order Arithmetic*, IX.5](https://doi.org/10.1017/CBO9780511581007) (see also [his ordinal table, p. 13](https://sgslogic.net/t20/talks/uconn1504/talk.pdf#page=13)). For WKL₀, the relevant constructive conservation is W. Sieg, [*Fragments of arithmetic*](https://doi.org/10.1016/0168-0072(85)90030-2), Annals of Pure and Applied Logic 28 (1985), 33–71; see also Simpson, IX.3. For predicative and impredicative systems see [Schütte, *Proof Theory* (1977), sections on pure number theory, predicative analysis, and higher ordinals](https://doi.org/10.1007/978-3-642-66473-1), Buchholz and Schütte, *Proof Theory of Impredicative Subsystems of Analysis* (1988), and [Buchholz, *A new system of proof-theoretic ordinal functions* (1986)](https://doi.org/10.1016/0168-0072(86)90052-7). These references use specific induction and comprehension conventions; in particular Π¹₁-CA₀ is not full-induction Π¹₁-CA. 

For older scoped replay details and historical comparison tables, see
the [previous source-linked overview](https://github.com/Mira-Cult/math/blob/31b28195dc7fee7bc3cd29f75401558f60cc3e04/lean/ordinal-analysis-adapters/README.md).
The current matrix and evidence index supersede its coverage counts.

The [support-cut normality and initial-embedding laws](../ordinal-analysis/OrdinalAnalysis/NormalOperators.lean) are verified for ordinary exponentiation. The [adversarial examples](OBSTRUCTIONS.md) show why even those laws do not establish the independent origin of a notation’s generators or trace comparisons.

[Indexed ordinal terms](../ordinal-analysis/OrdinalAnalysis/IndexedOrdinal.lean) extend the finite-signature interface to a countable numerical trace alphabet with individually finite arities and actual open-ordinal substitution.

The additional [reflection, growth and coherence contracts](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean) compare logical strength, numerical domination, stage feasibility and exact witness cost without conflating them with ordinary ordinal calibration. The [negative controls](OBSTRUCTIONS.md) show why none of those contracts establishes an independently generated notation by itself.

The [finite conflict reduction](../ordinal-analysis/OrdinalAnalysis/FiniteConflict.lean) supplies an exact generic finite all-stream validation-to-WF theorem; its finite hitting-list algorithm and edge-case semantics require no proof roster.

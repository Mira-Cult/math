# Capability obstructions and weak-test counterexamples

These are **mathematical obstructions for specified parameters**. In a scoped matrix, ✗ records a mathematical refutation, rather than a missing positive witness. A contract can be meaningful and attainable for one analysis but impossible for another choice of carrier, base, input class, or metric. A blank cell means unassessed/unpopulated, not impossible. The primary [capability matrix](GRANULAR_MATRIX.md) and [coverage assessment](COVERAGE_ASSESSMENT.md) remain separate.

Full paper-level proofs are in [Article 1, §9, Limits on possible capabilities](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/01-methodology/manuscript.tex). In the rendered article they appear as Propositions 9.1–9.6, Theorem 9.7 and Propositions 9.8–9.10. These are mathematics, not new Lean instances.

| Overstrong request | Obstruction / exact scope | Feasible alternative | Relevant capability IDs (not globally negated) |
|---|---|---|---|
| Target proves the whole exact ordinal well-founded | Prop. 9.1: a Π¹₁-sound theory extending ACA₀ proves well-foundedness of successor extensions; proving its own ceiling would contradict the defining supremum. | Actual fixed-cut proofs, relative-WF implication with independently specified premise, stronger base. Plain PRA cannot express general second-order WO. | `Justification.ObjectWF`, `Justification.ObjectRelativeWF`, `Derivation.ProofFamily` |
| One target proof covers all expressions of a cofinal effective grammar | Prop. 9.2: uniform provable totality and WO of every order expression yields a single provable ordered sum strictly below the ceiling. Even fixed-level operator closure cannot circumvent this if its preservation theorem is uniform in code. | External per-expression correctness, level-dependent preservation, or stronger base. | `Operator.WellOrderPreservation`, `Operator.HigherWellOrderPreservation`, `Justification.ObjectDilatorPreservation`, `Calibration.SupremumCalibration` |
| One internal typed evaluator realizes every code of a cofinal grammar | Prop. 9.4: one extra query selecting a code would form one same-grade term whose rank reaches the supremum, but prefixing an ignored query implies no single term attains it. | External compiler emitting a separate typed program for each code. | `Reduction.CompiledTyping`, `Realization.NumericalCompile`, `Calibration.CofinalAttainment` |
| Decidable comparison of exact ordinal values of arbitrary closed orbit expressions | Prop. 9.5: bounded halting changes a pure orbit expression from ω to ω². Even a total order with arbitrary equality tie-breaking that preserves strict ordinal inequalities decides halting. | Compare concrete decorated names, or use a more restrictive traditional notation grammar. | `Notation.ComparisonCheckExact`, `Notation.ComparisonPreserved`, `Realization.NumericalComparison` |
| Effective majorants below the exact ceiling that depend only on the input's ordinary ordinal | Prop. 9.6: a halting-dependent orbit and extensionality force a single target ordinal to dominate every expression, contradicting cofinality. Requires decidable equality of ordinary values in target. | Majorants depending on syntax/certificates, not merely extensional ordinal values. | `Calibration.CalibratedUpperBound`, `Notation.OrderEmbedding`, `Realization.EffectiveEmbedding` |
| Rank-exact effective decorated majorants on every finite-rank closed reader | Article 4, Prop. 5.6: a recursively coded actual closed grade-zero reader family has rank 1 in the nonhalting case and finite rank growing with first halting detection otherwise. Any effective valid decorated majorant must give at least ω to some rank-one reader. | Sound but nonexact majorants, or a restricted source family with independently decidable rank. | `Notation.ExactRankMap`, `Calibration.CalibratedUpperBound`, `Realization.EffectiveDescentLabel` |
| Decidable comparison of arbitrary continuation profiles | One-query theorem: pointwise comparison of `w ↦ supₙ(w(f(n))+1)` is range inclusion for primitive-recursive `f`; bounded halting makes it undecidable. Query-tree ranks remain one. | Compare particular labels or structured restricted profiles. | `Calibration.PointwiseRankUpper`, `Realization.RawArithmeticDecision` |
| Effective labels into any one fixed computable notation from a known small rank | Thm. 9.7: for every fixed computable well-order A, some PR tree of rank ω has no recursive decreasing A-label; some PR order on N of type ω has no recursive embedding into A. | Direct effective structural or proof-directed translation. Host existence and scalar calibration do not supply algorithms. | `Notation.HostEmbeddingExists`, `Realization.EffectiveDescentLabel`, `Realization.EffectiveEmbedding`, `Realization.RawNumericalEmbedding` |
| Computable recognition of successor vs nonzero limit positions from the PR comparator | Prop. 9.8: a PR order of known type ω³ encodes bounded-halting initial blocks with pivots that are limits iff machines never halt. | Designate limit expressions structurally and certify sequences on that domain; effective completeness of the designation is a separate contract. | `Notation.FundamentalSequence`, `Notation.FundamentalBelow`, `Notation.FundamentalCofinal`, `Notation.ComparisonCheckExact` |
| A finite worst-case physical length depending only on fixed input, over all unrestricted replies | One fixed query program asks n then takes n private steps. Every run terminates but lengths are unbounded. | Transcript-parametrized or norm-controlled cost; genuinely sharp bounds under the nominated resource restriction. | `Resource.TraceCostUpper`, `Resource.HistoryCostUpper` |

## Typed negative evidence

[`Adapters.Refutes`](../ordinal-analysis/OrdinalAnalysis/Refutation.lean) is the negative counterpart of `Provides`. [`Scoped.RefutedAt`](../ordinal-analysis/OrdinalAnalysis/ScopedRefutation.lean) fixes the same complete scope and contract as a positive query. The proof excludes every dictionary inhabitant, including data-producing contracts, and is not instance-search failure. [`RefutationCriteria`](../ordinal-analysis/OrdinalAnalysis/RefutationCriteria.lean) gives general missing-rank and unbounded-trace criteria; these criteria alone do not assert any concrete theory instance. Single-scope negative witnesses remain separate from paper-level obstructions, and never increase the positive witness count.

### Concrete negative dictionaries

| Contract | Fixed analysis and scope | Refutation |
|---|---|---|
| `Derivation.LiteralObjectDerivation` | Stock at grade g+2, the literal arithmetic-only controlled all-width termination principle at grade g | [✗ same sort](controlled-reflection-436/ControlledReflectionRefutations.lean#L35). [Next sort and fixed width](controlled-reflection-436/ControlledReflectionRefutations.lean#L45) have actual positive witnesses. |
| `Derivation.LiteralObjectDerivation` | Stock finite-order union, its literal controlled all-grade termination principle | [✗ union](controlled-reflection-436/ControlledReflectionRefutations.lean#L69). |

| `Justification.ObjectWF` | The literal rooted all-width history order at grade g, in its own Z_(g+2) | [✗ same sort](aggregate-clock-mathlib-436/OperationalWideRefutations.lean#L33). [✓ next sort](aggregate-clock-mathlib-436/OperationalWideRefutations.lean#L41). |
| `Resource.HistoryCostUpper` | All grade-zero width-zero histories including unrestricted launch, actual length, every finite bound with fixed input | [✗ unrestricted bound](laver-ordinal-436/WidthZeroHistoryCost.lean#L189). [✓ fixed launch](laver-ordinal-436/WidthZeroHistoryCost.lean#L185) has the explicit sharp bound [3p+2 after launch](laver-ordinal-436/WidthZeroClosedCost.lean#L124-L166). |
| `Resource.TraceCostUpper` | Same unrestricted-launch physical clock with actual labeled-digit traces | [✗ unrestricted bound](laver-ordinal-436/WidthZeroTraceCost.lean#L157). [✓ fixed launch](laver-ordinal-436/WidthZeroTraceCost.lean#L143), with a terminal attaining trace at the explicit maximum 3p+2 after launch. |

## Kernel-checked instances of the obstructions

The checked source-level results below refer to the exact restricted objects stated in their declarations; they do not turn impossible requests into positive capability marks.

- Target-ceiling obstruction: [actual ACA₀ successor closure and exact ceiling nonattainment](../pra-l2-bridge-mathlib-436/PRAL2BridgeMathlib436/CertifiedCeiling.lean).
- Same-grade internal evaluator: [generic cofinal-evaluator obstruction](../ordinal-analysis-examples/OrdinalAnalysisExamples/EvaluatorObstruction.lean) and [actual native evaluator obstruction](../laver-ordinal-mathlib/NativeEvaluatorObstruction.lean).
- Pure Orbit equality and extensional majorants: [actual literal Orbit halting witnesses](aggregate-realizer-mathlib-436/OrdinalAnalysisAdaptersAggregateRealizerMathlib436/LiteralOrbitObstruction.lean), including calibrated all-grade cofinality for the pure syntax.
- Finite-rank loss: [actual recursive grade-zero reader family and decorated majorant obstruction](aggregate-realizer-mathlib-436/OrdinalAnalysisAdaptersAggregateRealizerMathlib436/NativeRankLoss.lean).
- Continuation substitution and undecidable depth-one equality: [actual native dialogue join and ordinal profiles](../laver-ordinal-mathlib/ContinuationOrdinal.lean).

## Weak tests, not obstructions

[Article 1, Proposition 5.1 (Calibration by listing proofs)](../../notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition/01-methodology/manuscript.tex) shows that a bounded certificate listing can reproduce exact cofinality and finite certified sums under its stated admission/closure assumptions. Thus these properties alone do not distinguish an independently defined calculus from proof listing. Structural restrictions calibrated to independently derived benchmark ordinals provide positive evidence; there is no asserted universal machine-decidable test of mathematical naturalness.

A particular quote function's terminal codes need not equal one distinguished least code. That may make `Reduction.TerminalZero` false for that quote, but does not prove an impossibility for all labellings. Likewise an isolated assertion that some run attains a nominated finite length is not the same as an attained finite worst-case upper bound.

## First-order lookup and uniform closure

**Negative control (Lean checked).** Let R be any well-order on the natural numbers. Take a two-sort grammar with natural zero, successor, and an ordinal constructor lookup(n). Interpret lookup(n) as the ordinal position of n in R. The term lookup(S^n(0)) gives a canonical name for n; normalize by computing the input numeral, and compare canonical names using R. The lookup constructor acts on natural values alone. For the ordinary cut below an ordinal b (all natural parameters admitted), this basis is closed at b precisely when every position of R is below b. Its least closed boundary is therefore exactly otp(R).

The [negative-control Lean file](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ConventionalAdversary.lean) proves actual FirstOrderOrdinalSemantics, IntrinsicOperatorGeneration, OrderIsomorphism and FirstOrderLeastClosure for every such R. If R is the order obtained from listing certified well-orders, this is still a listing. These four contracts do not establish naturalness by themselves. GroundBasisExpansion is a relative additional test: each primitive must have an exact open-term expansion in the particular independently nominated basis. It cannot increase that basis's closed boundary. An arbitrary lookup in the nominated basis is not thereby made natural.

**Uniform envelope obstruction (paper proof).** Suppose T is a Π¹₁-sound effective theory with full induction for its language and second-order arithmetic comprehension, e.g. a fixed full Z_k. Let α_T be its provable recursive well-order norm. Suppose a finite family of extensional ordinal-valued operations is specified by uniform effective order transformations D_i on arbitrary coded countable well-orders and numerical parameters. Assume that T proves their totality and well-order preservation uniformly on the full input families, including all numerical parameters.

Given an actual well-order X, let X⁺ be X with a final marker; X↾a denotes the initial cut at a, the whole X at that marker. Form E(X) as the ordered sum of X+1, ω+1 and all orders
D_i(X↾a_1,…,X↾a_r;n)+1, ordered first by numerical primitive and parameter tuple and then by the finite lexicographic product of X⁺ for the cut tuple. The comparison and presentation are uniformly effective. Each tuple index order is well founded, and the dependent-sum well-ordering theorem follows from arithmetical comprehension and least elements of the index and fiber. Thus T proves the uniform preservation of E. Full induction in T proves every actual finite iteration X_n=E^n(0) is well founded, uniformly in n, and hence proves well-foundedness of S=Σ_n(X_n+1).

Externally every ordinal ≤otp(X) has the exact presentation of an initial cut of X⁺. Extensionality then ensures that E(X) strictly bounds every output on ordinal arguments ≤otp(X), without any monotonicity hypothesis. By external induction on term formation, the ordinal values of every finite closed term are strictly below otp(S). As T proves WO(S+1), otp(S)<α_T. Consequently such a uniformly T-justified finite first-order closure cannot have cofinal value α_T. The same argument works for an effectively indexed countable basis with a uniform preservation proof, and for uniformly decidable extensional partial operations by returning zero on undefined inputs.

This is not an impossibility theorem for traditional collapsing notations: separate proofs of each externally fixed cut, stronger independently justified preservation principles, and extra uncountable or syntactic parameters can evade the hypotheses. It is specifically the uniform same-target preservation combination that is incompatible with exact full calibration here. In particular, it does not assert that ACA₀ has the full induction required by the argument.

**Stronger executable listing control (Lean checked).** The [fiber-local listing](https://github.com/Mira-Cult/math/blob/c8eef63e388c7ce891d7999d89f0af5ad53aed67/lean/ordinal-analysis-examples/OrdinalAnalysisExamples/FiberListing.lean) uses the actual certificate interpreter and a bounded first-halting record for just the tests of the selected certificate. It has a literal PR admission/comparison code, exact canonical record isomorphism and ordinal calibration under the accepted-WO premise. Each element of the listing can root its descending-history tree, whose rank is exactly that element's ordinal position. This gives an own-name exact-rank selector and effective strict labels even for the artificial order.

The [reverse-certificate witness](https://github.com/Mira-Cult/math/blob/c8eef63e388c7ce891d7999d89f0af5ad53aed67/lean/ordinal-analysis-examples/OrdinalAnalysisExamples/ReverseCertificate.lean) derives PR local record generation from fixed code and PR timing bounds, hence a literal PR descending map under syntactic certificate acceptance and exact program selection. The object-PRA proof of those syntactic premises and the resulting implication is a separate obligation. In contrast, [the older global-prefix record implementation](https://github.com/Mira-Cult/math/blob/d5d807ece6dfdce7e6d9170ed5d34625c86779df/lean/ordinal-analysis-examples/OrdinalAnalysisExamples/ListingGlobalRecordObstruction.lean) cannot have a PR valid-record generator even in a single fixed block if the whole enumerated interpreter is non-PR. That difference is an actual representation issue, not a matter of calling arbitrary recursive evaluation primitive recursive.

Uniform well-order reflection for the actual certified presentations also implies well-foundedness of the listing by stabilization of the numerical block index. Thus relative justification, order comparison, rank selection and computable descent need their concrete parameters and independent mathematical motivation. They are not by themselves a proof of intrinsic ordinal structure.

**Finite-support normal dilator control (Lean checked).** A nonconstant
natural operation with arbitrary finite supports is not sufficient either.
For any relational linear order R, define
`D_R(X) = R + ω^X`, using the finite nonincreasing exponent-word
presentation of ω^X. On embeddings f:X→Y it acts by identity on R and
by applying f to each exponent in the right summand. A left-summand
element has empty support; a right-summand element has its actual finite
list of exponents as support. Both the naturality and exact image
condition hold on arbitrary linear orders (not only well-orders), and
the right summand genuinely depends on X, with supports of unbounded
finite cardinality. If R is well founded, the ordinal function
ξ↦otp(R)+ω^ξ is strictly increasing and continuous at nonzero limits.
Conversely, preservation of well-foundedness implies that R is well
founded, since R embeds as an initial segment of every D_R(X).

The [literal Lean negative control](../ordinal-analysis-examples/OrdinalAnalysisExamples/PrefixDilator.lean)
constructs the actual DilatorSpec, initial-segment embedding, support
equalities for both summands, naturality, and the equivalence
`Nonempty (DilatorSpec (withPrefix R)) ↔ WellFounded R.lt`.
Even changing R along an arbitrary order embedding gives a natural
functor embedding; composition is exact. These are genuine positive
instances of the structural contracts, not placeholders.

Apply the construction to the certified-order listing cuts L_d. Each
fixed d has a source proof of preservation in any target which proves
WO(L_d) and the ordinary uniform exponentiation WOP. In particular this
applies to the full finite-order arithmetic theories. The resulting
family is uniformly presented, with strict coherent natural embeddings
induced by the cut inclusions. At X=0 the value is otp(L_d)+1; its
supremum is exactly α_T. The initial cut of D_{L_d}(0) given by its left
summand is literally L_d; these left cuts, not the full augmented
D_{L_d}(0), have coherent initial inclusions. No single target proof of
uniform preservation for all d is claimed: it would imply uniform
well-foundedness of the lists and contradict the calibrated ceiling.

This exposes a different weakness from the opaque lookup example:
even genuine ordinary normality, natural embeddings, and exact finite
support allow the strength to be hidden in a family of nullary trace
labels. One must independently specify and audit the origin of those
labels (and any external index families), not merely require a real
finite-support functor.

Two stronger conventional operator laws are checked separately:
[NormalSupportCut and InitialEmbeddingPreservation](../ordinal-analysis/OrdinalAnalysis/NormalOperators.lean).
The normality marker identifies its entire predecessor cut by finite
supports. This implies preservation of initial embeddings by the exact
support-range law. The prefixed exponentiation counterexample above
satisfies both laws, not just scalar normality: its marker is the suffix
word `[x]` at input x. Every left-summand element lies before it and
has empty support; a suffix word lies before it exactly when all
exponents lie strictly below x. The source-independent ordinary
exponentiation operation supplies these same laws without the prefix.

**Normal Veblen closure does not cure a hidden seed roster (paper
proof).** Let Γ(X) be the ordinary relativized Veblen term system over a
linear order X of labels for strongly critical ordinals, as in
[Freund–Rathjen, Definition 4.5, Proposition 4.8, Lemma 4.10 and Corollary 4.11](https://arxiv.org/html/2112.08005#S4).
The normal-form grammar has genuine addition and Veblen operations,
a finite-support functor action, the support-cut normality law, and
preserves initial embeddings. Its uniform well-order preservation is
provable in Π¹₁-CA₀. Apply this one operator to the certified-order
listing cuts L_d. In any full finite-order arithmetic theory T as
above, each Γ(L_d) has a source proof of well-foundedness, and hence
its type is <α_T by successor closure. Every term of Γ(L) contains
finitely many labels, all in some L_d. The maps Γ(L_d)→Γ(L) are
initial by normality. Finally the marker embeds L into Γ(L), so
`otp(Γ(L)) = sup_d otp(Γ(L_d)) = α_T`. This is a normal Veblen
notation with exact coherent stages, effective normal-form syntax and
comparisons (using the listing comparator), and full genuine ordinal
operations, not a mere relabeling of ranks. Its defect is the choice of
the input label order. Thus even a strictly conventional recognizable
operator grammar with exact calibration does not force its parameters
to have an independent origin.

**Counterexample with no empty-support trace labels (paper proof).**
Even forbidding the opaque constant seed is insufficient. Let R be any
strict linear order on ℕ. For each input linear order X take the
nonempty finite subsets of X. For two subsets compare first their
maximums. At equal maximum compare cardinalities, with size one
always first and sizes n+2 ordered by n in R; break a remaining tie
lexicographically using the increasing lists of their elements.
Relabeling every member along an input embedding is the functor map.
The support of a term is precisely its subset. This gives exact
naturality and image: an output subset is in the image exactly when
every member has a preimage. With the marker x↦{x}, a term is below
the marker if and only if its maximum (equivalently every member) is
below x. In particular the operator is support-normal and preserves
initial embeddings.

For well-founded X and R, the comparison is an ordered sum over X
(maximum), then over 1+R (size), with each fiber a suborder of fixed
finite-length lexicographic lists in X. Every fiber is well founded
by induction on the fixed length, so the whole order is well founded.
Conversely, in X=ω+1 the subsets {ω,0,…,n} for n∈ℕ have a common
maximum, distinct sizes n+2, and comparison exactly R. Thus preservation
on all well-orders is equivalent to well-foundedness of R.

There are no terms on the empty input and exactly one full-support
trace on each nonempty finite input (the whole input). The number of
terms on a finite input of size n is 2^n−1 regardless of R. Moreover,
for any externally fixed N, choose an R whose initial numerical block
through N is ordered as usual and whose infinite tail carries any
nominated hidden order. Every finite trace diagram through input size
N agrees literally with the ordinary-size baseline, while the same
infinite-input embedding recovers the hidden tail order. If R is
primitive recursive, validity and comparison on finite sets of
numerical input points are primitive recursive relative to the input
comparator. In this negative control the dangerous parameter is not
an extra symbol or an empty-support generator: it is the comparison
law for the trace arities. Checking a fixed finite table of traces,
or only their arity counts, cannot justify the intended independence.

The arity-comparison construction is now **kernel checked**:
[ArityDilator.lean](../ordinal-analysis-examples/OrdinalAnalysisExamples/ArityDilator.lean)
instantiates both normality laws and the finite-support contract,
proves no empty support labels and exactly one full-support trace
at each positive finite input, recovers an arbitrary hidden order,
and verifies literal finite-diagram camouflage. Its [exact
cofinality application](ARITY-CONTROL-ADDENDUM.md) shows how the
same comparison-only mechanism fabricates the entire calibrated
ceiling in a coherent family. This is paper-level use of the
checked generic construction, not a literal source-calculus
formalization of the listing cut preservation proofs.

**Ordinary value equality does not recover the trace operators (paper proof).**
Let F(X)=ω^(X+1), with its standard exponent-word presentation over
the input plus a distinguished last exponent, and G(X)=X+F(X).
Both are genuine finite-support ordinal functors. On every ordinal
ξ their values have the same order type, since ξ<ω^(ξ+1) and
ξ+ω^(ξ+1)=ω^(ξ+1). Nevertheless they are not naturally order
isomorphic: on the unique map 0→1, F sends the least element of F(0)
(the empty exponent word) to the least element of F(1); G sends
the least element of G(0) above the new X-prefix of G(1). An order
isomorphism on each input must preserve its least element, making
the naturality square impossible. Thus even exact equality of the
ordinary ordinal-valued functions on *all* well-orders does not
recover the support and comparison maps a collapsing notation
requires. A scalar-only comparison theorem is not itself a
support-aware compiler.

## Reflection and growth controls

The [general reflection and growth contracts](../ordinal-analysis/OrdinalAnalysis/ReflectionGrowth.lean)
keep external reflection, object-base equivalence, numerical domination,
next-stage growth, ordinary ordinal strength, theory extension, limit
union, finite-stage feasibility, coherent families and exact costs separate.
The [checked generic examples](../ordinal-analysis-examples/OrdinalAnalysisExamples/ReflectionGrowthAdversary.lean)
test several ways these contracts can be satisfied without an independent
ordinal notation.

**Certified-program diagonal clock.** Consider any recursively
axiomatized theory T with a decidable certified-total-program roster
(include proof-checking data in the code where needed), ordinary
arithmetic representation and standard computation traces. On input n
run every program certified by a code ≤n on every input ≤n. If all
halt, return one more than their maximum output, or zero if the
roster is empty. This is a deterministic partial recursive function
whose totality is equivalent to actual totality of every certified
program. The finite-roster graph version, unique least bound and
pointwise domination are kernel-checked as clockTotalIff,
leastClockUnique, and actualDominates. Under the usual source
representability assumptions this is equivalent to external
Σ₁ reflection: Σ₁ soundness gives true halting at each standard
input of any provably total program; conversely a false provable
Σ₁ existential sentence yields a certified-total program which
searches for its nonexistent witness and never halts. Every certified
total function is eventually strictly dominated, and iterating the
strict step max(n+1,C(n)) gives eventual next-stage domination.
This is deliberately a proof roster, not a native algebraic ordinal
analysis, despite exact reflection and growth.

**All-stream failed edges.** Let the roster instead consist of
certified recursive well-orders (or equivalent PR computation-receipt
lifts). For each finite code cutoff h and every infinite numerical
stream require a finite prefix in which each of the listed relations
has a failed adjacent descent edge. This is equivalent to external
truth of each listed WO theorem: use a cutoff containing any particular
certificate for one direction, and take a finite maximum of its
failure positions in the other. The actual generic finite-roster
equivalence is checked as allStreamIff. In an arithmetic theory with
the standard recursive-tree normal form for Π¹₁ sentences, the
external truth claim is the corresponding Π¹₁ reflection principle.
Adding this claim in a suitable sound extension can strictly increase
the recursive well-order norm. Even this stronger promotion test
therefore needs independent provenance of the generated relations.

**Feasibility, coherence and cost.** At stage n let the valid labels
be natural numbers m≥n, and require consecutive labels to agree.
Every stage is feasible, but there is no compatible infinite family:
the common retained value m fails at stage m+1. The generic
StageFeasibility witness and nonexistence of StageCoherence are
checked as stageFeasible and noCoherence. Likewise a single always
valid witness can be assigned any arbitrary numerical cost schedule
without changing feasibility or its logical strength; even the exact
least-cost law then holds. The arbitraryReceiptCost example checks
this explicitly. Comparing concrete receipt packings requires
equality of the nominated feasible cost spectra (or a separate
proof that the minima agree), not merely equivalent validity.
A growth bound from the length of actual failed-edge prefixes can be
less encoding-sensitive than a bit-cap bound, but must still specify
the stream and the counted operational events.

**Proof-free uniform cut selection (paper obstruction).** Suppose a
recursive initial-cut family O_n has fixed-cut WO proofs in T, and
each fixed successor extension has a fixed recursive presentation
whose code-level correctness is provable in T. A total recursive
selector s on arbitrary relation program indices cannot always
choose a cut which bounds every T-provably well-founded represented
order, even when the presentation is restricted to accepted
recursive WO indices. Use an acceptable general-recursive program numbering, with source-verifiable fixed-template specialization and universal-evaluation equations. The explicit recursion-theorem template e computes its own index, runs s(e), and invokes the fixed successor comparator at that cut. Because s is total on the ambient indices, the particular s(e)=n computation is finite; verifying its concrete trace and the fixed comparator-call equations in T gives the uniform comparator identity of e with O_n+1. Thus this specific e is T-provably WO without requiring T to prove uniform totality of s. This argument does not apply if the proposed e falls outside a restricted literal PR program grammar, or if s is merely partial on accepted inputs. But it is
strictly larger than the very cut selected for it. An effective
selector given an actual accepted WO proof, rather than just its
program index, is a different requirement. This argument requires
the stated representation and source-verification hypotheses; it
is not an obstruction to every partial or proof-directed compiler.

**Generic finite conflict duality.** The [finite conflict compiler](../ordinal-analysis/OrdinalAnalysis/FiniteConflict.lean) takes a finite list of edges E of relation labels and their actual strict relations R_e. A stream wins if some edge has a finite failed descent step for every one of its labels. Enumerate all finite sublists of the flattened roster that meet every edge; for each such hitting list H take the pointwise intersection of its relations. The all-stream winner assertion is exactly equivalent to well-foundedness of all these finite intersection relations (including the empty-edge and empty-family cases). The generic exact FiniteWFReduction dictionary and the no-infinite-descent equivalence are checked; pruning to minimal hitting sets is an optional finite optimization. This theorem neither fixes the origin of the finite conflict data nor supplies source adequacy. Using a proof-generated conflict roster would be another degenerate instance of the same law.

The [actual general-recursive self-index obstruction](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/UniformSelectorObstruction.lean)
now supplies a checked universal program template, its fixed-point code,
the accepted-index contradiction under explicit source comparator equality
and acceptance transport hypotheses, and the ordinary ordinal fact that a
successor extension cannot embed into its predecessor cut. It deliberately
does not turn the semantic recursion theorem into an object-theoretic
proof, or claim a fixed point within a syntactically total PR language.

**Bounded scalar probes do not bound arbitrary dilators (paper proof).**
Fix an infinite recursive well-order W, let Y be a recursive copy of
otp(W)+1 and enumerate its distinct elements as y_0,y_1,... . For any
recursive well-order B, define D_B(X) to be the Kleene--Brouwer order of
finite words of pairs (i_j,x_j) in the ordered alphabet N×X, comparing
the numerical component first. Admit a word precisely if the i_j form a
strictly B-descending sequence and y_j↦x_j embeds the finite initial
enumeration of Y into X. This is an effective finite-support functor:
its maps relabel all x_j, its support is their finite set, and the exact
image law follows by inverse relabeling. For any well-order X it has
no infinite path because B is well founded, and its alphabet is well
ordered. The KB theorem makes D_B(X) a well-order. Thus these are
genuine dilators, not merely functors that pass finite tests.

Drop the B-descending condition at X=W, allowing arbitrary natural
i_j, and call the resulting KB order A. A is one recursive well-order
independent of B: an infinite path would supply an embedding Y→W,
contrary to their types. Every D_B(W) embeds literally in A. But at
X=Y freeze x_j=y_j. The resulting subtree is the full tree of finite
B-descending sequences, with root rank otp(B). The KB position of
a node dominates its subtree rank (children strictly precede their
parent, so induction gives this inequality). Consequently the order
types of D_B(Y) are unbounded among recursive ordinals as B varies.

Even exact scalar probe values can be made identical. Choose the
recursive additively indecomposable ordinal Λ=ω^(otp(A)+1), and
put F_B(X)=D_B(X)+Λ, a genuine dilator with a fixed constant summand.
For every actual ordinal X≤otp(W), D_B(X) embeds A, hence
otp(F_B(X))=Λ independently of B. At Y the values remain unbounded
because they contain the first summand D_B(Y). The common scalar
bound at W can even be accompanied by effective embeddings into
the same Λ: send the A positions c to the exponent singleton ω^c
and send the final Λ summand to ω^otp(A)+γ.

Thus no rule depending only on any fixed bounded tuple of scalar
probe values (or their common ordinal bound) can give a recursive
upper bound for all effective dilators at Y. This is not a
restriction on a fixed independently generated family with
additional branch structure. In particular it does not prohibit a
compiler allowed to inspect the actual support/comparison data or
embedding graphs; those may retain the information absent from
the scalar probes. For finitely many probe ordinals take an
infinite recursive W bounding all of them.

**No finite positive certifier of arbitrary dilator preservation (Lean
checked).** The preceding arity construction also distinguishes actual
dilators from locally indistinguishable *non*-dilators. Take the natural
arity ordering as the baseline and, for any finite bound N, replace its
tail after N by the reverse natural order. Both have the same term
carriers, maps, supports and all finite diagram comparisons through N.
The modified order fails well-order preservation already at ω+1,
where its reverse-natural tail embeds. In particular every test using
only those diagrams that accepts the ordinary baseline falsely accepts
some non-dilator.

Even adaptive positive tests fail if an accepting transcript must
inspect finitely many finite diagrams. Such a transcript on the
baseline has a maximum input size N, and the modified operator has
the same answers throughout that transcript, including all adaptive
queries. The checked theorem
[`noFinitePositiveCertifier`](../ordinal-analysis-examples/OrdinalAnalysisExamples/FiniteTraceObstruction.lean)
formalizes the exact finite-observation locality premise and the
impossibility of accepting the baseline soundly. This is a black-box
restriction: a source-aware proof checker inspecting the operator's
defining equations or a supplied proof is not subject to that
premise. It is not a claim that testing finitely many instances in
addition to an actual uniform proof is worthless.

**Exact finite conflict prefix and metric dependence (Lean checked).**
Fix a finite family of hyperedges and a stream of relation tests.
Let τ_e be the first prefix length containing a failure of label e,
or ∞ if no failure ever occurs. The least settled prefix length is

    M = min_{A an edge} max_{e∈A} τ_e
      = max_{H a hitting list} min_{e∈H} τ_e.

Here min of an empty family is ∞ and max of an empty family is 0.
At a prefix of length n, the labels that have not failed hit every
edge exactly when the prefix is unsettled. This threshold argument
proves the equality, including the empty cases. The executable
[`scanState`](../ordinal-analysis/OrdinalAnalysis/FiniteConflictDeadline.lean)
keeps the still-live labels and earliest settled prefix, using only
one scan of the original tested transitions; it does not enumerate
hitting lists or repeatedly run a feasibility solver. The same
module checks exact minimality, nontermination and a generic
LeastWitnessCost dictionary for this nominated transition-count
metric. Computing a complete infinite-stream deadline is not
claimed decidable.

This metric is invariant under a representation change only when
the actual stream test history and counted step unit are preserved.
For any positive integer K, replace each step by K steps: K−1
genuine countdown transitions, then the original relation test.
[`FiniteConflictDelay`](../ordinal-analysis/OrdinalAnalysis/FiniteConflictDelay.lean)
implements a common finite countdown state extension, proves that
the delayed stream tests are exactly this stretched schedule and
that the least settled prefix scales by K. It also proves that
each nonempty intersection of the delayed relations is literally the
countdown extension of the old intersection, and preserves and
reflects its well-foundedness (lexicographic counter decrease in one
direction, an actual finite transitive-closure path in the other).
An empty hitting list corresponds to the universal relation on both
nonempty carriers, and is ill-founded on both. Therefore arbitrary
step subdivision changes the quantitative prefix metric without
changing the finite conflict well-foundedness condition. A proof of
fixed-stream receipt independence is not a proof of invariance under
changes to the counted step unit.

**Unsettled-tree rank (Lean checked).** Exact prefix timing on a
fixed stream is different from the ordinal rank of the tree of all
still-unsettled finite prefixes. The latter tree is literally the
finite union of the descent trees of the hitting-list intersections:
every retained prefix has a live hitting list, and each such live
list certifies that no edge is settled. Each constituent is hereditary,
so a discarded list cannot reappear on an extension.

The generic [finite hereditary union theorem](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/FiniteHereditaryUnionRank.lean)
proves well-foundedness of the union and identifies its rank at every
node as the maximum of the finitely many constituent ranks, assigning
rank zero to inactive constituents. The maximum decreases on every
union edge because any constituent active at the child was active at
the parent, and at least one such constituent strictly decreases.
Induction and the ordinary rank recursion prove equality, not just a
majorization. [The literal conflict instance](../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/FiniteConflictRank.lean)
uses actual finite lists of numerical observations, checks exact
equality of relations with the unsettled tree, and proves the same
rank formula at every node. A nonempty live history has rank equal to
the original intersection relation's rank at its latest value; the
empty root has rank the supremum of all those individual ranks plus
one (inside the supremum). These are tree ranks, not Kleene--Brouwer
linear order types. Even all-stream settlement need not give a finite
uniform upper bound on prefix lengths: for a singleton edge testing
descending naturals, arbitrarily long finite descents are legal.


## Cut elimination and edit progress depend on the source grammar

The [literal Stock obstruction](../arithmetic-calculus/ArithmeticCalculus/LiteralCutObstruction.lean) proves that the closed atom 0+0=0 is derivable in the original calculus, but not by any cut-free original Stock proof. The original one-cut proof has minimal cut count among proofs of that very sequent; no judgment-preserving replacement can strictly decrease it. The [guarded contrast](../guarded-sequent/GuardedSequent/Stock/LiteralCutContrast.lean) checks the actual executable normalization and the independently accepted guarded result of the same source proof. These are not obstructions to cut elimination in analytic reformulations.

- [Combined terminal-transport obstruction](editor-436/OrdinalAnalysisAdaptersEditor436/LiteralCutTransportObstruction.lean): for the literal original cut-free grammar, a controller whose finished output for this input is normal cannot have both `SourceTerminalLift` and `SourceNormalizationReflected` on that same run. Neither isolated contract is negated globally.
- [Actual Patch.issue counterexample](editor-436/OrdinalAnalysisAdaptersEditor436/EditDischargeObstruction.lean): a syntactically changed, independently accepted local replacement can retain the cut at the nominated site. Mere `EveryOwedEdit` coverage is not a discharge law. A stricter law could demand site discharge and independently measured progress; a uniform strict original cut-count decrease is impossible at the preceding minimal proof.

The exact separation is now registered in the API as two independently scoped contracts. [`StockEditCoverage.coverageStrictlyWeaker`](editor-436/OrdinalAnalysisAdaptersEditor436/StockEditCoverage.lean) proves that the actual caller-directed Stock editor satisfies `EveryOwedEdit` at the original owed-cut sites, while `OwedSiteDischarge` and `OwedEditMeasureDecrease` fail for the same selected edit relation, the literal residual cut at the unchanged site, and the literal original cut-count measure. For any checked subtree $p$ deriving $\Gamma\Rightarrow\Delta$, the checked edit can replace it by a cut on bottom between the right- and left-weakened copies of $p$. The sequent is unchanged, the selected edit genuinely changes the source, and the cut count becomes $1+2c(p)$. An actual one-cut root therefore gives the strict increase from 1 to 3. This is not an impossibility result for other source grammars, residual-site transports, measures, or more restrictive edit selectors.

## Scoped counterexamples on actual compiled families

- [Natural-valued descent fails](ground-reader-436/OrdinalAnalysisAdaptersGroundReader436/TupleNaturalObstruction.lean#L53): even an actual accepted RCA₀/WKL₀ two-coordinate comparison cannot have a strict map into the natural numbers. All (0,n) lie below (1,0), and the natural labels of the first family must increase without bound. The refutation fixes the target Nat, not larger ordinal targets.
- [Unary compiler cannot cover all accepted proofs](transfer-436/OrdinalAnalysisAdaptersTransfer436/WiderTypingRefutations.lean#L19): the same executable bounded-register compiler has a checked typing dictionary on its unary-measure admission domain, but fails the universal typing contract with the full original RCA₀/WKL₀ source domain. It does not rule out a different compiler, or the checked cofinal tuple grammar.
- [Positive certified finite cuts omit a name](transfer-436/OrdinalAnalysisAdaptersTransfer436/CertifiedCutRefutations.lean#L54): exact cofinality of the actual positive certified Buchholz cuts does not imply an exact-rank selector on the whole union notation. Zero is omitted, so not even a host-only selection map can realize all union names at their exact ranks with these programs.
- [Closing an edit session is not normalization](editor-436/OrdinalAnalysisAdaptersEditor436/TerminalNormalizationRefutation.lean#L29): the literal caller-directed editor closes and returns a checked one-cut proof unchanged. The positive guarded automatic normalizer is a different scope.
- [Level-preserving translation and same-row positivity](closed-opening-reader-436/OrdinalAnalysisAdaptersClosedOpeningReader436/BoardLevelObstruction.lean): the actual legal Feed can display a translated type of level m+1 despite its physical level m. A legal self-specialization also defeats the naive finite-product interpretation of stored folds. The original compressed reach predicate has both row-zero polarities, so the proposed direct positive grouping is unjustified. These do not refute an exact finite-level ordinal bound by other constructions.

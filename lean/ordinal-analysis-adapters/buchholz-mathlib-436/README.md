# Buchholz and ordinary ordinal interpretation

This optional adapter identifies the first fresh-marker cut D₀(D₁0) of the conventional finite-index Buchholz terms with the actual PAAnalysis CNF syntax and thereby with the entire ordinal interval below ε₀. It proves the lift and erase operations are inverse and preserve legal comparison. No full set-theoretic ψ hierarchy identification is inferred from this first-cut theorem.

The complete countable finite-index Buchholz union (including its actual PR comparator, structural fresh-marker cofinal sequences, and coding-dependent executable fundamental sequences for every limit) is in parameter-free-readers and parameter-free-readers-436. That development is Std-only.

## Independent ordinary ψ semantics and admissible-set benchmark

The optional Mathlib modules now verify the finite-index restriction of
[Buchholz (1986), *A new system of proof-theoretic ordinal functions*, §§1–2 and Theorem 3.7](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf)
by an independent ordinary-ordinal construction, not a notation rank.

- PrincipalWords: existence and uniqueness of normalized decreasing
  words of nonzero additive principals, by actual ordinal subtraction.
- OrdinaryPsi: transfinite recursion on ordinary ordinals α, forming
  finite-stage closures C_v(α) from all values below Ω_v, finite normal
  principal sums, and earlier eligible collapses. Cardinal bounds prove
  that ψ_v(α), the least missing ordinal, lies below Ω_{v+1}.
- OrdinaryPsiLaws: ψ has principal values, strict comparison on eligible
  arguments, unique provenance, the exact membership criterion, and
  C_v(α) ∩ Ω_{v+1} = [0, ψ_v(α)).
- TermInterpretation and Image: actual semantic legality and strict
  comparison are equivalent to the original generator syntax; every
  ordinal in C₀ is represented by a legal finite-index term.
- Horizon: the highest finite-index closure is the ordinary interval
  [0, ω^(Ω_m+α)) below ε_(Ω_m+1); its fixed-point iteration has exactly
  that epsilon horizon. AlphabetStability proves all lower closure
  memberships and the relevant ψ values are invariant under enlarging
  the finite collapse alphabet at that horizon.
- FreshCutInterpretation and FreshEffective: for every m>0 the actual
  legal-term cut below D₀(D_{m+1}(0)) is exactly isomorphic to the whole
  ordinary interval [0, ψ₀(ε_(Ω_m+1))). The numerical adapter reuses the
  existing literal PR code and comparator, and supplies limit sequences.
- UnionInterpretation: the full countable finite-index union is exactly
  the interval below the supremum of these independent ψ benchmarks.
- FullAlphabet: independent ordinary transfinite recursion for the
  original collapse alphabet of all finite indices and the limit index ω.
  FullStability verifies that the low closure at every finite horizon
  is unchanged in this full alphabet. OmegaBoundary proves by finite
  closure-stage witnesses that the union benchmark is exactly the single
  ordinary collapse ψ₀(Ωω). This identity is not a definition by the
  already-known union.

## The independently specified U operator

The relative positive-index grammar and its exact relabeling and support
laws are in the existing Std-only parameter-free-readers package.
BuchholzPadding proves normalized principal addition, generator bounds,
and the key strict comparison lemma. BuchholzUCollapse constructs the
actual collapse of the increasing U_n+1 blocks into legal index-zero
principals; BuchholzULower embeds each fixed-index principal fragment
into every collapse target by well-founded recursion on its genuine
low-atom supports. Here U_n+1 means the paper's U_n followed by one
separator, not the next positive-index level.
BuchholzUTransport proves the exact support carrier transport and
the Q_n-to-L_(n+1) high-principal embedding.

UBoundary uses these two directions to establish that the least ordinal
admitting this independently specified Bachmann–Howard collapse is
exactly ordinary ψ₀(Ωω). Its `leastCollapse` theorem supplies both actual
existence at that ordinal and minimality among all ordinal collapse
targets. This is the mathematical least-collapse characterization of
the paper's U boundary, not a new verification of a separate canonical
raw BH comparator or a literal object-Π¹₁-CA₀ well-order derivation.

BuchholzUFinite additionally proves that the actual padding collapse
restricts to every finite prefix N with all ordinary nested indices
bounded by 2N+2. UFiniteBoundary supplies existence of its least
ordinary collapse target, the explicit bound ψ₀(ε_(Ω_(2N+2)+1)),
and strict inequality below the full boundary ψ₀(Ωω). This is an
ambient bound on the finite least-collapse order; no literal
Π¹₁-CA₀ fixed-cut well-order derivation is inferred.

At m=1 this is the conventional Bachmann–Howard ordinal benchmark for
KP with infinity and ID₁. See also [Jäger and Rathjen, *Simplified cut
elimination for Kripke–Platek set theory*](https://home.inf.unibe.ch/gerhard.jaeger/22-simplified-cut-elimination.pdf).
The KP profile provides actual well-ordered notation, effective numerical
comparison, exact ordinary-ordinal isomorphism, and fundamental sequences.
It is **not** a formalized KP proof calculus, proof compiler, or an
independent proof of the classical KP calibration theorem. In particular
this release does not claim KPi or KPM ordinal analyses, nor a calculation of stronger admissible-set-theoretic benchmarks.

### Classical polynomial collapse prefix

`ClassicalPolynomialLower` defines the actual A1, A2 and A3 finite-support polynomial label orders with distinct separators, and proves the lower bounds ω^ω, ε₀ and Γ₀ for every ordinary collapse. `ClassicalPolynomialUpper` supplies matching ordinary collapses and the exact least-ordinal statements `a1Least`, `a2Least`, `a3Least`. The proof uses direct unary/row closure and ordinary Veblen functions from Mathlib, not arithmetic proof predicates. `omegaMarkerLower` and `epsilonMarkerLower` restrict any later collapse to the preceding polynomial prefix below its separator, and `a2MarkerExact` and `a3MarkerExact` verify the exact separator values in the exhibited matching collapses. These are ordinary least-collapse and separator theorems; the complete generated-syntax initial inclusion and fourth Goodstein boundary are separate obligations.

### Fourth-prefix Goodstein reduction

`HereditaryGoodsteinCore` defines hereditary coefficient words with strictly descending exponent lists, finite support, and literal lexicographic ordering. `GoodsteinA4Map` gives the actual A4 polynomial prefix, its next separator, and hereditary tail, and proves `a4CollapseIff`: ordinary collapse existence for A4 is equivalent to ordinary Goodstein collapse existence on exactly the same target ordinal. The proof constructs both conversions of collapses, with all required support inequalities. `GoodsteinEpsilon.goodTypeExact` and `GoodsteinA4Type.a4TypeExact` identify the uncollapsed orders G(ω) and A4(ω) as ε₀. These results formally reduce the fourth least-collapse boundary to the hereditary Goodstein collapse; identification of that least collapsed ordinal with the conventional Bachmann–Howard ordinal and generated-syntax initial inclusion are not asserted here.

### Fifth-prefix separator

`URemainder` extends the actual U label order by a support-free separator and an arbitrary finite-support ordered tail. Every ordinary collapse of this extended operator restricts below its separator to an actual U collapse; `marker_lower` therefore bounds the separator below by ψ₀(Ωω), and `tail_lower` shows every tail output strictly above that benchmark. These bounds apply to any tail, without a well-order preservation assumption on it. The exact generated marker and same-sort upper for the specific graded tail are distinct obligations.

### Fourth-prefix upper bound

The actual one-index Buchholz argument grammar admits a padded collapse of hereditary Goodstein terms. `GoodsteinIndexOne` proves the legal index-one generator property. `GoodsteinBuchholzEncoding` preserves lexicographic comparison, legality, bounded indices and the exact support/generator alternatives. `GoodsteinBuchholzUpper` constructs the collapse and proves both collapse inequalities. `GoodsteinOrdinaryUpper.a4Upper` transports it to an ordinary ordinal no larger than the conventional Bachmann–Howard benchmark and applies the checked A4 conversion. Thus the fourth least-collapse ordinal is at most the benchmark; the next construction proves the reverse inequality.

### Exact fourth classical boundary

`GoodsteinMultiplicities` builds an increasing reserve-bounded coefficient bank from an arbitrary ordinary Goodstein collapse; `GoodsteinWordEncoding` encodes the actual relative index-one words by hereditary exponent lists, bumping the multiplicity coefficient for repeated equal principals. `GoodsteinWordSupport` checks all support occurrences and reserve bounds, and transfers a genuine collapse to the relative word order. `GoodsteinLowerArg.lowValueStrict` embeds every actual bounded-index-one legal principal argument in the arbitrary collapse target by nested well-founded induction. `GoodsteinOrdinaryLower` then encodes every finite ordinary countable Buchholz word, preserving its order; an added head-coefficient wrapper forces all earlier label supports below the output. Hence `goodsteinLower` and `a4Lower` bound every collapse target below by the same conventional Bachmann–Howard ordinal. Together with the upper construction, `a4Least`, `goodsteinLeast`, and `a4LeastOrdinal` establish the exact ordinary least-collapse ordinal ψ₀(ε_(Ω₁+1)), independently of an unformalized Goodstein ordinal identification. This does not yet establish the generated-term initial-segment inclusion of all four successive prefixes in a single numerical syntax.

### Literal classical-prefix comparison

`ClassicalAnchorSyntax` uses the actual four label orders with finite support slots, exact coverage and an explicit prohibition on extraneous base constants. The reused neutral `SingleBH.Config.markerPredecessor` proves that the literal predecessors of each support-free separator are exactly admitted terms of the preceding cut (weights 2, 4, and 6). `ClassicalAnchorComparison` checks hereditary comparison and legality against the actual Goodstein syntax, and `ClassicalAnchorSubstitution` checks exact support substitution and comparison including polynomial fields. These are actual finite syntax and comparator initiality results; the ordinary least-collapse endpoint theorems above are separately proved.

### Exact generated initial intervals

`ClassicalAnchorCarrier` proves the fourth operator's actual label order is well-founded on the classical Bachmann–Howard interval, using the checked one-index interpretation. The reusable `OrdinaryLeastCollapse` constructs the pointwise least collapse recursively from a given ordinary collapse and proves its leastness law. `ClassicalAnchorLeastPrefix` and `ClassicalAnchorMarkerValues` restrict to polynomial prefixes and prove the matching upper/lower marker values. `ClassicalAnchorGenerated.generatedOmega`, `generatedEpsilon`, and `generatedGamma` identify precisely the three smaller generated sets as the initial ordinary intervals below ω^ω, ε₀, and Γ₀. `generatedAllComplete` proves every value in the full Bachmann–Howard interval has a finite generating derivation in the actual fourth operator: a first missing value would yield an ordinary A4 collapse into a smaller ordinal, contrary to the checked exact lower bound. These are all four exact generated initial intervals in one explicit least collapse. The independent literal slot comparator initiality above is separately checked; no claim is made here about a primitive-recursive interconversion between the two representations or the combined graded tail.

### Exact fifth-prefix marker, relative to a combined collapse

`UExactMarker` proves the exact support-preserving pullback and comparison reflection for U labels over an initial ordinal interval. If the actual U+1+Tail label order is well-founded and a combined ordinary collapse exists, the checked least-collapse construction gives `exactLeastMarker`: its separator has value precisely ψ₀(Ωω), not merely a lower bound. With transitivity of the combined label order, `generatedU` identifies its generated predecessors exactly as that ordinary initial interval. The assumptions are explicit: this theorem does not supply the combined collapse or the literal same-sort upper for the specific graded tails.

### Full ω-index Buchholz boundary

The actual all-index syntax in FullNumericOrder (with 0 encoding ω, and n+1 encoding n) has literal primitive-recursive legality and comparison and a well-ordered notation dictionary. FullImage identifies exactly the countable legal outer-zero terms with the independent ordinary interval below ψ₀(ε_{Ωω+1}); FullPaddedOrder proves the all-natural comparator has the same type, with invalid codes first. FullStrict proves the strict inequality above the finite-alphabet ψ₀(Ωω) benchmark. IndexedFixedpoint proves the exact finite support/principal comparison identities. These are host-level ordinal and numerical theorems, not yet a literal Z₂ proof of well-foundedness for this fixed full-index order.

### Host preservation and actual ambient collapse of U with a tail

The relative ψ interpretation independently embeds the actual positive-index words, with arbitrary opaque low atoms represented by additive principals below a chosen marker, into the ordinary ψ alphabet shifted by a finite number of indices. It proves eligibility, normality, strict comparison, and well-foundedness for every finite tag, then for the whole U label order. `U_interval_WF` applies in particular to every countable ordinal carrier and to ω₁, by taking a shift of one for the latter. `combinedWF` and `combinedTrans` transfer actual order properties from an ordered tail.

`CountableCollapse` is a reusable ordinary collapse construction: labels have finite support in ω₁, and below each countable bound the supported labels form a countable type. Transfinite recursion on the independently well-founded label order, with an explicit countable ω-stage closure at each label, produces the actual collapse and proves both collapse inequalities. `UCountability` checks the countability premise for the literal U grammar and its sum with a tail. `UAmbientCollapse` supplies an actual combined collapse and exact least generated U marker from these tail hypotheses. `UDilatorTail` discharges those hypotheses for any host well-order-preserving finite-support order functor that carries countable objects to countable objects. These are genuine host existence, well-order, and generated-boundary results; no same-sort arithmetic derivation of the combined fixed-cut well-order has been inferred.

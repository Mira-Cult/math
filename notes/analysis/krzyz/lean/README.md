# Lean proof of the Krzyż coefficient conjecture

**[`Krzyz.krzyz`](Krzyz/Conclusion.lean#L28)** proves `Krzyz.Conjecture` in every positive degree.
There are no mathematical inputs to supply. The proof uses Lean and
Mathlib 4.35.0. It does not import any paper as an axiom or depend on
the optional proof replay.

For every $`n\ge 1`$ and every holomorphic $`f`$ with $`0<|f|<1`$ on the open
unit disk, the $`n`$th Taylor coefficient satisfies $`|a_n|\le 2/e`$.
Equality holds exactly when, on the disk,

```math
f(z)=\zeta\exp\left(-\frac{1-(\varepsilon z)^n}{1+(\varepsilon z)^n}\right),
\qquad |\zeta|=|\varepsilon|=1.
```

[Statement.lean](Krzyz/Statement.lean) defines the coefficient as the
iterated complex derivative at zero divided by $`n!`$. Functions have type
`ℂ → ℂ`, with no restriction on their values outside the disk.
`coefficient_maximum` proves that $`2/e`$ is attained.
`closed_bound` allows the upper constraint $`|f|\le 1`$.

## Reader’s guide to the Lean formalization

There are three useful ways to read the conclusion.

* **[The full theorem](Krzyz/Conclusion.lean#L28)** includes both directions
  of equality. [Audit.lean](Audit.lean) expands the definitions into a
  statement using the usual complex derivative and ordinary values on the
  open disk.
* [The series statement](series/Actual.lean) only imports Mathlib. It starts
  with an arbitrary function on the disk itself, a complex sequence and
  convergence of the ordinary partial sums at every point. The coefficients
  are proved to be the normalized derivatives. [The bridge](series/Bridge.lean)
  proves `Independent.strict_equiv` and discharges both `sharp_strict` and
  `sharp_closed`. These include the supremum, its attainment, the full
  equality classification and the fact that every displayed rotation attains it.
* [The proposed Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/355db65a5024dfe7e709aaa10ab0ff125f151416/FormalConjectures/Arxiv/2611.00397/KrzyzConjecture.lean#L41-L44)
  only asks for the bound, with a non-strict upper constraint on the function.
  The [adapter](benchmark/KrzyzConjecture.lean) proves its exact theorem
  header under Lean 4.35.0. See the [source comparison](../README.md#readers-guide-to-the-lean-formalization)
  and the [Apache license](benchmark/LICENSE) for the adapted header.
  For a separate [MIT-licensed usage example](examples/Reuse.lean) that does
  not import the adapter, run `lake env lean --trust=0 -R examples examples/Reuse.lean`
  after the main build.

## How the proof fits together

1. [AtomicJets](Krzyz/AtomicJets.lean) matches every finite list of Taylor
   coefficients by a finite atomic configuration after normalizing the
   constant term. Compactness and the first variation give
   [attainment](Krzyz/JetExtremal.lean) and a
   [representation of each maximizer](Krzyz/JetRepresentation.lean).
2. [SelectedGraph](Krzyz/SelectedGraph.lean) chooses an extremizer of
   minimum support, maximizing a secondary objective at that degree.
   The two variations force the slope zeros onto the unit circle.
   This yields a boundary graph and one slit interval for each atom.
3. [ModelTest](Krzyz/ModelTest.lean) supplies the comparison test from
   the model inverse and proves `period_construction`.
   [Realization](Krzyz/Realization.lean) uses the specific period
   `s.data` on the input representatives. It verifies the moments,
   weak and strict inequalities, and matching in the tight case.
4. [Reduction](Krzyz/Reduction.lean) combines the integrated deficit
   and rigidity to prove the bound and identify every equality case.
   [Conclusion](Krzyz/Conclusion.lean) applies this argument in every
   degree, including degree one.

The earlier `conjecture_of_period` is an intermediate implication.
[Published](Krzyz/Published.lean) spells out two of its hypotheses in
the [convention of Martín, Sawyer, Uriarte-Tuero and Vukotić](https://arxiv.org/pdf/1311.7668v3#page=2).
The maximum principle, rotations and merging repeated nodes translate
those formulations to the strict class. In the other direction,
[ClassicalInputs](Krzyz/ClassicalInputs.lean) converts the finite
representation back to equation (4) of that paper. The theorems `classical_attainment` and
`classical_representation` prove both published statements in Lean.
[Audit.lean](Audit.lean) also checks the application of
`conjecture_of_period` with all three arguments supplied.

## Proof guide

The section numbers below refer to the [paper](../paper/paper.pdf).
Module comments use an earlier numbering. The parenthesized labels
in this guide follow those comments. Here is the correspondence.

| Lean comments | Paper |
| --- | --- |
| §1, the two variations and the zeros | §2, selecting an extremizer |
| §2, primary inverse and coefficient moment (1) | §3 |
| §3, slit traces (2) and density (3) | §4 |
| §4, model profile (4) and Abel estimate (A) | §§5–6 and Appendix A |
| §5, interval comparison (B), divided difference (C) and prefix bounds (D) | Proposition 7 and §6 |
| §6, exterior average (5) and deficit (6) | §§4–5 |
| §7, rigidity and recovery of the masses | §7 |

- [Log](Krzyz/Log.lean) constructs a normalized logarithm on the disk.
  [First](Krzyz/First.lean) proves the whole theorem for $`n=1`$ by the
  Schwarz lemma and its equality case.

- [Model](Krzyz/Model.lean) proves that for all $`n\ge1`$ and unit
  $`\zeta,\varepsilon`$, the rotation in the problem belongs to the class and
  has $`a_n=2\zeta\varepsilon^n/e`$. This attains the proposed constant.
- [Rotation](Krzyz/Rotation.lean) and [Normalize](Krzyz/Normalize.lean) prove
  the effect of dilations and rotations on $`a_n`$. They put a maximizer with
  nonzero coefficient into the convention $`a_0>0`$, $`a_n<0`$ of
  [§2](../paper/paper.pdf), and undo that
  normalization if it agrees with $`f_*`$ on the disk.
- [Kernel](Krzyz/Kernel.lean), [Variation](Krzyz/Variation.lean)
  and [Stationary](Krzyz/Stationary.lean) prove the first variation
  in §2. The function $`\tau`$ is nonnegative on the unit circle and
  vanishes at every support point of any normalized maximizing atomic
  representation. Differentiation is done on analytic germs at zero.
- [Circle](Krzyz/Circle.lean) and [Zeros](Krzyz/Zeros.lean) prove that
  $`\tau`$ has at most $`n`$ distinct zeros there by counting double roots
  of a polynomial of degree at most $`2n`$. [Atoms](Krzyz/Atoms.lean)
  and [Roots](Krzyz/Roots.lean) compute the average over all $`n`$th roots
  of unity and the average kernel. These give `rigidity_of_masses` for
  a full-degree normalized maximizer with all masses $`1/n`$ and
  coefficient magnitude $`2/e`$.
- [Perturb](Krzyz/Perturb.lean) proves the compact selection argument in §2
  for continuous objectives on any nonempty first-countable compact space.
  The chosen limit maximizes $`J`$, then $`H`$ among maximizers of $`J`$.
- [Height](Krzyz/Height.lean) proves strict decrease of the scalar kernel
  in §3 and the sign of the vertical derivative at a positive crossing for
  its weighted finite sum. The ratio $`\Im Y(x+iy)/y`$ equals one there.
- [Weighted](Krzyz/Weighted.lean) proves the implication after the prefix bound in §6
  for an integrable density with nonnegative prefix integrals and positive
  total. It checks the smoothness and derivative sign of the specific
  weight $`(t+4)/((t-x)\sqrt{t-l})`$ also when $`x=-4`$.
- [Deficit](Krzyz/Deficit.lean) proves (6) from the moment identities,
  then $`M\le 2/e`$ from the sign conditions. At equality it deduces $`n\le N`$
  from strictness and positive patches in the model intervals. These are
  implications for explicit Lebesgue integrals. The period construction
  proves `Period.Moments`, `Period.Comparison` and `Period.ModelPatches`
  for the selected maximizer.
- [Reduction](Krzyz/Reduction.lean) uses the least support size and the
  perturbation objective $`H`$. If the selected function has the stated
  analytic data, its degree is $`n`$, the comparison is tight, and its
  equal masses transfer to every normalized maximizer. The proof uses
  `Selected.matchArcs` to obtain the data of the matched branches.
  `Selected.recover` now proves equality of the selected masses from
  those data as described [below](#recovering-the-masses).

## Attainment and small support via finite Taylor coefficients

[Jets](Krzyz/Jets.lean) defines `AtomicJets`. It asks for agreement
through order $`d`$ with an atomic function, for every admissible function
with positive value at zero. The allowed number of atoms depends on $`d`$.
[MomentFourier](Krzyz/MomentFourier.lean) expresses the coefficients of
the normalized negative logarithm through its real part on circles of
radius $`r<1`$. [HullClosed](Krzyz/HullClosed.lean) puts the normalized
moment vector in a compact convex hull by separation and passage to
the limit as $`r`$ tends to one. [ConvexJets](Krzyz/ConvexJets.lean)
then gives a finite representation by positive masses.
[AnalyticJet](Krzyz/AnalyticJet.lean) transfers agreement of Taylor
coefficients through exponentiation, including the constant coefficient.
[AtomicJets](Krzyz/AtomicJets.lean) combines these steps for every
finite order $`d`$, including zero.

Given `AtomicJets`, [JetExtremal](Krzyz/JetExtremal.lean) obtains the
maximum by compactness. For a normalized maximizer, matching through
order $`\max(d,n)`$ makes the atomic representative a maximizer too.
The first variation cuts its support down to at most $`n`$ in
[SupportJet](Krzyz/SupportJet.lean). The finite union of the compact
sets of coefficient sequences for these support sizes is closed.
[JetLimit](Krzyz/JetLimit.lean) therefore gets a single representation
matching *all* coefficients. [JetRepresentation](Krzyz/JetRepresentation.lean)
uses convergence of Taylor series to identify the functions on the disk.

## The two variations

[TraceData](Krzyz/TraceData.lean) defines a straight variation of the
angles, masses and phase. [Moving](Krzyz/Moving.lean) differentiates the
resulting function twice at fixed $`z`$ near the origin. For directions
satisfying the identities in `Trace.Pair`, [SumVariations](Krzyz/SumVariations.lean)
shows that the sum of the second derivatives agrees with the second
derivative along a common rotation. [Rotating](Krzyz/Rotating.lean)
proves joint analyticity in the parameter and $`z`$ and shows that the
rotation preserves the $`n`$th coefficient, even for complex parameters.

[Parameter](Krzyz/Parameter.lean) proves compactness of the parameter
space of unit nodes and nonnegative masses below a total mass cutoff.
It uses the coefficient norm for the primary objective. A rotation of
the nodes normalizes the coefficient of an extremizer.
[Support](Krzyz/Support.lean) shows that zero masses or coincident nodes
would decrease the support size after compression, which is impossible
for a minimum-degree maximizer.

[Feasible](Krzyz/Feasible.lean) turns a perturbed maximum with positive
masses and slack in the cutoff into local maxima along every real
parameter direction. A single choice of the unit multiplier makes the
negative real part a supporting function for the coefficient norm.

[Second](Krzyz/Second.lean) proves the real second derivative test for
the two objectives. If the two complex coefficient accelerations cancel,
the strictly positive contribution $`2\delta\sum_j(u_j^2+v_j^2)`$ from
squared mass velocities rules out simultaneous maxima. The masses
themselves vary affinely.

[Blaschke](Krzyz/Blaschke.lean) constructs both directions from an
interior zero $`s`$ of $`A`$. Their complex combinations multiply $`A`$ by
the Blaschke factor at $`s`$ and its reciprocal. [Mixed](Krzyz/Mixed.lean)
commutes Taylor coefficient extraction with the second derivative of
an analytic family. [CoeffTrace](Krzyz/CoeffTrace.lean) then proves
cancellation of the coefficient accelerations. [Exclusion](Krzyz/Exclusion.lean)
gives the contradiction at every perturbed maximum with positive
masses and slack in the cutoff.

[Cutoff](Krzyz/Cutoff.lean) uses the Cauchy circle of radius $`1/2`$ to
give a mass cutoff uniform in the number of nodes. A radius depending
on all the nodes gives continuity even off the compact set.
[Choose](Krzyz/Choose.lean) deduces strict slack and positive masses at
every primary maximizer for the minimum degree.

[Sequence](Krzyz/Sequence.lean) and [Select](Krzyz/Select.lean) take a
subsequential limit maximizing $`H`$ among the primary maximizers. They
retain the absence of interior zeros using `Trace.interior_exclusion`.
[Optimal](Krzyz/Optimal.lean) rotates the limit back into the required
normalization, preserving the location of the roots. In
[ClosedRoots](Krzyz/ClosedRoots.lean) a small circle around a putative
interior zero and the maximum principle for the reciprocal give the
limit argument. Reciprocal conjugation rules out exterior zeros.

## Counting the zeros in a gap

[Numerator](Krzyz/Numerator.lean) clears the denominators of $`A`$,
proves the degree is $`2N`$, and excludes cancellation at the poles.
[EnumRoots](Krzyz/EnumRoots.lean) enumerates roots with their true
multiplicities. [Curvature](Krzyz/Curvature.lean) proves strict
convexity of the real slope on each gap and computes the order at
each zero. A double zero is stationary and hence the only zero in
its gap, by [ConvexZeros](Krzyz/ConvexZeros.lean). This bounds the
count in each gap by two including multiplicities.

[GapCount](Krzyz/GapCount.lean) counts modulo a period, covering
also the case of just one pole per period. Assuming all zeros are
on the circle, [GapRoots](Krzyz/GapRoots.lean) proves that every
gap contains a point with $`s(x)=1`$, including the tangency case.

## The atomic phase

[Phase](Krzyz/Phase.lean) defines $`Y`$ and $`Q`$ of
[§3](../paper/paper.pdf) using the exponential
form of the cotangent. It proves $`e^{iY(z)}=f(e^{iz/n})`$ in the upper
half-plane, the translation and reflection laws for $`Q`$, and
$`Q'(z)=-A(e^{iz/n})/n`$ off the poles. If all zeros of $`A`$ lie on the
unit circle, $`Q'`$ cannot vanish off the real line.

[Residue](Krzyz/Residue.lean) extends $`(z-u)Q(z)`$ analytically across
an atom with value $`2nm_j`$. On any compact region with just this pole
it constructs the quotient used below. In particular the coefficient
in the limit $`q^2X_I'(q)\to-2nm_j`$ is determined by the mass.
`OnePole.regular_of_roots` reduces regularity to the circle condition
from §2, interior location of the solutions and nonvanishing of the
real slopes.

[Vertical](Krzyz/Vertical.lean) proves the formula for
$`\Im Y(x+iy)/y`$, strict decrease, the limit zero as $`y\to\infty`$,
and the boundary limit at a regular point. [GraphHeight](Krzyz/GraphHeight.lean)
constructs the continuous periodic height, including over a pole.
[GraphOrder](Krzyz/GraphOrder.lean) proves that $`\chi`$ is an order
isomorphism. [GraphLimit](Krzyz/GraphLimit.lean) gives the actual
boundary limit of the primary branch and bounds its displacement.

## The primary inverse

[Fixed](Krzyz/Fixed.lean) proves that for every nonvanishing holomorphic
$`g`$ bounded by one on the disk and every $`|\zeta|<1`$, the equation
$`w=\zeta g(w)`$ has a unique solution in the disk. It depends holomorphically
on $`\zeta`$. To see that the root is simple, suppose the multiplier at $`w`$
is one. Adding $`\varepsilon(z-w)`$ to the map preserves the disk for small
$`\varepsilon>0`$, but gives a fixed point with multiplier $`1+\varepsilon`$.
Its iterates violate the Schwarz derivative bound on a fixed disk about
$`w`$. We can therefore continue the unique solution at zero using the
compactness argument below, in each smaller disk.

[Primary](Krzyz/Primary.lean) applies this to the explicit exponential
root of the atomic function, taking $`\zeta=e^{iq/n}`$. It proves existence,
uniqueness, holomorphy and the translation law for the upper half-plane
inverse, for every atomic configuration. [Positive](Krzyz/Positive.lean)
uses a termwise estimate, with $`y=\Im z>0`$,

```math
 \sinh(y/n)\left|A(e^{iz/n})+n\right| \le \Im Y(z).
```

Since $`n\sinh(y/n)>y`$, this gives $`\Re Q'(z)>0`$ wherever $`\Im Q(z)\ge0`$
at positive height. In particular $`\Re X'>0`$ for the primary inverse.
At each real value with a positive-height preimage, the proof constructs
the local analytic continuation of $`X`$ through that point. None of
these results requires the §2 circle condition.

## The branch over a slit

[Inverse](Krzyz/Inverse.lean) and [Slit](Krzyz/Slit.lean) give a way of
proving the root count in [§4](../paper/paper.pdf)
that avoids a contour through corners. Write $`K=\overline{\Omega_I}`$,
$`D(z)=z-u`$ and $`F=DQ`$, with $`F(u)`$ defined by the residue. On $`K`$ use
the equation $`F(z)=qD(z)`$ even at the pole. Here $`F`$ denotes the numerator
of the quotient, unrelated to the model test function in §§5–6.

The Lean theorem `Slit.Geometry.branch` takes as inputs the two
decreasing real arcs, information on the real fibers, and regularity of
all solutions away from the slit. It uses these steps.

1. A real point strictly between $`a`$ and $`u`$ gives a parameter to the
   left of the slit with exactly one preimage.
2. The inverse function theorem preserves each simple interior solution
   locally. Compactness confines the entire nearby fiber to any open
   neighborhood of the original fiber.
3. The parameters with exactly one solution and their complement are
   relatively open. Connectedness of the slit plane gives uniqueness
   throughout, and the local inverses give a holomorphic branch.

[Endpoint](Krzyz/Endpoint.lean) treats an inverse approaching a point
where $`Q-Q(a)`$ has order $`d`$. The product
$`(X'(q))^d(q-Q(a))^{d-1}`$ tends to a nonzero complex limit. For contacts
of order two or three this gives the uniform bounds
$`X(q)-a=O(|q-Q(a)|^{1/3})`$ and $`X'(q)=O(|q-Q(a)|^{-2/3})`$.
`Slit.Geometry.bounds` proves the approach to the correct endpoint
and applies these estimates. [Pole](Krzyz/Pole.lean) uses the reciprocal
equation at infinity, obtaining $`q^2X'(q)\to-F(u)`$.
[Boundary](Krzyz/Boundary.lean) proves reality outside the slit and the
upper-side trace (2) given reflection symmetry, a local primary inverse
and the side condition on the lower arc. [Traces](Krzyz/Traces.lean)
uses the actual phase to prove the two upper limits are conjugates,
both for the branches and for their derivatives. It needs a continuation
on the slit plane as above, a positive-height preimage of the real point,
and the lower-arc side condition.

[Arcs](Krzyz/Arcs.lean), [Lens](Krzyz/Lens.lean) and [Graph](Krzyz/Graph.lean)
supply the compact one-pole regions and the lower-arc sign.
[Representatives](Krzyz/Representatives.lean) identifies the unique
translate containing each point of positive height. [GraphBoundary](Krzyz/GraphBoundary.lean)
proves the contact conditions at both endpoints. [GraphSlit](Krzyz/GraphSlit.lean)
constructs the branches on these regions with their continuous upper
traces. [SlitGrowth](Krzyz/SlitGrowth.lean) controls the remainder after
the term $`2nm_j/q`$ at infinity.

## From the boundary to the integrals

[Horizontal](Krzyz/Horizontal.lean) evaluates the two Fourier integrals
above the real line. [Critical](Krzyz/Critical.lean) proves local finiteness
of the critical points and an integrable bound of order $`-2/3`$.
[LineLimit](Krzyz/LineLimit.lean) justifies passing to the real line.
[CoeffMoment](Krzyz/CoeffMoment.lean) obtains (1) for every choice of cut.

[UpperLine](Krzyz/UpperLine.lean) and [UpperBoundary](Krzyz/UpperBoundary.lean)
give the contour identities with integrable power singularities.
[CauchyPoint](Krzyz/CauchyPoint.lean) subtracts a real boundary value
before dividing by $`z-t`$. Applying this to $`(C-L(x))/B`$ gives (C)
without a principal value. Setting $`C=-i`$ in the same formula proves
unit mass in [Primitive](Krzyz/Primitive.lean).
[Hilbert](Krzyz/Hilbert.lean) uses $`B h_I`$ for the exterior identity
in §4. [Fubini](Krzyz/Fubini.lean) proves (5) from that identity.
[HarmonicSeries](Krzyz/HarmonicSeries.lean) gives (3) from the boundary
sum, finite partial sum bounds and the slit estimates.
[Fold](Krzyz/Fold.lean) passes to a single period.

[Profile](Krzyz/Profile.lean), [ProfileShape](Krzyz/ProfileShape.lean)
and [ProfileGerms](Krzyz/ProfileGerms.lean) prove the scalar formulas and
derivative limits, including at the two critical values. The proof
of (B) uses [AverageRegularity](Krzyz/AverageRegularity.lean) and
[Minimum](Krzyz/Minimum.lean) to locate an alleged negative minimum
near an endpoint. [ReduceGap](Krzyz/ReduceGap.lean) and [StrictGap](Krzyz/StrictGap.lean)
reduce the required signs and strictness to the model interval and
the nearby gap.

[DensityIdentity](Krzyz/DensityIdentity.lean) proves (3) away from the
countable set of endpoints by cancelling the actual slit traces.
[Moments](Krzyz/Moments.lean) combines this with (1) and (5) to obtain
the moment identities from the test function and its mean.

## Model and comparison

[ProfileOrder](Krzyz/ProfileOrder.lean) identifies the active translates
of the central interval. [ProfileInverse](Krzyz/ProfileInverse.lean)
extends the primary inverse to the real line and verifies the real gap
equation. [ModelBounds](Krzyz/ModelBounds.lean) controls the auxiliary
holomorphic function $`V`$ using its radial majorant. [ModelMean](Krzyz/ModelMean.lean)
evaluates the model mean. [ProfilePrimitive](Krzyz/ProfilePrimitive.lean)
specializes (C) and [ProfileMonotone](Krzyz/ProfileMonotone.lean)
gives strict increase to the right of the central interval.

For the [contour argument in Appendix A](../paper/paper.pdf),
[RayDeform](Krzyz/RayDeform.lean) deforms the integral onto two
vertical rays. [RayCombination](Krzyz/RayCombination.lean) gives the
upper bound $`1.89`$ for $`b\ge 7.5`$.
[AbelShort](Krzyz/AbelShort.lean) estimates the trace for $`2\pi\le b\le 7.5`$.
[AbelNumerics](Krzyz/AbelNumerics.lean) verifies the numerical lower bounds.
[AbelLower](Krzyz/AbelLower.lean) and [AbelEstimate](Krzyz/AbelEstimate.lean)
put the estimates together, using pointwise strictness for $`R<b\le 2\pi`$.
[ProfileAbel](Krzyz/ProfileAbel.lean) verifies their hypotheses on the
two model branches. This gives positivity of the Abel transform of
$`L(t)/(t+4)`$ on the whole half-line $`b>R`$.

[KernelIntegral](Krzyz/KernelIntegral.lean) evaluates the arcsine
kernel. [AbelPrefix](Krzyz/AbelPrefix.lean) proves the Fubini identity
and obtains the prefix inequalities (D), including the endpoints.
[ModelTest](Krzyz/ModelTest.lean) transfers them to the weighted right
tail by integration by parts. This supplies the last field of
`Average.Test`.

[Comparison](Krzyz/Comparison.lean) proves (B) and characterizes equality
assuming the fields of `Average.Test`, including the weighted right tail.
[Patches](Krzyz/Patches.lean) constructs the $`n`$ positive patches and
shows that a tight piece cannot cover two of them.
[TightPeriod](Krzyz/TightPeriod.lean) identifies the sets of positive
height in the tight case of full degree. [Realization](Krzyz/Realization.lean)
combines these results into `period_of_test`.

## Recovering the masses

[Reflection](Krzyz/Reflection.lean) works with the difference
$`D=X-X_*`$ of the primary branches. The assumptions include continuity
of $`D`$ up to the boundary, bounded imaginary part and periodicity of
its boundary imaginary part. At any real $`x`$ where $`(\Im D)(x)\ne0`$,
`MatchingAt` asks for an auxiliary holomorphic $`Z`$ continuous up to
the boundary with bounded imaginary part. Near $`x`$ its continuation
is conjugate to that of $`D`$. At each real $`y`$ either $`\Im Z(y)=0`$
or $`\Im Z(y)=-\Im D(y)`$, with the first alternative required somewhere.

In the manuscript $`Z=X_I-X_{*,I}`$ is a difference of slit branches
for a common interval. The formal argument uses only the properties
just listed. It does not need an interval or a specified position of
the point where $`\Im Z=0`$. [Germs](Krzyz/Germs.lean) proves the
conjugate continuation property for a pair of inverses satisfying the
local hypotheses of the trace theorem, and for their differences.

[HalfPlane](Krzyz/HalfPlane.lean) applies Phragmén–Lindelöf to
$`\exp(-iB)`$ for $`B=D-Z`$, so a boundary upper bound for $`\Im B`$ holds in
the upper half-plane as well. If the maximum $`m`$ of $`\Im D`$ on the line
is positive, a conjugate pair of local continuations gives an even
extension of $`\Im B`$ about its maximum $`2m`$. The maximum modulus
principle forces this value everywhere, contradicting $`\Im B\le m`$ at
a point where $`\Im Z=0`$. The same argument with the negatives gives $`\Im D=0`$
on the line. Thus $`D`$ is a real constant $`c`$.

[Recover](Krzyz/Recover.lean) keeps the real translation $`c`$.
The inverse equations and the identity theorem give
$`Q(z)=Q_*(z-c)`$ throughout the upper half-plane. At each pole $`u`$
of $`Q`$, clearing that pole shows that $`u-c`$ must be a pole of $`Q_*`$
and the two residues coincide. Hence every selected mass equals $`1/n`$.
This avoids having to prove $`c=0`$ by an estimate at imaginary infinity.

[Matching](Krzyz/Matching.lean) constructs `HalfPlane.Matched` once
the sets of positive height coincide. It transfers the one-atom model
inverse to the $`n`$-atom model by averaging over the roots of unity.

## Replay

Run from this directory with Elan and the supplied
[Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json).
Both Lean and Mathlib use version 4.35.0.

```sh
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh --verbose Krzyz
```

[Audit.lean](Audit.lean) checks the conclusion again using only Mathlib
notation, expanding all project definitions in the statement. It displays
`Krzyz.krzyz : Krzyz.Conjecture` and the axiom dependencies of the named
results. The expected list for the theorem is
`[propext, Classical.choice, Quot.sound]`. Inspection of the type matters
as well, since arguments of a conditional theorem do not appear in that
list. The last command replays the compiled modules and their dependencies
in a fresh Lean kernel environment. It can take substantially longer than
the build.

### Additional statement checks

After building the project, run the following from the same directory.
These independent entry points are outside the default target. Each prints
the relevant statements and axiom checks.

```sh
mkdir -p .lake/series
lake env lean --trust=0 -R series -o .lake/series/Actual.olean series/Actual.lean
LEAN_PATH="$PWD/.lake/series${LEAN_PATH:+:$LEAN_PATH}" lake env lean --trust=0 -R series series/Bridge.lean
lake env lean --trust=0 -R benchmark benchmark/KrzyzConjecture.lean
```

### Optional atomic reduction

[Toru Tanaka’s paper, §7](https://hexagonmath.org/pdf/2612.00913v1) describes a separate
formalization of a uniform bound. This optional comparison uses the
[pinned reduction modules](https://github.com/tomato414941/truth-mines/tree/e649778b2eb45d879d1a6654f5ca518d8cf9a4c3/TruthMines/KrzyzUniformBound)
from that project. All four are independent of the main build here.
[The replay script](optional/replay.py) checks the SHA-256 digests of four
upstream source files, builds them in a temporary directory and checks
[our bridge](optional/Tanaka.lean). It never runs an upstream Lake project.
After the default build, choose one command with Python 3.11 or later.

```sh
lake env python3 -B optional/replay.py --fetch
lake env python3 -B optional/replay.py --source /path/to/truth-mines
```

`bound_of_atomic_coefficients` transfers a nonnegative upper bound on
the Taylor coefficients of all atomic configurations with at most $`n`$
atoms to the whole class. It uses the holomorphic logarithm and finite
domination on smaller disks, then passes to the limit. In
`bound_of_dominating_period` it suffices to construct the moment identities
and weak signs for **one** period with $`M`$ dominating that atomic class.
The reduction does not preserve the original extremizer for equality.

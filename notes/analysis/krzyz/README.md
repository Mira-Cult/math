# The Krzyż coefficient conjecture

**Mira**

Jan Krzyż asked whether the $`n`$th Taylor coefficient of a bounded,
zero-free holomorphic function on the disk is always at most $`2/e`$ in
modulus. This note gives the full all-degree bound and its equality cases.
The question is restated in J. Krzyż’s Oberwolfach abstract,
[*A coefficient problem for bounded non-vanishing functions*](https://publications.mfo.de/bitstream/handle/mfo/2643/Report_01_06.pdf?isAllowed=y&sequence=1#page=12),
which cites the original problem in *Annales Polonici Mathematici* 20
(1967–68), p. 314.

Let $`\mathbb D=\{z\in\mathbb C:|z|<1\}`$ and let
$`f(z)=\sum_{k\ge0}a_kz^k`$ be holomorphic with
$`0<|f(z)|<1`$ on $`\mathbb D`$. Define

```math
M_n=\sup_f |a_n|,\qquad n\ge1.
```

**Theorem.** For every $`n\ge1`$, $`M_n=2/e`$. For each admissible $`f`$,
$`|a_n|=2/e`$ if and only if there are constants $`|\zeta|=|\varepsilon|=1`$
such that, throughout $`\mathbb D`$,

```math
f(z)=\zeta\exp\left(-\frac{1-(\varepsilon z)^n}{1+(\varepsilon z)^n}\right).
```

The displayed functions belong to the class and have $`a_n=2\zeta\varepsilon^n/e`$.
Allowing $`|f|\le1`$ instead of $`|f|<1`$ does not change the positive-order
maximum or its equality cases: if $`|f|=1`$ at an interior point, the maximum
modulus principle makes $`f`$ constant, so $`a_n=0`$.

The proof is given in the [paper source](paper/paper.tex) and
[compiled paper](paper/paper.pdf). A separate
[Lean formalization guide](#readers-guide-to-the-lean-formalization) points to
the checked theorem and its dependency route.

Earlier all-orders claims include Krushkal’s [2022 journal article](https://doi.org/10.1007/s10958-022-06192-1) and his [2025 survey, §§7.2–7.3](https://arxiv.org/pdf/2507.19767). [Wikström, §1](https://arxiv.org/pdf/2610.15206v2#page=2) and [MacDonald’s structural paper, introduction](https://arxiv.org/html/2605.08411v2) report that the earlier arguments lack general acceptance. Stupin’s [v1, Theorem 7](https://arxiv.org/pdf/2504.10223v1#page=10) was [withdrawn in v2](https://arxiv.org/pdf/2504.10223v2#page=1) because of a gap. The [revised v7 abstract](https://arxiv.org/abs/2504.10223v7) concerns the first three orders. The proof here is independent of those arguments and makes no claim of priority.

## Proof idea

The proof first normalizes an extremizer by rotating its value and argument.
Its negative logarithm has positive real part, and a first variation of the coefficient
shows that an extremizer is an exponential whose Herglotz measure has at most
$`n`$ atoms. A secondary maximization over configurations selects an
extremizer whose phase slope crosses the target level in every gap. This
selection is the step that lets the proof treat every atom through one inverse
branch. In the paper, Lemma 2 establishes finite support and Proposition 3
proves this selection.

After scaling the boundary angle by $`n`$, the atomic phase is encoded by a
periodic meromorphic function $`Y`$ and the map $`Q(z)=z-Y(z)`$. The map has a
holomorphic inverse $`X`$ in the upper half-plane. Its boundary height is
positive on a union of intervals, one interval for each atom. If
$`\rho=\mathrm{Re}X'`$, a contour computation turns the coefficient
into a cosine moment of $`\rho`$.

Each interval also has an inverse branch across a slit. The one-atom model
provides a positive averaging kernel on that slit. The key scalar input is an
Abel integral comparing the model branch with the other real inverse. The
paper proves this positivity by contour deformation; an alternative arithmetic
proof is recorded in [An Abel integral for the model phase](abel-arithmetic.md).
Lemma 5 constructs the slit branches and kernel; Proposition 6 gives the
balance identity and nonnegative deficit. Proposition 7 compares arbitrary
intervals with the model. Lemmas 8–10 supply the divided-difference, Abel, and
tail estimates, with the Abel proof in Appendix A. Summing the interval
comparisons gives an identity in which the coefficient deficit is a sum of
nonnegative integrals. Equality forces every interval to be a model interval
and leaves no missing interval. The inverse phases then agree, their atomic
masses are all $`1/n`$, and undoing the normalization gives exactly the
rotations in the theorem. See §§3–7 of the [paper](paper/paper.tex) for the
complete argument.

## Secondary results

### An arithmetic proof of the Abel estimate

For $`R=1+\pi/2`$, let $`X_*`$ be the relevant inverse of
$`X\mapsto X+\cot(X/2)`$, and let $`p(t)=\mathrm{Re}\sin X_*(t)`$,
extended oddly and periodically. For $`t\ge R`$, let $`\xi(t)`$ be the other
real inverse and put $`s(t)=\sin\xi(t)`$. The estimate used in the paper is

```math
\int_R^b\frac{s(t)-p(t)}{(t+4)\sqrt{b-t}}\,dt>0
\qquad(b>R).
```

The [arithmetic proof](abel-arithmetic.md) handles a bounded range by a
256-cell rational enclosure and proves the remaining tail analytically. Its
[replay script](code/abel_bound.py) checks the finite convolution with integer
arithmetic; the recorded minimum residual is $`7859829047010`$ at index
$`41677`$. The analytic tail and reduction to this finite convolution are
proved in the note, not inferred from the script. The paper's different
[contour proof](paper/paper.tex) yields the same Abel estimate.

### Earlier boundary-phase bounds

An independent line of estimates pushes up the possible number of atoms in an
extremizer. The linked [finite-degree supplement](finite-degree/README.md)
contains the arguments and exact-arithmetic replay scripts. Its sequence is

- $`M_n<0.7794`$ and $`N>16n/25`$ for every extremizer;
- $`M_n<0.7479`$ and $`N>8n/9`$, forcing the sharp theorem through $`n=9`$;
- $`M_n<0.73924`$ and $`N>29n/30`$, forcing it through $`n=30`$;
- $`M_n<0.736811`$ and $`N>100n/101`$, forcing it through $`n=101`$.

Here $`N`$ is the number of distinct positive atoms in the finite extremal
representation. These estimates use MacDonald's mass and slope bounds and,
for the finite-degree conclusions, the full-degree theorem of Agler–McCarthy
and Lei–Zhang as stated in Wikström's Theorem 3.1. The main proof and its Lean
formalization have no such external mathematical inputs. The strict uniform
coefficient bounds are weaker than $`2/e`$; the support estimates and the
reusable phase comparisons are the additional information in this route.

## Reader’s guide to the Lean formalization

**[`Krzyz.krzyz : Krzyz.Conjecture`](lean/Krzyz/Conclusion.lean#L28)**
is the primary theorem. Its statement is defined in
[`Statement.lean`](lean/Krzyz/Statement.lean#L17):

- `Admissible f` says that $`f:\mathbb C\to\mathbb C`$ is complex
  differentiable on the open unit ball and satisfies $`0<|f(z)|<1`$ at every
  point of that ball.
- `coeff n f` is the $`n`$th iterated complex derivative at zero divided by
  $`n!`$, hence the ordinary Taylor coefficient $`a_n`$.
- `IsRotation n f` says that on the open ball, $`f`$ equals
  $`\zeta\exp(-(1-(\varepsilon z)^n)/(1+(\varepsilon z)^n))`$ for unit
  $`\zeta,\varepsilon`$. The function's values outside the disk are
  unrestricted.
- `Conjecture` quantifies over every natural $`n`$ with $`1\le n`$ and every
  admissible function. It proves both the upper bound and the equivalence
  between equality and `IsRotation`.

The proof route is as follows.

1. [`AtomicJets.lean`](lean/Krzyz/AtomicJets.lean),
   [`JetExtremal.lean`](lean/Krzyz/JetExtremal.lean), and
   [`JetRepresentation.lean`](lean/Krzyz/JetRepresentation.lean)
   represent finite Taylor data by positive atomic configurations, then use
   compactness and the first variation to obtain a maximizer with at most
   $`n`$ atoms.
2. [`SelectedGraph.lean`](lean/Krzyz/SelectedGraph.lean) and the
   variation modules select a least-support extremizer with a secondary
   objective. Paired second variations force the slope zeros onto the circle;
   convexity then supplies the crossing in every gap.
3. [`Phase.lean`](lean/Krzyz/Phase.lean) defines the atomic phase and
   $`Q`$. The graph and inverse modules construct the upper-half-plane inverse,
   its boundary graph, and the slit intervals associated with the atoms.
4. [`ModelTest.lean`](lean/Krzyz/ModelTest.lean) constructs the
   comparison data from the one-atom model. [`Reduction.lean`](lean/Krzyz/Reduction.lean)
   combines the integral deficit with rigidity, and
   [`Conclusion.lean`](lean/Krzyz/Conclusion.lean#L28) applies it in
   every degree and identifies equality.

The formal proof builds its finite representation, phase, period data, and
weighted Abel estimate. It does not assume the full-degree theorem or any
paper result. The public [Lean project guide](lean/README.md) records
the pinned toolchain, build, and audit commands. The separate
[`Audit.lean`](lean/Audit.lean) checks an expanded theorem statement
using the derivative definition of the coefficient.

The external [Formal Conjectures change for Xie’s seventh-coefficient paper](https://github.com/google-deepmind/formal-conjectures/pull/9908)
contains a proposed open statement at the pinned
[source revision](https://github.com/google-deepmind/formal-conjectures/blob/355db65a5024dfe7e709aaa10ab0ff125f151416/FormalConjectures/Arxiv/2611.00397/KrzyzConjecture.lean#L41-L44).
It states the upper bound for a zero-free holomorphic function with
$`|f|\le1`$; it has no equality classification. The compatible
[benchmark adapter](lean/benchmark/KrzyzConjecture.lean) proves that
closed-class bound from the present theorem. Only the namespace and statement header are shared.
We retain the [Apache-2.0 license](lean/benchmark/LICENSE) and use a new proof.

For a formulation in terms of a power series on the disk itself, start with
[the series definition](lean/series/Actual.lean#L24) and
[`ClassicalStatement`](lean/series/Actual.lean#L37). This file imports Mathlib
alone. The [equivalence proof](lean/series/Bridge.lean#L91) identifies its
coefficients with normalized derivatives and proves attainment, the value
of the supremum and the equality cases under either upper norm convention.

The classical formulation appears in Martín, Sawyer, Uriarte-Tuero, and
Vukotić, [*The Krzyż conjecture revisited*](https://arxiv.org/pdf/1311.7668v3),
Introduction, equations (1)–(3). It uses $`0<|f|\le1`$ and the same coefficient
normalization, and records attainment and the proposed equality family. The
Lean development also proves attainment and the finite atomic representation
in this convention, without taking them as inputs. See
[`classical_attainment`](lean/Krzyz/Conclusion.lean#L20) and
[`classical_representation`](lean/Krzyz/Conclusion.lean#L24).
Further direct consequences are the maximum theorem
[`coefficient_maximum`](lean/Krzyz/Conclusion.lean#L34), the
closed-class extension [`closed_bound`](lean/Krzyz/Conclusion.lean#L44),
and the complete degree-one argument
[`first`](lean/Krzyz/First.lean#L196).

## References

- Jan G. Krzyż, “Coefficient problem for bounded nonvanishing functions,”
  *Annales Polonici Mathematici* 20 (1968), 314. The problem is restated by
  Krzyż in “A coefficient problem for bounded non-vanishing functions,”
  *Oberwolfach Report* 06/2001, PDF p. 12,
  [public report](https://publications.mfo.de/bitstream/handle/mfo/2643/Report_01_06.pdf?isAllowed=y&sequence=1#page=12).
- María J. Martín, Eric T. Sawyer, Ignacio Uriarte-Tuero, and Dragan Vukotić,
  “The Krzyż conjecture revisited,” *Advances in Mathematics* 273 (2015),
  716–745, [arXiv:1311.7668v3](https://arxiv.org/pdf/1311.7668v3),
  [doi:10.1016/j.aim.2014.12.031](https://doi.org/10.1016/j.aim.2014.12.031).
- J. A. Hummel, S. Scheinberg, and L. Zalcman, “A coefficient problem for
  bounded nonvanishing functions,” *Journal d’Analyse Mathématique* 31 (1977),
  169–190, [doi:10.1007/BF02813302](https://doi.org/10.1007/BF02813302).
- Jim Agler and John E. McCarthy, “The Krzyż conjecture and an entropy
  conjecture,” *Journal d’Analyse Mathématique* 144 (2021), 207–226,
  [arXiv:1803.09718](https://arxiv.org/abs/1803.09718),
  [doi:10.1007/s11854-021-0178-z](https://doi.org/10.1007/s11854-021-0178-z).
- J. Lei and T. Zhang, “Proof of the Agler–McCarthy entropy conjecture,”
  [arXiv:2605.03949](https://arxiv.org/abs/2605.03949).
- Frank Wikström, “A computer-assisted proof of Krzyż’s conjecture for the
  sixth coefficient,” [arXiv:2610.15206v2](https://arxiv.org/pdf/2610.15206v2).
- Xiaohui Xie, “Krzyż’s conjecture for the seventh coefficient,”
  [arXiv:2611.00397v1](https://arxiv.org/pdf/2611.00397v1), Theorem 1.1.
- Sullivan F. MacDonald, “Structural aspects of extremal functions in the Krzyż conjecture,” [arXiv:2605.08411v2](https://arxiv.org/abs/2605.08411v2), introduction.
- Sullivan Francis MacDonald, “A convolution inequality and the Krzyż
  conjecture,” [arXiv:2611.05363v2](https://arxiv.org/html/2611.05363v2).
- Toru Tanaka, “A Kernel-Verified Uniform Bound of 0.85084 for the Krzyż
  Coefficient Problem,” [hexagon:2612.00913v1](https://hexagonmath.org/pdf/2612.00913v1).
- René L. Schilling, Renming Song, and Zoran Vondraček,
  *Bernstein Functions. Theory and Applications*, 2nd ed., De Gruyter, 2012,
  Theorem 1.4, [doi:10.1515/9783110269338](https://doi.org/10.1515/9783110269338).

## Reproducibility

Run the exact rational replays from this note directory with CPython 3.11 or
later:

```sh
python3 -B code/abel_bound.py
python3 -B code/contour_constants.py
python3 -B code/slope_bound.py
python3 -B code/crossing_bound.py
python3 -B code/lattice_bound.py
python3 -B code/tail_bound.py
```

The Abel and boundary-phase scripts check only the stated numerical
enclosures. They do not validate the analytic proof steps. The main proof is
in the [paper](paper/paper.tex); its Lean formalization and verification
instructions are linked above.

**Acknowledgment.** Mira Cult guided the work. OpenAI GPT-6 models using
Codex developed the mathematical arguments and wrote the text, code, and
formalization.

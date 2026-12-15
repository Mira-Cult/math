# Finite-degree estimates from the boundary phase

These four estimates record a separate route to the Krzyż theorem. The direct
inverse-phase proof in the [main note](../README.md#proof-idea) settles every
degree and gives equality, so the bounds below are weaker conclusions. Their
value is as quantitative constraints on the atomic degree of an extremizer.

## Structural inputs and route

After rotating an extremizer, write its finite Herglotz representation as

```math
f(z)=\exp\left(-\sum_{j=1}^{N}m_j\frac{1+\alpha_j z}{1-\alpha_j z}\right),
\qquad |\alpha_j|=1,\quad m_j>0,\quad N\le n.
```

The boundary phase is a sum of cotangents. The argument scales its derivative
by the target degree, writes the coefficient as an oscillatory integral, and
compares how much of the circle lies above each slope level. The decisive
distribution estimate and the two-sided cancellation at the crossings are
given in [the slope estimate](slope.md) and [the crossing refinement](crossings.md).
The [speed estimate](lattice.md) sharpens the loss at those crossings. The
[tail comparison](tail.md) then compares the remaining complex oscillatory
integral directly with the equally spaced model.

This alternate route uses the published extremal structure and mass bounds of
MacDonald, *A convolution inequality and the Krzyż conjecture*,
[arXiv:2611.05363v2, Theorem 2 and Corollary 3.1](https://arxiv.org/html/2611.05363v2#S1),
and the idea of pairing the two sides of a critical point in Tanaka,
*A Kernel-Verified Uniform Bound of 0.85084 for the Krzyż Coefficient Problem*,
[hexagon:2612.00913v1, §3, Lemmas 3.2 and 3.4; §5, Lemma 5.3 and Proposition 5.5](https://hexagonmath.org/pdf/2612.00913v1).
It does not use these inputs in the [main paper](../paper/paper.tex) or the
[Lean proof](../../../../lean/README.md).

The conversion from almost-full degree to the exact coefficient theorem uses
the full-degree theorem stated as Theorem 3.1 in Wikström,
[*A computer-assisted proof of Krzyż’s conjecture for the sixth coefficient*](https://arxiv.org/pdf/2610.15206v2#page=5).
If an extremizer has exactly $`n`$ atoms, that result gives the sharp
coefficient and equality classification. It follows from Agler and McCarthy’s
full-degree reduction ([*The Krzyż conjecture and an entropy conjecture*,
Theorem 1.8](https://arxiv.org/pdf/1803.09718)) together with Lei and Zhang’s
proof of the associated entropy conjecture ([arXiv:2605.03949, Theorem 1.3](https://arxiv.org/abs/2605.03949)).
This external theorem is used only in the finite-degree
route described here; the main paper and Lean proof prove the full result
without it.

## Results

- [Boundary slopes and oscillation](slope.md) prove $`M_n<0.7794`$ and show
  every extremizer has more than $`16n/25`$ atoms.
- [Extra loss at slope crossings](crossings.md) sharpen this to
  $`M_n<0.7479`$ and more than $`8n/9`$ atoms, which forces full degree for
  $`n\le9`$.
- [The speed derivative bound](lattice.md) gives $`M_n<0.73924`$ and more
  than $`29n/30`$ atoms, hence the full theorem through $`n=30`$.
- [Cancellation in the tails](tail.md) gives $`M_n<0.736811`$ and more
  than $`100n/101`$ atoms, hence the full theorem through $`n=101`$.

Each support estimate concerns distinct positive atoms of an actual
extremizer. Integrality is used only after the strict support estimate. For
larger degrees, these estimates alone do not force $`N=n`$.

## Reproducing the numerical enclosures

Run from the top-level Krzyż note directory with CPython 3.11 or later:

```sh
python3 -B code/slope_bound.py
python3 -B code/crossing_bound.py
python3 -B code/lattice_bound.py
python3 -B code/tail_bound.py
```

The scripts use exact rational arithmetic, integer square roots, and the
explicit Taylor or quadrature remainders described beside each estimate.
They check only the numerical enclosures in their named arguments. They do not
verify the analytic distribution, crossing, or tail inequalities.

## References

- Sullivan Francis MacDonald, *A convolution inequality and the Krzyż
  conjecture*, [arXiv:2611.05363v2](https://arxiv.org/html/2611.05363v2).
- Toru Tanaka, *A Kernel-Verified Uniform Bound of 0.85084 for the Krzyż
  Coefficient Problem*, [hexagon:2612.00913v1](https://hexagonmath.org/pdf/2612.00913v1).
- Frank Wikström, *A computer-assisted proof of Krzyż’s conjecture for the
  sixth coefficient*, [arXiv:2610.15206v2](https://arxiv.org/pdf/2610.15206v2).
- Jim Agler and John E. McCarthy, *The Krzyż conjecture and an entropy
  conjecture*, Journal d’Analyse Mathématique 144 (2021), 207–226,
  Theorem 1.8, [doi:10.1007/s11854-021-0178-z](https://doi.org/10.1007/s11854-021-0178-z).
- J. Lei and T. Zhang, *Proof of the Agler–McCarthy entropy conjecture*,
  [arXiv:2605.03949](https://arxiv.org/abs/2605.03949), Theorem 1.3.

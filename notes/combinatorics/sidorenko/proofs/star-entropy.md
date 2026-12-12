# A global operator bound for the five-rung inequality

Let $`H=H_0`$ have edges $`a_i b_{i+j}`$
for $`i`$ modulo five and $`j=-1,0,1`$ after cyclic relabelling.
The two vertex classes use probability laws $`\mu,\nu`$, respectively,
and all vertices are sampled independently for the density.

**Proposition.** For every nonnegative measurable rectangular kernel
$`G`$ with $`\mathbb E G^3<\infty`$,

```math
t(H,G)\,\mathbb E G^3\ge
 \|G\|_{L^{3/2}(\nu)\to L^3(\mu)}^{18}.
\qquad\text{(1)}
```

Here the norm is for the integral operator with kernel $`G`$.
No degree or rank restriction is needed.

Work first on finite spaces with positive atom masses. We start with
a degree-one kernel $`W`$ on both sides. Sample $`U`$ from $`\mu`$
and, given $`U`$, sample five independent columns $`Y_i`$ with common
density $`W(U,\cdot)`$ relative to $`\nu`$. Write $`R_k`$ for the
relative entropy of the first $`k`$ columns with respect to $`\nu^k`$.
In particular the density of each triple of distinct columns is

```math
D(y_1,y_2,y_3)=\int W(u,y_1)W(u,y_2)W(u,y_3)\,d\mu(u).
```

The five-column density is positive only where each cyclic triple
has positive density. Integrating the row variables in $`t(H,W)`$
leaves the product of the five cyclic triple densities. Restricting
to the support of the five-column law and applying Jensen to the
logarithm of this product divided by that law's density therefore gives

```math
\log t(H,W)\ge 5R_3-R_5.
```

Use natural logarithms and the convention $`0\log0=0`$.
The relative entropy chain rule gives $`R_5\le R_3+2I`$, where
$`I=\mathbb E W\log W`$. Indeed each further column, given the
preceding ones, has conditional law a mixture of the laws given
the latent row $`U`$, so the average conditional relative entropy
is at most $`I`$ by convexity. Since $`W`$ has mean one, Jensen
under the density $`W`$ gives $`2I\le\log\mathbb E W^3`$. Hence

```math
t(H,W)\ge \exp(4R_3-2I)\ge(\mathbb E W^3)^{-1}.
\qquad\text{(2)}
```

For general nonzero $`G`$ use the normalization in Peng and Wu,
[10 December 2026](https://doi.org/10.5281/zenodo.25032663),
Theorem 2.1. For completeness choose $`f,g\ge0`$ of $`L^3`$ norm
one maximizing $`\mathbb E G(u,v)f(u)^2g(v)^2=m`$ by compactness.
This is exactly the operator norm in (1) by duality and positivity.
One-sided Hölder equality gives $`Gg^2=mf`$ and $`G^* f^2=mg`$.
Use laws $`f^3d\mu,g^3d\nu`$ on the positive supports and set
$`W=G/(mfg)`$ there. Its degrees are one, and

```math
\mathbb E_{\rm new} W^3\le m^{-3}\mathbb E G^3,\qquad
 t(H,G)\ge m^{15}t(H,W).
```

For the last inequality restrict to the positive supports and
cancel the vertex factors using cubic regularity of $`H`$.
Now (2) proves (1). The zero kernel is immediate.

Finite product partition approximation in $`L^3`$ proves the
measurable case. The norm converges by the bound
$`\|F\|_{L^{3/2}\to L^3}\le\|F\|_3`$ from Hölder. The density
converges by telescoping and Hölder at each vertex of degree three.

## Dependencies

The normalization uses [Peng and Wu, Theorem 2.1](../REFERENCES.md#pw26b); the finite extremizer equations are proved above.

# Subcubic moments by local normalization

Let $`H=H_0`$. After a cyclic relabelling
its edges are $`a_i b_{i+j}`$ for $`i`$ modulo five and $`j=-1,0,1`$.
The $`a`$-vertices have common probability law $`\mu`$, the
$`b`$-vertices common probability law $`\nu`$, all independently.

**Theorem.** Fix $`0<\delta<1/63`$ and $`M<\infty`$, and set

```math
p=3-\delta,\qquad
 \kappa=\frac{1-63\delta}{31(1+\delta)}>0.
```

For all nonnegative measurable rectangular kernels $`W`$ with both
degree functions one and $`\mathbb E W^p\le M`$, uniformly as
$`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-O_{M,\delta}(x^{1+\kappa/4}).
\qquad\text{(1)}
```

Thus $`t(H,W)\ge1+4x`$ at sufficiently small $`x`$ depending only on
$`M,\delta`$. The third moment may be infinite, and the left side
is a nonnegative extended integral. There is no rank or contrast
condition. The unrestricted Sidorenko inequality for $`H_0`$ remains open.

We use the quantitative cubic estimate with exponent $`1/31`$
in $`\epsilon=x^{1/4}`$. The scaling equations are those of Peng
and Wu, [10 December 2026](https://doi.org/10.5281/zenodo.25032663),
Theorem 2.1. We construct a solution close to the constant functions,
so the normalized four-cycle excess is controlled.

## Truncation and a local fixed point

Write $`\epsilon=\|W-1\|_{S_4}`$, where $`S_4`$ is the Schatten
norm on the given probability spaces. Indeed the constant direction
splits off since the two degrees are one. We may assume
$`\epsilon>0`$, since otherwise $`W=1`$ almost everywhere.
Take

```math
\lambda=\frac{64}{31(1+\delta)},\qquad
 T=\epsilon^{-\lambda},\qquad V=W1_{\{W\le T\}},\qquad
 \eta=\mathbb E(W-V).
```

Then $`\lambda\delta+\kappa=1/31`$ and
$`\lambda(1-\delta)/2=1+\kappa`$. Consequently

```math
\begin{aligned}
 \eta&\le M T^{-2+\delta}=O_{M,\delta}(\epsilon^{4+4\kappa}),\\
 \sqrt{T\eta}+\|W-V\|_2
 &\le2\sqrt M\,T^{-(1-\delta)/2}
 =O_M(\epsilon^{1+\kappa}).
 \end{aligned}
\qquad\text{(2)}
```

In particular $`\theta=\|V-1\|_{\rm op}=o(1)`$.
The remaining asymptotic constants may depend on $`M,\delta`$.

Consider on either space the closed subset of $`L^2`$
consisting of functions $`b`$ with

```math
0\le b\le2,\qquad \mathbb E b=1,\qquad
 \|b-1\|_2\le4\sqrt\eta.
```

The maps $`b\mapsto V b^2/\mathbb E(Vb^2)`$ and
$`a\mapsto V^* a^2/\mathbb E(V^*a^2)`$ take these sets into one
another for small $`\epsilon`$. To see this, write $`r_b=Vb^2`$
and $`s_b=\mathbb E r_b`$. The degrees of $`V`$ lie in $`[0,1]`$
and each has mean $`1-\eta`$, so

```math
1-4\eta\le s_b\le1+16\eta,\qquad
 \|r_b-s_b\|_2\le \sqrt\eta+12\theta\sqrt\eta .
```

For the last bound use $`\|V1-1\|_2\le\sqrt\eta`$ and project
$`V(b^2-1)`$ off the constant functions, leaving only the action
of $`V-1`$, with $`\|b^2-1\|_2\le12\sqrt\eta`$.
Also $`r_b\le 1+12\sqrt{T\eta}`$ since each row of $`V`$ has
squared integral at most $`T`$. This proves the claim, and
the transpose has the same estimates.

These maps are contractions in $`L^2`$ for small $`\epsilon`$.
Indeed, for two inputs the centered numerators $`r_b-s_b`$ differ
in $`L^2`$ by at most $`4\theta\|b-b'\|_2`$, and the denominators
differ by at most $`4\|b-b'\|_2`$ by the degree bound.
Writing $`r_b/s_b=1+(r_b-s_b)/s_b`$ therefore gives a
Lipschitz constant $`O(\theta+\sqrt\eta)=o(1)`$.
Applying the contraction principle to their composition gives
$`a,b`$ in the indicated sets with $`Vb^2=s_b a`$ and
$`V^*a^2=s_a b`$, where $`s_a=\mathbb E(V^*a^2)`$.

Set $`f=a/\|a\|_3,\ g=b/\|b\|_3`$. The normalizing factors are
$`1+O(\eta)`$, by expanding the cubes about one and using
the mean, $`L^2`$ and pointwise bounds. Hence

```math
Vg^2=m f,\qquad V^*f^2=m g,\qquad m=1+O(\eta).
\qquad\text{(3)}
```

The two multipliers coincide by pairing with $`f^2,g^2`$
respectively and using $`\mathbb E f^3=\mathbb E g^3=1`$.
We also have $`\|f-1\|_2+\|g-1\|_2=O(\sqrt\eta)`$.

## Comparing the normalized kernel

On the positive supports use the probability laws $`f^3d\mu`$
and $`g^3d\nu`$, and the kernel $`W'=V/(mfg)`$.
Its two degrees are one by (3). Because $`H`$ is cubic, restriction
to these supports and cancellation of the vertex factors give

```math
t(H,W)\ge t(H,V)\ge m^{15}t(H,W').
\qquad\text{(4)}
```

Its third moment in the new laws is at most
$`m^{-3}\mathbb E V^3=O_M(T^\delta)`$.

Write $`\epsilon'=(t(C_4,W')-1)^{1/4}`$.
Under the two isometries into the original $`L^2`$ spaces given
by multiplication by $`f^{3/2}`$ and $`g^{3/2}`$, the centered
kernel of $`W'`$ becomes

```math
m^{-1}\sqrt{f(u)}\,V(u,v)\sqrt{g(v)}
 - f(u)^{3/2}g(v)^{3/2},
```

with zero extension off the supports. Its $`S_4`$ norm is
$`\epsilon'`$. This kernel differs from $`W-1`$ in $`L^2`$
by $`O(\epsilon^{1+\kappa})`$. Indeed replacing either square-root
factor by one costs $`O(\sqrt{T\eta})`$, by the uniform bounds on
$`f,g`$, the row and column squared integrals of $`V`$ being at most
$`T`$, and $`|\sqrt f-1|\le|f-1|`$. The change from $`m`$ costs
$`O(\eta)`$ since $`\|V\|_2\le\|W\|_2\le M^{1/p}`$.
The subtracted product differs from one by $`O(\sqrt\eta)`$ in
$`L^2`$, since the power $`3/2`$ is Lipschitz on $`[0,2]`$.
Now use (2).

It follows that

```math
\epsilon'=\epsilon+O(\epsilon^{1+\kappa}),\qquad
 (\epsilon')^4=x+O(\epsilon^{4+\kappa}),\qquad
 (\epsilon')^{1/31}\mathbb E_{\rm new}(W')^3
 =O(\epsilon^\kappa).
```

For sufficiently small $`\epsilon`$ the quantitative cubic estimate
therefore gives $`t(H,W')\ge1+5x-O(\epsilon^{4+\kappa})`$.
Using (4) and $`\eta=O(\epsilon^{4+4\kappa})`$ proves (1).

## Dependencies

The quantitative cubic estimate used above is in [quantitative-cubic.md](quantitative-cubic.md); that estimate uses the [global four-cycle entropy bound](four-cycle-entropy.md) and the earlier cubic proofs linked there.

# A cubic-moment neighbourhood for the five-rung inequality

Let $`H=H_0`$, with edges $`a_i b_{i+j}`$
for $`i`$ modulo five and $`j=-1,0,1`$, after a cyclic relabelling.
The $`a`$-vertices sample from a probability space $`X`$ with law
$`\mu`$, the $`b`$-vertices from $`Y`$ with law $`\nu`$, all independently.

**Proposition.** For nonnegative measurable rectangular kernels $`W`$
with both degree functions equal to one almost everywhere, put
$`x=t(C_4,W)-1`$. Uniformly as $`\mathbb E W^3\to1`$,

```math
t(H,W)\ge1+(5-o(1))x .
\qquad\text{(1)}
```

In particular some absolute $`\delta>0`$ suffices for
$`t(H,W)\ge1+4x`$ under $`\mathbb E W^3\le1+\delta`$.
No rank or contrast bound is assumed.

The hypothesis permits unbounded moments of every higher order.
For comparison Peng and Wu, [10 December 2026](https://doi.org/10.5281/zenodo.25032663),
Theorem 4.5, assume $`\mathbb E W^4\le17/16`$.
We make no numerical comparison of constants. The proof uses
the cyclic triple formula and a bound for the lower tail of the
triple kernel. The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## Notation and a domination bound

We first work with finite probability spaces. Discard null atoms,
and set $`U=W-1,\ b=\|U\|_3,\ \epsilon=\|U\|_{S_4}`$, where $`S_p`$
denotes the Schatten norm of an integral operator with the given
probability laws. As $`U`$ has zero row and column integrals,
$`x=\epsilon^4`$. Also $`\epsilon\le\|U\|_2\le b`$ and
$`b^3\le\mathbb E W^3-1`$, since $`3u^2+u^3\ge |u|^3`$ for $`u\ge-1`$.
We may assume $`0<\epsilon\le b\le1`$. All $`O`$-constants below
are absolute, and $`o`$ refers to $`b\to0`$.

We use the elementary bound

```math
0\le G\le W,\quad \eta=\mathbb E G
 \quad\Longrightarrow\quad
 \|G\|_{S_4}\le(1+\sqrt2)\epsilon+2\sqrt\eta.
\qquad\text{(2)}
```

Here are details for completeness. A kernel $`V=U1_D`$ with nested
row supports of the mask $`D`$ satisfies
$`\|V\|_{S_4}\le\sqrt2\epsilon`$. Indeed on pairs where the first
row section of $`D`$ is contained in the second, $`VV^*=VU^*`$
entrywise. Split pairs into the two orders to get
$`\|V\|_{S_4}^4\le2\|VU^*\|_{S_2}^2\le2\|V\|_{S_4}^2\epsilon^2`$.
Take $`D=\{d(u)e(v)>\eta\}`$, with $`d,e`$ the degree functions
of $`G`$. The case $`\eta=0`$ is immediate. The product measure
of $`D`$ is at most $`\eta`$, so
$`\|G1_D\|_{S_4}\le\|W1_D\|_{S_4}\le\sqrt\eta+\sqrt2\epsilon`$,
using monotonicity for nonnegative kernels by the four-cycle formula.
For $`Q=G1_{D^c}`$ the kernel inner product satisfies

```math
\|Q\|_{S_4}^4\le\langle QQ^*Q,W\rangle
 \le \epsilon\|Q\|_{S_4}^3+\int Q(u,v)d(u)e(v)\,d\mu d\nu
 \le \epsilon\|Q\|_{S_4}^3+\eta^2 .
```

This gives $`\|Q\|_{S_4}\le\epsilon+\sqrt\eta`$, proving (2).

## Three estimates for the triple kernel

Write $`L=U^*U`$ on $`Y`$, $`K=UU^*`$ on $`X`$, and set

```math
\begin{aligned}
 S(a,c,d)&=\mathbb E_u W(u,a)W(u,c)W(u,d)-1\\
 &=L(a,c)+L(a,d)+L(c,d)+B(a,c,d),\\
 B(a,c,d)&=\mathbb E_u U(u,a)U(u,c)U(u,d),\\
 P&=S_+,\qquad N=S_-.
 \end{aligned}
```

Here $`u`$ has law $`\mu`$ and the three arguments have law $`\nu`$.
In particular $`0\le N\le1`$. We establish

```math
\|P\|_2=o(\epsilon),\qquad
 \|N\|_2=O(\epsilon^{3/2}),\qquad
 \mathbb E N^3=O(x).
\qquad\text{(3)}
```

For either a row or a column of $`U`$, let $`d_2`$ denote its squared
$`L^2`$ norm. In either case $`\mathbb E d_2^2\le2b^3`$, by
Cauchy–Schwarz since each section has $`L^1`$ norm at most two.
Consequently

```math
\|B\|_2^2=\mathbb E K^3\le\|K\|_2\|K\|_4^2
 \le2b^3\epsilon^2,
```

using $`K(u,v)^2\le d_2(u)d_2(v)`$.
Since $`\|L\|_2=\epsilon^2`$, this proves the first estimate.

For the second, let $`G=U1_{\{U>1/\epsilon\}}`$ and $`V=U-G`$.
Then $`0\le G\le W,\ \mathbb E G\le b^3\epsilon^2`$, so both
$`G,V`$ have $`S_4`$ norm $`O(\epsilon)`$ by (2). Expand $`B`$
into eight terms using $`U=G+V`$. The term with three $`G`$'s
is nonnegative. Each other term has squared $`L^2`$ norm
$`O(\epsilon^3)`$. Indeed that square is an integral over two rows
of a product of three row inner products. One is for $`V`$, bounded
in absolute value by $`2/\epsilon`$ by the section $`L^1`$ bound
and truncation. Each other inner product has $`L^2`$ norm
$`O(\epsilon^2)`$ by the $`S_4`$ bound. Including the three $`L`$'s
proves the second estimate.

For the third, introduce row and column weights

```math
m(u)=1+\mathbb E_y|U(u,y)|^3,\qquad
 X(y)=\mathbb E_u m(u)^{2/3}(1+|U(u,y)|).
```

We use $`X(y)`$ only as a weight here. It satisfies
$`\|X(\cdot)\|_3\le2\mathbb E m=O(1)`$ by Minkowski.
For $`y_1,y_2,y_3`$ write $`Z=\sum_i X(y_i)`$. For $`t>0`$
restrict the row integrals defining $`B,L`$ to
$`A_t=\{u:m(u)^{-2/3}>t\}`$, with no renormalization, obtaining
$`B_t,L_t`$. In the integral for $`S`$ we may subtract the three
linear terms $`U(u,y_i)`$, whose full integrals vanish. The integrand
on $`A_t^c`$ is then at least $`-1-\sum_i|U(u,y_i)|`$, since $`W`$
is nonnegative. Hence

```math
N\le tZ+|B_t|+\sum_{i\lt j}|L_t(y_i,y_j)|.
```

By the layer-cake identity with level $`2tZ`$, and $`N\le1`$,

```math
\mathbb E N^3\le96\,\mathbb E\int_0^{1/(2Z)}
 Z\left(B_t^2+\sum_{i\lt j}L_t(y_i,y_j)^2\right)\,dt .
\qquad\text{(4)}
```

Indeed the level integral before estimation has integrand
$`24t^2 Z^3 1_{\{N>2tZ\}}`$.

For the $`B_t^2`$ term extend the integral to infinity. For example
the contribution of $`X(y_1)`$, before the factor 96, is

```math
\mathbb E_{u,v}
 K(u,v)^2\min(m(u)^{-2/3},m(v)^{-2/3})
 \,\mathbb E_y[X(y)U(u,y)U(v,y)] .
```

The last expectation has absolute value at most
$`\|X(\cdot)\|_3(m(u)m(v))^{1/3}`$, so the expression is $`O(x)`$.

For $`X(y_k)L_t(y_i,y_j)^2`$ extend the upper limit in (4) to
$`1/X(y_k)`$ and substitute $`s=tX(y_k)`$. If $`k`$ is distinct
from $`i,j`$, fix $`y_k,s`$ and use
$`\|L_t\|_{S_2}\le\epsilon^2`$ by row restriction. If $`k=i`$,
the resulting pair kernel at fixed $`s`$ is $`V_s^* U`$, where

```math
V_s(u,y)=U(u,y)1_{\{m(u)^{-2/3}X(y)>s\}} .
```

Its mask has nested rows. Thus
$`\|V_s^*U\|_{S_2}\le\sqrt2\epsilon^2`$ by the argument in (2).
The case $`k=j`$ follows by symmetry. Integrating $`s`$ from zero
to one proves (4) is $`O(x)`$, completing (3).

## Bounds with one column fixed

Write $`S_c(a,d)=S(a,c,d)`$, and similarly $`P_c,N_c`$.
Use $`L_c(a)=L(a,c)`$. We will need

```math
\mathbb E_c\|L_c\|_2^3=o(x),\qquad
 \mathbb E_c\|N_c\|_2^3=o(x).
\qquad\text{(5)}
```

First $`\|L_c\|_2\le\epsilon\sqrt{d_2(c)}`$, so its fourth moment is
at most $`2b^3 x`$, and its second moment equals $`x`$.
This proves the first bound by Cauchy–Schwarz.

The slice $`S_c`$ has the decomposition

```math
S_c=1\otimes L_c+L_c\otimes1+F_c,\qquad
 F_c=U^* M_{W(\cdot,c)} U ,
\qquad\text{(6)}
```

where $`M_f`$ denotes multiplication by $`f`$.
For every $`h>0`$,

```math
\|F_c\|_{L^1(Y^2)}
 \le(1+h)\epsilon^2+
 4\mathbb E_u |U(u,c)|1_{\{|U(u,c)|>h\}} .
```

Indeed split the multiplier $`1+U(\cdot,c)`$, keeping the one and
the part of $`U`$ of magnitude at most $`h`$. The resulting kernel
has $`L^2`$ norm at most $`(1+h)\epsilon^2`$ by Schatten Hölder.
The rest uses the row $`L^1`$ bound twice. For
$`Q_c=(\|F_c\|_1-\epsilon^2)_+`$, choose $`h=t/(2\epsilon^2)`$ to get

```math
\Pr(Q_c>t)\le (8/t)\mathbb E|U|1_{\{|U|>t/(2\epsilon^2)\}},
 \qquad \mathbb E Q_c^3\le48\epsilon^4 b^3 ,
```

where the second bound follows by integrating against $`3t^2dt`$.
Thus $`\mathbb E_c\|N_c\|_1^3=o(x)`$ by (6) and the first bound
in (5). Interpolation and (3) give

```math
\mathbb E_c\|N_c\|_2^3
 \le(\mathbb E_c\|N_c\|_1^3)^{1/4}
      (\mathbb E N^3)^{3/4}=o(x).
```

Set $`n(a,c)=\mathbb E_d N(a,c,d)`$ and
$`p(a,c)=\mathbb E_d P(a,c,d)=n(a,c)+L(a,c)`$.
The $`L^2`$ norms of the sections $`n_c,p_c`$ also have third moments
$`o(x)`$ by (5). We record estimates for the kernel $`A=Un`$
(operator composition):

```math
\|A\|_2=O(\epsilon^{5/2}),\qquad
 \|A\|_3=O(\epsilon^2),\qquad
 \|A\|_\infty\le2,\qquad
 \|A\|_6=O(\epsilon).
\qquad\text{(7)}
```

The first uses $`\|n\|_2\le\|N\|_2`$ and
$`\|U\|_{\rm op}\le\epsilon`$. The second uses
$`\|n\|_3\le\|N\|_3=O(\epsilon^{4/3})`$ and
$`\|U\|_{L^3\to L^3}\le2^{1/3}\epsilon^{2/3}`$ by Riesz–Thorin
between $`L^2`$ and $`L^\infty`$. The last two follow from $`n\le1`$,
the row $`L^1`$ bound, and interpolation.

## The five triple factors

Integrating the five $`a`$-vertices gives

```math
t(H,W)=\mathbb E\prod_{i=1}^5(1+S_i),\qquad
 S_i=S(y_{i-1},y_i,y_{i+1})
```

with cyclic indices. Each single term has mean zero. Two consecutive
triples integrate to $`x`$, since integrating their nonshared
variables gives $`L`$ on their common pair. Nonconsecutive triples
integrate to zero by the vanishing one-variable projection of $`S`$.
Thus the terms of degree at most two contribute $`1+5x`$.

Pointwise the sum of terms of degree at least three is bounded below
by

```math
-\sum_{i\lt j\lt k}N_i N_j N_k
 -\sum_i\ \sum_{\substack{j\lt k\\i\notin\{j,k\}}}N_i P_j P_k .
\qquad\text{(8)}
```

To see this, group monomials by their set of positive factors after
writing $`S_i=P_i-N_i`$. With at least three positive factors the
coefficient is a product of $`1-N_i`$'s. With two it is such a
product minus one, at least minus the sum of the remaining $`N_i`$'s.
With one it is nonnegative by the union bound. With none it is at
least minus the sum of products of three deficits, by the third
Bonferroni inequality (or inclusion-exclusion for independent
events of probabilities $`N_i`$).

We show that every integral on the right of (8) is $`o(x)`$.
There are two overlap patterns up to relabelling.

### Three consecutive triples

Write them as $`(a,b,c),(b,c,d),(c,d,e)`$, where the letters here
denote column variables. Integrating $`a,e`$ leaves a bilinear form
of the middle slice between sections $`n_c`$ or $`p_c`$. If the
middle slice is $`N_c`$, the claim follows by its Hilbert–Schmidt
norm, (5) and three-factor Hölder in $`c`$.

Otherwise the integrand after the outer integrations is
$`\langle n_c,P_c p_c\rangle`$, up to symmetry.
Use $`P_c=S_c+N_c`$ and (6). The $`N_c`$ and two $`L_c`$ terms
are $`o(x)`$ after integration by the same argument. The remaining
integral equals

```math
\mathbb E_{u,c}W(u,c) A(u,c)\big(A(u,c)+(UL)(u,c)\big).
```

Since $`\|UL\|_2\le\epsilon^3`$, the constant part of $`W=1+U`$
gives $`o(x)`$ by (7). The rest has absolute value at most

```math
b\big(\|A\|_3^2+\|A\|_6\|UL\|_2\big)=O(bx)=o(x).
```

### Three remaining triples

Write them as $`(a,c,d),(c,d,e),(a,e,f)`$. Integrating $`f`$
turns the last factor into $`p`$ or $`n`$. Every other variable
now occurs twice, so two-factor Hölder in each variable bounds the
absolute integral by the product of the three $`L^2`$ norms.
By (3), both $`n,p`$ have $`L^2`$ norm $`O(\epsilon^{3/2})`$.
If either of the first two factors is $`N`$, the bound is
$`O(\epsilon^{3/2})^2\,o(\epsilon)=o(x)`$.

It remains to treat $`P(a,c,d)P(c,d,e)n(a,e)`$.
Replacing both $`P`$'s by $`B`$ costs $`o(x)`$ by the same
two-factor argument, since $`\|P-B\|_2=O(\epsilon^{3/2})`$.
The resulting integral is

```math
\mathbb E_{u,v} K(u,v)^2
 \mathbb E_{a,e} U(u,a)U(v,e)n(a,e).
```

The inner expectation has absolute value at most
$`O(\epsilon^{4/3})(d_2(u)d_2(v))^{1/3}`$ by Hölder,
$`\|n\|_3=O(\epsilon^{4/3})`$, and interpolation of the row
$`L^{3/2}`$ norm between $`L^1`$ and $`L^2`$. Also

```math
\begin{aligned}
 \mathbb E K(u,v)^2(d_2(u)d_2(v))^{1/3}
 &\le x^{2/3}
       \big(\mathbb E K(u,v)^2 d_2(u)d_2(v)\big)^{1/3}\\
 &\le x^{2/3}(2b^3)^{2/3}.
 \end{aligned}
```

This proves the integral is $`O(b^2 x)=o(x)`$, finishing (8)
and the finite proof of (1).

Finally approximate by conditional expectations on finite product
partitions converging in $`L^3`$, using rectangle-simple approximation.
These preserve both degrees and do not increase the third moment.
Both densities converge by telescoping and Hölder at each vertex,
so the uniform lower bound passes to measurable kernels.

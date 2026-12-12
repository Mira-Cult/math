# Localizing the transfer to improve the contrast exponent

Let $`H=H_0`$, with edges $`a_i b_{i+j}`$
for $`i`$ modulo five and $`j=-1,0,1`$, after a cyclic relabelling.
All variables in a density are independent, with common law $`\mu`$
on the $`a`$-side and $`\nu`$ on the $`b`$-side.

**Proposition.** Suppose $`0\le W\le C<\infty`$ is a measurable
rectangular kernel whose row and column integrals are one almost
everywhere. Set $`x=t(C_4,W)-1`$. In every rank,

```math
Cx^{5/16}\le\tfrac14
 \quad\Longrightarrow\quad
 t(H,W)\ge 1+4x.
 \tag{1}
```

Moreover $`t(H,W)\ge1+(5-o(1))x`$ as $`Cx^{5/16}\to0`$.

Peng and Wu, [10 December 2026](https://doi.org/10.5281/zenodo.25032663),
Lemma 4.1 and the small-$`x`$ part of Theorem 4.4, give a criterion
at $`Cx^{3/10}`$ small. We use their rung transfer and the
single-coordinate decomposition in their §4. The larger exponent
in (1) permits higher contrast for sufficiently small $`x`$.
There is no claim of a better constant at moderate contrast.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## Setup

First take finite spaces and discard null atoms. Put $`U=W-1`$.
Let $`s_i`$ be its nonzero singular values for the integral operator
with the given probability laws. Both degree functions of $`U`$
vanish, so the constant direction splits off and

```math
\epsilon=x^{1/4}=\Big(\sum_i s_i^4\Big)^{1/4}
 =\|U\|_{S_4}\ge\|U\|_{\rm op}.
```

Here $`S_p`$ denotes the Schatten norm, the $`\ell^p`$ norm of
the singular values. Assume $`\epsilon>0`$, since otherwise $`W=1`$.

Use the probability law $`d\pi(u,v)=W(u,v)d\mu(u)d\nu(v)`$.
On $`L^2(\pi)`$ define the self-adjoint operator $`T`$ with kernel
$`W(u,v')W(u',v)`$ between $`(u,v)`$ and $`(u',v')`$. Then

```math
t(H,W)=\operatorname{tr}T^5,\qquad
 \langle 1,T1\rangle=1+x,\qquad T=P+S+T_c ,
```

where $`P`$ projects onto constants and $`S,T_c`$ have kernels
$`U(u,v')+U(u',v)`$ and $`U(u,v')U(u',v)`$, respectively.
Let $`K`$ denote the latter kernel as an operator on the product
law $`\mu\otimes\nu`$. Then

```math
K^2=(UU^*)\otimes(U^*U),\qquad
 \|K\|_{S_4}=\epsilon^2,\qquad
 \|T_c\|_{S_4}\le C\epsilon^2.
 \tag{2}
```

Indeed $`T_c`$ identifies with $`M_{\sqrt W} K M_{\sqrt W}`$
on product law, up to zero eigenvalues, where $`M`$ denotes
multiplication. Also $`\|S\|_{S_4}\le2\epsilon`$, because the two
coordinate embeddings into $`L^2(\pi)`$ are isometries and the two
summands use $`U`$ or its adjoint between them.

## Localized fifth trace

We prove

```math
\operatorname{tr} T_c^5\ge-141 C^{24/5}\epsilon^{10}.
 \tag{3}
```

Define $`a(u),b(v)`$ as the diagonals of the integral kernels
of $`(UU^*)^2,(U^*U)^2`$, respectively. These are nonnegative and
each has integral $`\epsilon^4`$. In particular $`K^4`$ has diagonal
$`a(u)b(v)`$. Set

```math
L=\epsilon^6 C^{2/5},\qquad D=\{(u,v):a(u)b(v)>L\}.
```

The two bounds we need are

```math
\pi(D)\le 7\epsilon^2 C^{-1/5},\qquad
 \int_{D^c}ab\,d\pi\le18\epsilon^8 C^{1/5}.
 \tag{4}
```

To see this, group positive values of $`a,b`$ in
$`(2^{i-1},2^i]`$ and $`(L2^{j-1},L2^j]`$, with masses $`m_i,n_j`$.
Write $`p_i=2^i m_i,\ q_j=L2^j n_j`$, so both sums are at most
$`2\epsilon^4`$. Each rectangle has $`\pi`$-mass at most
$`m_i n_j+\epsilon\sqrt{m_i n_j}`$ by $`W=1+U`$ and the operator
norm bound. On $`D`$ only $`k=i+j\ge1`$ is possible. Using
$`\sum_{i+j=k}\sqrt{p_iq_j}\le2\epsilon^4`$, we obtain

```math
\pi(D)\le
 \frac{2\epsilon^8}{L}
 +\frac{2\epsilon^5}{\sqrt L}\sum_{k\ge1}2^{-k/2}.
```

On $`D^c`$ with $`ab>0`$ we have $`k\le2`$. Bounding $`ab`$ by
$`L2^k`$ on the corresponding rectangle gives

```math
\int_{D^c}ab\,d\pi\le
 4\epsilon^8+2\epsilon^5\sqrt L\sum_{k\le2}2^{k/2}.
```

These imply (4) since $`C\ge1`$.

Write $`A=|K|^{1/2}`$ and $`J=\operatorname{sgn} K`$, so $`K=AJA`$.
For $`0\le F\le W`$ put $`R_F=A M_F A`$. The operator with kernel
$`K`$ on the law $`F\,d\mu\,d\nu`$ has fifth trace
$`\operatorname{tr}(R_F J)^5`$ by cycling factors. We have
$`0\le R_F\le C|K|`$, hence $`\|R_F\|_{S_4}\le C\epsilon^2`$.
In addition, with $`G=W1_{D^c}`$,

```math
\|R_G\|_{\rm op}^4
 =\|M_{\sqrt G}|K|M_{\sqrt G}\|_{\rm op}^4
 \le C^3\operatorname{tr}(M_{\sqrt G}K^4M_{\sqrt G})
 = C^3\int_{D^c}ab\,d\pi .
```

The equality of the two operator norms uses the products of
$`A M_{\sqrt G}`$ and its adjoint in the two orders. For the inequality,
apply the scalar fourth-power moment bound in the spectral measure
of $`|K|`$ at $`M_{\sqrt G}h`$, for each unit vector $`h`$.
Its mass is at most $`C`$, and the fourth moment is bounded by the
displayed trace of a positive operator.

Let $`B`$ denote $`T_c`$ restricted to $`D`$, with unnormalized
measure $`\pi|_D`$. Telescoping the fifth traces by changing
$`R_W`$ to $`R_{W1_D}`$, the changed factor has norm at most
$`3 C^{4/5}\epsilon^2`$ by (4), and the other four have $`S_4`$
norm at most $`C\epsilon^2`$. Thus

```math
|\operatorname{tr}T_c^5-\operatorname{tr}B^5|
 \le 15 C^{24/5}\epsilon^{10}.
 \tag{5}
```

Here and below the absolute trace of five factors is bounded by
one operator norm times four $`S_4`$ norms, by Schatten Hölder
or two Hilbert–Schmidt Cauchy–Schwarz steps.

Now $`B`$ has $`S_4`$ norm at most $`C\epsilon^2`$ by compression.
Let $`B'`$ be the restriction of $`T`$ to the same set $`D`$.
Its kernel is nonnegative, so its fifth trace is nonnegative.
The kernel difference $`W(u,v')+W(u',v)-1`$ has absolute value at
most $`2C`$. Thus, writing $`s=C\epsilon^2`$ and $`z=14C^{-1/5}`$,

```math
\|B'-B\|_{S_4}\le\|B'-B\|_{S_2}\le2C\pi(D)\le zs .
```

It follows that $`\operatorname{tr}B^5\ge-9zs^5`$.
For $`z\ge1/9`$ use $`|\operatorname{tr}B^5|\le s^5`$.
Otherwise telescope against $`B'`$, bounding the difference by
$`5z(1+z)^4s^5\le9zs^5`$. Combining with (5) proves (3).

## Restoring the constant and single-coordinate terms

Put $`Q=I-P,\ Z=QTQ`$ on the centered subspace, extended by zero
on constants, and $`d=QT1,\ y=1+x`$.
Whenever $`\|Z\|_{\rm op}\le y`$, the block expansion gives

```math
\begin{aligned}
 \operatorname{tr}T^5-y^5-\operatorname{tr} Z^5
 &=5\langle d,(yI+Z)(y^2I+Z^2)d\rangle\\
 &\quad+5\|d\|^2\langle d,(yI+Z)d\rangle\ge0 .
 \end{aligned}
 \tag{6}
```

Indeed, cyclic words of length five visiting both blocks have two
or four transitions. For two, the run in the centered block can
have lengths one through four. For four, the unique repeated block
is either one. Each pattern has five rotations.

Assume $`C\epsilon^{5/4}\le1/4`$. Then $`\epsilon\le(1/4)^{4/5}<1/3`$
and $`C\epsilon^2\le\epsilon^{3/4}/4`$. Thus
$`\|Z\|_{S_4}\le 2\epsilon+C\epsilon^2<1`$. Moreover

```math
\|Z-T_c\|_{\rm op}
 \le2\epsilon+2\|T_c1\|_2
 \le2\epsilon+2\sqrt C\,\epsilon^3\le4\epsilon.
```

Here $`T_c1`$ is the kernel $`UU^*U`$ evaluated at a rung,
of squared product-law norm $`\sum_i s_i^6\le\epsilon^6`$.
Telescoping once more, (3) and (6) imply

```math
t(H,W)\ge1+5x-x\big[
 141(C\epsilon^{5/4})^{24/5}
 +20(2\epsilon^{1/4}+C\epsilon^{5/4})^4\big].
 \tag{7}
```

This already proves the asymptotic assertion.

When $`C\epsilon^{6/5}>2/5`$ we have
$`\epsilon^{1/4}<(5/8)^5`$. The bracket in (7) is then at most

```math
141\cdot4^{-24/5}+20(2(5/8)^5+1/4)^4<1.
```

For instance $`4^{24/5}>768`$ follows by raising to the fifth power.

For $`C\epsilon^{6/5}\le2/5`$, we include the short estimate
from Peng and Wu's Lemma 4.1. In a singular expansion
$`U=\sum_i s_i f_i\otimes g_i`$ let $`h_i=f_i(u)-g_i(v)`$
on the rung law. Then $`S\ge-V`$ for
$`V=\frac12\sum_i s_i h_i\otimes h_i`$, by completing squares.
The $`h_i`$ are orthogonal with squared norms $`2(1-s_i)`$
because $`\mathbb E_\pi f_i(u)g_j(v)=s_i\mathbf1_{i=j}`$.
Consequently

```math
\|V\|_{S_5}^5=\sum_i s_i^5(1-s_i)^5
 \le(5^5/6^6)x<(3/5)^5 x,
```

by maximizing $`s(1-s)^5`$ on $`[0,1]`$. Since $`-T\le V+|T_c|`$,
min–max and (2) bound the $`\ell^5`$ norm of the negative eigenvalue
magnitudes of $`T`$ by

```math
\|V\|_{S_5}+\|T_c\|_{S_5}
 \le x^{1/5}(3/5+C\epsilon^{6/5})\le x^{1/5}.
```

The largest eigenvalue is at least $`y`$ by Rayleigh, proving (1).

For measurable $`W`$, finite product partition conditional
expectations preserve the degrees and upper bound and may be chosen
to converge in $`L^1`$ by rectangle-simple approximation. They
cannot increase $`\|U\|_{S_4}`$ since they project the integral
operator on both sides. The two densities converge by telescoping
using boundedness, so (1) and (7) pass to the limit.

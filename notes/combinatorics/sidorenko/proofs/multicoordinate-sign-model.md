# A bound on simultaneous activations in the sign model

This is a partial result for the model of [Peng–Wu, v1.0.0,
Theorem 4 and §4, equation (11)](https://doi.org/10.5281/zenodo.25018435)
on the graph $`H_0`$. It allows uncentered marks and arbitrarily
many coordinates. It does not establish the unrestricted graphon inequality
or a rank-layer limit.

Take $`n=5`$ and use point vertices $`i`$ and face vertices $`j`$
indexed modulo $`n`$, incident for $`j-i=0,\pm1`$. The same proof
works for all $`n\ge5`$. Draw all point types $`a_i`$ and face types
$`b_j`$ independently from finite probability laws $`\mu,\nu`$,
respectively. Given types, draw independent marks
$`z_{ij}\in\{-1,0,1\}^J`$ at incidences, each from a common conditional
law determined by $`(a_i,b_j)`$, with $`J`$ any finite coordinate set.
Independently draw fair signs $`\eta_{e,k}`$ for each unordered pair $`e`$
of distinct points and each coordinate $`k`$. For fixed $`c\in\{-1,1\}`$
consider

```math
Z_n=\mathbb E\prod_{j}
 \prod_{\substack{e=\{i,h\}\\ i,h\ {\rm incident\ to}\ j}}
 \prod_{k\in J}\big(1+c\eta_{e,k}z_{ij,k}z_{hj,k}\big).
```

**Theorem.** Suppose at each type pair of positive probability the
random active set $`S=\{k:z_k\ne0\}`$ satisfies

```math
\mathbb E(2^{|S|}-1\mid a,b)\le (90\sqrt3)^{2/5}.
 \tag{1}
```

Then $`Z_n\ge1`$. In particular marks with at most three simultaneously
active coordinates qualify, with no restriction on which three or
how the signs depend on one another.

More generally write, for nonempty $`\alpha\subseteq J`$,

```math
z_\alpha=\prod_{k\in\alpha}z_k,\quad
 m_\alpha(a,b)=\mathbb E(z_\alpha\mid a,b),\qquad
 p_\alpha(a,b)=\Pr(\alpha\subseteq S\mid a,b).
```

View $`m_\alpha`$ as an integral operator
$`L^2(\nu)\to L^2(\mu)`$. Put

```math
\tau_\alpha=\sum_i s_i(m_\alpha)^4,\qquad
 \tau=\sum_{\alpha\ne\varnothing}\tau_\alpha,\qquad
 d=\max_{a,b}\sum_{\alpha:\tau_\alpha>0}p_\alpha(a,b)^{8/5},
```

where $`s_i`$ are singular values and the maximum omits null atoms.
We prove

```math
Z_5\ge(1+\tau)^5-\frac{(d\tau)^{5/2}}{3\sqrt3}.
 \tag{2}
```

Thus it suffices that $`d\le(90\sqrt3)^{2/5}`$, which follows
from (1) by summing the probabilities over all nonempty subsets.
This also covers arbitrary coordinates for which all conditional
nonempty moments vanish, in which case $`Z_n=1`$.

## The transfer on marked rungs

The two outer points of a face occur together only there, so the
corresponding signs average away. Consecutive points $`i,i+1`$ occur
together precisely on faces $`i,i+1`$. On averaging each sign the
two occurrences give one plus the product of the four marks of that
coordinate on the square. In the expansion over subsets of coordinates,
the two off-diagonal incidences appear in no other surviving square.
Integrating them replaces their products by $`m_\alpha`$. The remaining
rungs $`s=(a,b,z)`$ are independent, with type law $`\mu\otimes\nu`$
and the specified conditional mark law. Denote this joint law by $`\pi`$.
Consequently

```math
Z_n=\operatorname{tr}T^n,\qquad T=P+B,\qquad
 B(s,t)=\sum_{\alpha\ne\varnothing}
 z_\alpha(s)z_\alpha(t)m_\alpha(a_s,b_t)m_\alpha(a_t,b_s)
```

on $`L^2(\pi)`$, where $`P`$ has kernel one. This is the
multi-coordinate version of the transfer in Peng–Wu §4.2.
Averaging the two diagonal marks gives
$`\langle1,B1\rangle=\sum_\alpha t(C_4,m_\alpha)=\tau`$
by the four-cycle singular-value identity. The largest eigenvalue of
$`T`$ is therefore at least $`1+\tau`$.

## The negative spectrum

For a selfadjoint $`A`$ let $`A_-\ge0`$ denote its negative part.
For each $`\alpha`$ with $`\tau_\alpha>0`$ define the operator
$`F_\alpha`$ on the type product space with kernel

```math
F_\alpha((a,b),(u,v))=m_\alpha(a,v)m_\alpha(u,b).
```

In singular bases $`m_\alpha=\sum_i s_i f_i\otimes g_i`$,
this exchanges $`f_i\otimes g_j`$ and $`f_j\otimes g_i`$ with weight
$`s_i s_j`$, and vanishes on their orthogonal complement.
For $`t_i=s_i^4/\tau_\alpha`$ and $`q=\sum_i t_i^2`$,

```math
\frac{\operatorname{tr}(F_\alpha)_-^5}{\tau_\alpha^{5/2}}
 =\sum_{i<j}(t_i t_j)^{5/4}
 \le \tfrac12\sqrt{(1-q)
  \left((\sum_i t_i^{3/2})^2-\sum_i t_i^3\right)}
 \le \tfrac12(1-q)\sqrt q\le\frac1{3\sqrt3}.
 \tag{3}
```

The first inequality is Cauchy–Schwarz on pairs. The second uses
$`\sum_i t_i=1`$, hence $`(\sum_i t_i^{3/2})^2\le q`$
and $`\sum_i t_i^3\ge q^2`$.

Omit zero $`\tau_\alpha`$, which give zero summands of $`B`$.
Map the marked rung space to the direct sum of the type product spaces by

```math
(\Lambda f)_\alpha(a,b)
 =\tau_\alpha^{3/16}\mathbb E(z_\alpha f\mid a,b),\qquad
 F=\bigoplus_\alpha \tau_\alpha^{-3/8}F_\alpha .
```

Then $`B=\Lambda^*F\Lambda`$. By conditional Cauchy–Schwarz and
Hölder with exponents $`8/3,8/5`$,

```math
\|\Lambda\|_{\rm op}^2
 \le\max_{a,b}\sum_\alpha\tau_\alpha^{3/8}p_\alpha(a,b)
 \le \tau^{3/8}d^{5/8}.
 \tag{4}
```

Since $`T\ge-\Lambda^*F_-\Lambda`$, min–max bounds
$`\operatorname{tr}T_-^5`$ above by
$`\operatorname{tr}(\Lambda^*F_-\Lambda)^5`$.
In an orthonormal eigenbasis $`e_i`$ of the latter compression before
taking its fifth power, scalar Jensen gives

```math
\langle\Lambda e_i,F_-\Lambda e_i\rangle^5
 \le\|\Lambda\|_{\rm op}^{8}
       \langle\Lambda e_i,F_-^5\Lambda e_i\rangle .
```

Summing, taking the trace cyclically, and applying (3)–(4) gives

```math
\begin{aligned}
 \operatorname{tr}T_-^5
 &\le \|\Lambda\|_{\rm op}^{8}
       \operatorname{tr}(F_-^5\Lambda\Lambda^*)\\
 &\le \|\Lambda\|_{\rm op}^{8}
       \sum_\alpha \tau_\alpha^{-3/2}
       \operatorname{tr}(F_\alpha)_-^5
 \le \frac{(d\tau)^{5/2}}{3\sqrt3}.
 \end{aligned}
```

Indeed the diagonal blocks of $`\Lambda\Lambda^*`$ are multiplication
by $`\tau_\alpha^{3/8}p_\alpha\le\tau_\alpha^{3/8}`$.
This proves (2).

Finally $`(1+\tau)^5-1\ge30\tau^{5/2}`$ by pairing the terms
$`5\tau,5\tau^4`$ and $`10\tau^2,10\tau^3`$ in the binomial expansion.
Under the bound on $`d`$, the fifth powers of the negative eigenvalue
magnitudes thus sum to at most $`(1+\tau)^5-1`$.
For all $`n\ge5`$ their $`n`$-th powers sum to at most
$`((1+\tau)^5-1)^{n/5}\le(1+\tau)^n-1`$.
The largest eigenvalue suffices to finish the proof.

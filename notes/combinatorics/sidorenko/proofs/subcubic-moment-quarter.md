# A moment bound above $`11/4`$ by iteration

Use the graph $`H_0`$ and the notation of
[the one-sixth estimate](subcubic-moment-sixth.md), called A.
We refer to its sources C, R, S by the same names and to
[the exceptional-set argument](subcubic-moment-two-elevenths.md)
as B. We use the [two-square](two-square-entropy.md) and
[weighted square](tilted-square.md) bounds

```math
\|G\|_{S_4}^4\le(\mathbb E G)(\mathbb E G^3)^{1/6}t(H,G)^{1/6},
 \qquad
 \|G^{15/17}\|_{17/12\to17/5}^{17}\le t(H,G)
\qquad\text{(E)}
```

for nonnegative kernels of finite third moment. The kernel power
is pointwise and subscripts on arrows denote Lebesgue exponents.

**Theorem.** Fix $`0<\delta<1/4`$, $`M_1<\infty`$, and put

```math
\kappa=\frac{2(1-4\delta)}{21-12\delta}>0 .
```

Uniformly over nonnegative measurable rectangular kernels $`W`$
with both degrees one and $`\mathbb E W^{3-\delta}\le M_1`$,
as $`x=t(C_4,W)-1\downarrow0`$,

```math
t(H,W)\ge1+5x-
 O_{M_1,\delta}\big(x^{1+\kappa/4}(1+|\log x|)^3\big).
```

In particular $`t(H,W)\ge1+4x`$ for sufficiently small $`x`$
depending only on $`M_1,\delta`$. The third moment may be infinite.
The unrestricted Sidorenko inequality for $`H_0`$ remains open.

## An auxiliary statement with a growing third moment

Write $`x=\epsilon^4>0,\ U=W-1,\ L_0=1+|\log\epsilon|`$.
Keep the degree and moment assumptions of the theorem and set

```math
a=3\kappa,\qquad
 \lambda=\frac{4+\kappa}{2-\delta},\qquad
 \alpha=\lambda\delta .
```

We have $`a\le2/7`$, $`a=(2-a)(1-4\delta)/6`$
and $`a\le(4-7\alpha)/12`$. For the last inequality,
$`\kappa\le(8-32\delta)/(72-29\delta)`$ by direct comparison.
In particular $`\alpha<4/7`$.

For now take finite spaces. Impose the additional bound

```math
\mathbb E W^3\le M=C_0\epsilon^{-\alpha},
 \quad C_0\ge1.
\qquad\text{(1)}
```

For $`0\le b\le4/7`$ let $`\mathcal P(b)`$ be the assertion

```math
t(H,W)\ge1-O(\epsilon^{-b}x)
 \quad\text{as }\epsilon\downarrow0
```

for every fixed $`C_0,M_1`$, with constants allowed to depend on
these bounds and $`\delta,b`$. Estimate (A1) proves
$`\mathcal P(4/7)`$.

We prove that $`\mathcal P(b)`$ implies

```math
\begin{gathered}
 t(H,W)\ge1+5x-O(qx),\\
 \sigma=\epsilon^{a-b/12},\quad
 \rho=\sigma L_0^3,\quad m_0=\epsilon^{-b/12}L_0^3,\quad
 q=(m_0^2\rho)^{1/3}=\epsilon^{\kappa-b/12}L_0^3 .
 \end{gathered}
\qquad\text{(2)}
```

Here $`q`$ can be large in the first iterations. We will use
$`1\le m_0,\ \sigma\le\rho\le q\le m_0`$.

## Controlling a band of entries

Assume $`\mathcal P(b)`$ and $`t(H,W)\le1+5x`$.
Define $`G_s=W1_{\{W>s\}}`$, $`h=\epsilon^{-4/3}`$.
For all $`s\ge h`$,

```math
t(H,G_s)\lesssim\mathbb E G_s+\epsilon^{-b}x.
\qquad\text{(3)}
```

Indeed, let $`\eta=\mathbb E G_s\lesssim s^{-7/4}`$ and $`V=W-G_s`$.
Then $`s\eta=o(1)`$, $`\sqrt\eta=O(\epsilon^{7/6})`$,
and (C2) gives $`\|V-1\|_{S_4}=O(\epsilon)`$.
Apply the fixed point of S and the argument of (A5).
The normalized $`V'`$ has both degrees one,
$`\epsilon'=\|V'-1\|_{S_4}=O(\epsilon)`$,
third moment $`O(M)`$ and bounded $`3-\delta`$ moment.
The latter uses only the bounded factors $`f^\delta g^\delta`$
left by the change of laws. Hence (1) holds at $`\epsilon'`$
with an enlarged fixed constant whenever $`\epsilon'>0`$.
By $`\mathcal P(b)`$,
$`t(H,V)\ge(1-O(\eta))t(H,V')\ge1-O(\eta+\epsilon^{4-b})`$,
also valid when $`\epsilon'=0`$.
Use $`t(H,W)\ge t(H,V)+t(H,G_s)`$ to obtain (3).

We deduce

```math
s\|G_s\|_{S_4}^2\lesssim\sigma
 \quad (s\ge\epsilon^{-1/2}).
\qquad\text{(4)}
```

Up to $`T=\epsilon^{-2+a}\ge h`$, (C2) gives the bound
$`O(s\epsilon^2+s^{-1+\delta})=O(\epsilon^a)`$,
since $`(1-\delta)/2\ge a`$.
For $`s\ge T`$ write $`J_s=W1_{\{s<W\le2s\}}`$ and
$`M_s=\min(M,s^\delta)`$. Then
$`\mathbb E J_s^3\lesssim M_s`$, $`\mathbb E G_s\lesssim M_s/s^2`$.
By (E) and (3),

```math
s\|J_s\|_{S_4}^2
 \lesssim M_s^{2/3}s^{-1/6}
           +M^{7/12}\epsilon^{(4-b)/12}
 \lesssim T^{-(1-4\delta)/6}+\epsilon^{(4-7\alpha-b)/12}
 \lesssim \sigma .
```

Sum $`\|J_{2^js}\|_{S_4}`$ for $`j\ge0`$ as a geometric series
to obtain (4).

## A new pair of Lebesgue exponents

For the lower tail $`N`$ in C, we will show

```math
\mathbb E N^3\lesssim m_0 x .
\qquad\text{(5)}
```

In this step only, take $`D=\epsilon^{-16/7}`$,
$`V_0=W1_{\{W\le D\}},\ U_0=V_0-1`$ and $`B_2=|U_0|^2`$
pointwise. The removed mass is $`O(D^{-7/4})=O(x)`$.
We claim

```math
\|U_0\|_{10/7\to10/3}\lesssim L_0\epsilon^{-7b/120},
 \qquad
 \|B_2\|_{10/3\to10/7}\lesssim L_0\epsilon^{-b/40}.
\qquad\text{(6)}
```

For $`W1_{\{W\le h\}}-1`$, interpolate the kernel cap $`h`$
with the $`L^2`$ operator bound $`O(\epsilon)`$ from (C2).
This gives $`O(h^{2/5}\epsilon^{3/5})=O(1)`$
for the first norm. On each dyadic band $`J_s`$ above $`h`$
and below $`D`$, cutting the last at $`D`$, we have by (3)

```math
t(H,J_s)\lesssim s^{-7/4}+\epsilon^{-b}x
 \lesssim \epsilon^{-b}s^{-7/4}.
```

Positivity and (E) therefore give

```math
\|J_s\|_{17/12\to17/5}
 \le (2s)^{2/17}t(H,J_s)^{1/17}
 \lesssim \epsilon^{-b/17}s^{1/68}.
```

By (4), $`\|J_s\|_{2\to2}\lesssim  \epsilon^{-b/24}s^{-1/2}`$.
Interpolate with weights $`34/35,\ 1/35`$, respectively.
The powers of $`s`$ cancel and the resulting
$`10/7\to10/3`$ norm is $`O(\epsilon^{-7b/120})`$.

For the second norm, $`B_2\le1+V_0^2`$.
On bands from $`s=1`$ up to $`D`$, the same $`2\to2`$
bound for $`J_s`$ holds. Indeed below $`\epsilon^{-1/2}`$
use (C2) and $`s\epsilon^2+s^{-3/4}\lesssim1`$.
For the pointwise square $`J_s^2`$, positivity now gives

```math
\|J_s^2\|_{2\to2}\lesssim\epsilon^{-b/24}s^{1/2},
 \qquad
 \|J_s^2\|_{\infty\to1}=\mathbb E J_s^2\lesssim s^{-3/4}.
```

With weights $`3/5,\ 2/5`$ the powers of $`s`$ again cancel.
This bounds the $`10/3\to10/7`$ norm by $`O(\epsilon^{-b/40})`$.
Summing the $`O(L_0)`$ bands in each calculation proves (6).

Use the fixed point in the proof of (A7) on $`L^{10/7}`$.
With $`d_2(u)=\mathbb E_y U_0(u,y)^2`$, solve

```math
w=1+d_2+(C m_0)^{-1}B_2|U_0^*w|.
```

By (6) and duality the map has Lipschitz constant at most $`1/2`$
for a sufficiently large fixed $`C`$, since $`7/120+1/40=1/12`$.
Also $`\|d_2\|_{10/7}=O(1)`$ by the $`L^{3/2}`$ estimate of A.
Thus $`w\ge1+d_2`$, $`\mathbb E w=O(1)`$. For
$`X(y)=\mathbb E_u w(u)(1+|U_0(u,y)|)\le3\mathbb E w+U_0^*w`$
we obtain

```math
\mathbb E_y X(y)U_0(u,y)^2\lesssim m_0 w(u).
```

The level integral (C4) as applied in (A7) now costs $`O(m_0x)`$.
Indeed (C2) gives $`\|U_0\|_{S_4}=O(\epsilon)`$.
For the cubic term, Cauchy–Schwarz bounds the weighted inner
product times $`\min(w(u)^{-1},w(v)^{-1})`$ by $`O(m_0)`$.
The pair terms cost $`O(x)`$ by the same nested row restrictions
as in A. The three deleted column masses are at most one and
have means $`O(x)`$, proving (5).

## Error estimates for the iteration

We check (2) using (C8). Keep (A2), with (5) in place of its
third-moment bound on $`N`$. Equation (4) gives the first three
estimates of (A8), and (A9)–(A10), with the new parameters.
For clarity, the thresholds in the weak tail bounds in R for
$`K=UU^*`$ and $`L_y`$ require $`s\|G_s\|_{S_4}^2\lesssim\sigma`$
starting at a constant times $`\rho/\epsilon^2`$, covered by (4)
since $`\rho\ge\epsilon^{2/7}`$. The cutoff $`\epsilon^{-3}`$
in (A10) is above this scale since $`\rho\le m_0=o(\epsilon^{-1})`$.
The middle bands of (R4) are covered by (4), and the two outer
costs in (R7) satisfy
$`\epsilon^{9/2}+M\epsilon^6\lesssim x\rho`$.
These uses do not require $`\rho\le1`$.

For the weighted integrals of (A8), equation (R8) with (5)
uses the splitting height $`s\epsilon^2(m_0/\sigma)^{1/3}`$
for $`n`$ on each middle band. The band costs
$`O((m_0^2\sigma)^{1/3}x)`$, giving $`O(qx)`$ after summing.
The outer costs are $`O(\sqrt M\,\epsilon^{9/2}+M\epsilon^6) =O(qx)`$ by $`\alpha<4/7,\ q\ge\epsilon^{2/21}`$.
For the other integral use the split $`W=q/\epsilon^2`$
in R and $`\sqrt{\rho/q}\le q`$.
The consecutive triple calculation of R thus applies.
In its comparison of the slice moments,
$`m_0^{3/4}\rho^{1/4}\ge\sqrt\rho`$ follows from
$`m_0\ge\max(1,\rho)`$. The mixed terms cost
$`O(xm_0^{1/2}\rho^{1/3})=O(qx)`$ and the pure term costs
$`O(xm_0^{2/3}\rho^{1/3})=O(qx)`$.

For nonconsecutive triples use the signed calculation of A.

* The two-$`B`$ term, with $`B`$ here the cubic tensor, costs
  $`O(xm_0^{1/3}\rho^{2/3}+\sigma^2\epsilon^6)=O(qx)`$
  by (5), (A10) and $`\rho\le m_0`$.
* Terms with no $`B`$ cost $`O(M^{3/4}\epsilon^{9/2})=O(qx)`$
  since $`1/2-3\alpha/4\ge(4-7\alpha)/36\ge\kappa`$.
  Terms with one $`B`$ and at least one $`L=U^*U`$ cost
  $`O(M^{1/4}\epsilon^{9/2}\sqrt\rho)=O(qx)`$, using
  $`\alpha<4/7,\ \rho\le m_0,\ b\le4/7`$.
* For the remaining signed contraction $`I`$ of A, (5) bounds both
  $`\|N\|_2`$ and $`\|n\|_3`$ by $`O((m_0 x)^{1/3})`$.
  Consequently

```math
|I|\lesssim (m_0x)^{1/3}
   \left((m_0x)^{2/3}\epsilon^{8/3}\rho^{2/3}
                  +\sigma^2\epsilon^6\right)^{1/2}
   \lesssim qx .
```

  For the last tail term use
  $`\epsilon^{1/3}m_0^{1/3}\sigma/q     \le\epsilon^{1/3}m_0^{1/3}=o(1)`$
  since $`\sigma\le q`$.

This proves (2). In particular $`\mathcal P(b)`$ implies
$`\mathcal P(b/12)`$ because $`\epsilon^\kappa L_0^3=O(1)`$.
Starting at $`4/7`$, after finitely many steps $`b<12\kappa`$,
so (2) gives $`\mathcal P(0)`$. Applying (2) once more yields

```math
t(H,W)\ge1+5x-O(\epsilon^\kappa L_0^3 x)
 \quad\text{under (1).}
\qquad\text{(7)}
```

This passes to arbitrary probability spaces under (1) by the finite
product partition approximation of A. Compression cannot increase
$`\epsilon`$, so the upper bound (1) on the third moment is preserved.

## Dropping the third-moment hypothesis

Apply the argument of B with $`\lambda,\kappa`$ above, using (7)
in place of (A3). We give the parameter checks. Deleting
$`W>\epsilon^{-\lambda}`$ costs mean $`O(\epsilon^{4+\kappa})`$
since $`\lambda(2-\delta)=4+\kappa`$.
For any further deletion leaving total missing mean
$`\xi=O(\epsilon^{4-\kappa})`$, we have
$`\epsilon^{-\lambda}\xi=o(1)`$ since $`\lambda<5/2`$.
The normalization in (B2)–(B3) gives a centered $`S_4`$ norm
$`O(\epsilon)`$, bounded $`3-\delta`$ moment and third moment
$`O(\epsilon^{-\lambda\delta})=O(\epsilon^{-\alpha})`$.
Thus (7) gives the lower bound in (B2) by the same normalization.

Now suppose $`t(H,W)\le1+5x`$. In (B4) apply (E) on the bands
above the truncation. At height $`s`$ the mean, third moment and
$`H`$ density are $`O(s^{-2+\delta}),O(s^\delta),O(x)`$
respectively. Summing the $`S_4`$ norms geometrically shows
the fourth power of the deleted norm is
$`O(\epsilon^{4+\kappa+(4-\alpha)/6})`$.
On each exceptional set in B the mean and $`H`$ density of the
restriction are $`O(\epsilon^{4-\kappa})`$, while its third moment
is $`O(\epsilon^{-\alpha})`$. Equation (E) bounds the fourth power
of its $`S_4`$ norm by $`O(\epsilon^{(7(4-\kappa)-\alpha)/6})`$.
Both bounds are $`O(\epsilon^{4+4\kappa})`$, since
$`4-\alpha\ge31\kappa`$ by $`\alpha<4/7,\ \kappa\le2/21`$.

Hence the multiplier comparison of B for the original truncation
gives the normalized centered norm
$`\epsilon+O(\epsilon^{1+\kappa})`$.
Use (7) with this sharper comparison. The density factor in the
normalization differs from one by $`O(\epsilon^{4+\kappa})`$,
which proves the theorem. When $`x=0`$, $`W=1`$ almost everywhere.

## Dependencies

Dependencies: the [one-sixth estimate](subcubic-moment-sixth.md), [exceptional-set argument](subcubic-moment-two-elevenths.md), [cubic-moment proof](cubic-moment-local.md), [quantitative cubic estimate](rootM2.md), [local normalization](subcubic-moment-local.md), [two-square entropy bound](two-square-entropy.md), and [weighted-square operator bound](tilted-square.md).

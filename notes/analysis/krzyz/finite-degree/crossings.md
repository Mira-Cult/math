# Extra loss near slope crossings and the first nine coefficients

**Theorem.** For every $`n\ge1`$, one has $`M_n<0.7479`$ and every
maximizer has $`N>8n/9`$. Thus the full-degree criterion settles the complete
result, including equality, for $`n\le9`$.

We use the notation, normalization, and estimates (2)–(5) of
[the slope comparison](slope.md), including the extremal hypotheses there.
The argument for (6) discarded positive terms on *both* sides of the
crossings $`s=1`$. We retain those terms here.

## A sharper Laplace estimate

In (4) of the [slope comparison](slope.md#cancellation-at-large-slopes),
we can replace $`K_\gamma`$ by
```math
 K^+_\gamma=\frac1{1000}\sum_{j=0}^4 c_j F(q_\gamma+21j/50),
 \qquad (c_0,c_1,c_2,c_3,c_4)=(156,685,-1135,3580,-2262).
```
Indeed, the positive Laplace measure $`\nu`$ in that argument bounds the
absolute oscillatory integral by
$`\int_0^\infty e^{-\lambda q_\gamma}(1+\lambda^2)^{-1/2}\,d\nu(\lambda)`$,
before the last scalar inequality in the proof of (4). Use instead
```math
 \frac1{\sqrt{1+\lambda^2}}
 < \frac1{1000}\sum_{j=0}^4 c_j w^j,
 \qquad w=e^{-21\lambda/50},\qquad \lambda\ge0.
```
To check this put $`t=(1-w)/(1+w)`$, so
$`\lambda=(100/21)\mathrm{arctanh}t\ge(100/63)t(3+t^2)`$.
Define $`R(t)=\sum_{j=0}^4 c_j(1-t)^j(1+t)^{4-j}`$. The polynomial
```math
 Q(t)=R(t)^2\big(63^2+100^2t^2(3+t^2)^2\big)-63000^2(1+t)^8
```
is positive for $`0\le t\le1`$. For a short integer check, all coefficients of
```math
 8^{14}(1+x)^{14}Q\left(\frac{i+(i+1)x}{8(1+x)}\right),
 \qquad i=0,\ldots,7,
```
are positive, with minimum $`71936631698144371776`$. Each test covers one
eighth of the interval by $`0\le x<\infty`$ and the positive leading
coefficient at its right endpoint. This also gives $`R(t)>0`$ by continuity
since $`R(0)=1024`$. Taking square roots proves the scalar inequality.
Integration gives the displayed replacement by the formula for $`F`$.

## A lower bound for each gap

Fix $`\gamma=6`$ or $`27/5`$, and let $`\tau=1/(\gamma-1)`$.
In a gap put $`v=\Delta/2`$, and write the loss in the coordinate $`y=n\theta`$
as $`\mathcal L=\int(1-\cos g)\,dy`$. Let $`W`$ be the integral of
$`w=\min(1,\tau(s-1))`$ over its outer parts $`s>1`$, in the same coordinate.
With the replacement above, the coupling argument before (6) of [the slope comparison](slope.md#coupling-and-summation)
gives
```math
 \mathcal L\ge W-2K^+_\gamma-2\tau v+(2+\tau)(2v-D)+E,\qquad\text{(7)}
```
where the previously discarded nonnegative terms are
```math
 E=\int_{s<1}(2s-1)(1-\cos g)\,dy+
   \int_{s>1}(1-w)(1-\cos g)\,dy
```
within this gap. Indeed the part of the middle integral already counted
is $`2(\Delta-D)`$, and the weighted outer integrals give at least
$`W-2K^+_\gamma-\tau D`$. These statements include the case of an empty
middle interval, then $`v=D=0`$.

For $`a>1`$ set $`q_a=q(a)`$ and $`\tau_a=1/(a-1)`$. We claim that when
$`q_2\le v\le\pi/2`$,
```math
 E\ge2\sum_{a\in\{2,\gamma\}}\int_0^{q_a}
       (V(u)-\tau_a)(1-\cos(v-u))\,du.\qquad\text{(8)}
```
In this range both crossings $`l,r`$ exist. At $`l`$ use phase $`b=-g`$
and at $`r`$ use $`b=g`$. On either side of either crossing, put
$`u=b-b_{\rm in}`$ where $`b_{\rm in}`$ is the phase at that crossing.
On the outer side $`u`$ increases from zero to infinity toward the pole.
On the inner side $`u`$ increases from zero to $`2v`$ toward the opposite
crossing. Use only $`0<u<v`$ from either end on the inner side, so these
pieces are disjoint. On every piece the phase is $`b_{\rm in}+u`$ and
$`|du/dy|=|s-1|`$. The speed estimate in (3) shows that
```math
 \left|\frac{d}{dy}q(s)\right|=
 \frac{|s-1|}{\sqrt2\,s^{3/2}}\left|\frac{ds}{dy}\right|
 \le |s-1|,\qquad q(s)\le u.
```
Here we use the same formula for $`q`$ also when $`s<1`$, so
$`q(s)=q(1/s)`$. Since $`V`$ is decreasing, on the inner side
```math
 (2s-1)|dy/du|=\frac1{1-s}-2=V(q(s))-1\ge V(u)-1
```
for $`0<u<q_2`$. On the outer side,
```math
 (1-w)|dy/du|\ge \frac1{s-1}-\tau=V(q(s))-\tau\ge V(u)-\tau
```
for $`0<u<q_\gamma`$. These lower bounds are nonnegative, and the
singularity of $`V`$ at zero is integrable. Finally the two starting
phases sum to $`-2v`$, so the two cosines at distance $`u`$ sum to at most
$`2\cos(v-u)`$ since $`q_2,q_\gamma<\pi/2`$. This proves (8).

## A common affine estimate

Let $`P(z)=z^2/2-z^4/24`$. For the parameters $`v_0`$ in the table below set
```math
 H(v)=(2+\tau)(v-\sin v)+
      \sum_{a\in\{2,\gamma\}}\int_0^{q_a}(V(u)-\tau_a)P(v-u)\,du,
 \qquad p=H'(v_0),\quad b_0=H(v_0)-pv_0.
```
We have for every $`v\ge0`$
```math
 (2+\tau)(2v-D)+E\ge2(pv+b_0).\qquad\text{(9)}
```
First suppose $`q_2\le v\le\pi/2`$. Use $`D\le2\sin v`$, (8), and
$`1-\cos z\ge P(z)`$ on $`|z|\le\pi/2`$ to bound the left side below by
$`2H(v)`$. The term $`v-\sin v`$ is convex there. For the other terms,
put $`z=v-u`$ and $`t=v_0-u`$. Then $`|z|\le\pi/2`$ and $`|t|<0.7`$ since
$`q_\gamma<1.22`$. Thus
```math
 P(z)-P(t)-P'(t)(z-t)
 =\frac{(z-t)^2}{24}(12-z^2-2zt-3t^2)\ge0.
```
This proves the tangent estimate on that interval.
For $`0\le v<q_2`$, the right side of (9) is negative by the table
and $`q_2<0.18`$, whereas $`D\le2v`$. For $`v\ge\pi/2`$, use $`D\le2`$ and
$`E\ge0`$. The line $`(2+\tau)(v-1)`$ dominates $`pv+b_0`$ there since it
has larger slope and is already larger at $`\pi/2`$, again by the table.

## Summation and the strict gap

If $`N/n\le\rho\le1`$, sum (7) and (9) using
$`\sum v=\pi n(1-x)`$, $`\sum W=2\pi n\tau(I(\gamma)-x)`$
and $`K^+_\gamma-b_0>0`$. By (2),
```math
 M_n\le J(x)=1+\tau-\tau X(A,\gamma)-p(1-x)
                    +\frac{\rho}{\pi}(K^+_\gamma-b_0).
```
For $`x=X(A,1)\in[x_*,1]`$ this is concave with derivative
$`J'(x)=p-\tau\sqrt{(\gamma-A)/(1-A)}`$ in the interior.
The table gives strict enclosures at $`x_0=X(A_0,1)`$.

| $`\rho,\gamma,A_0,v_0`$ | $`p`$ | $`b_0`$ | $`K^+_\gamma`$ | $`J(x_0)`$ | $`J'(x_0)`$ |
| --- | --- | --- | --- | --- | --- |
| $`1,6,0.506,0.5575`$ | (0.66693, 0.66694) | (−0.22062, −0.22061) | (0.10584, 0.10585) | (0.747890, 0.747891) | (−0.00005, −0.00004) |
| $`8/9,27/5,0.525,0.587`$ | (0.72798, 0.72799) | (−0.25638, −0.25637) | (0.12606, 0.12607) | (0.735299, 0.735300) | (−0.00012, −0.00011) |

In both rows $`M_n\le J(x_0)+J'(x_0)(x_*-x_0)`$. Since
$`\partial_A X(A,1)\le2/\pi<1`$ for $`A\ge1/2`$, we have
$`x_0-x_*\le A_0-1/2`$. Thus the first row gives $`M_n<0.7479`$.
If $`N/n\le8/9`$, the second gives $`M_n<0.73531<2/e`$, a contradiction.

For $`n\le9`$, $`N>8n/9`$ and $`N\le n`$ imply $`N=n`$ by integrality.
By the Agler–McCarthy and Lei–Zhang full-degree theorem as stated in
[Wikström, arXiv:2610.15206v2, Theorem 3.1](https://arxiv.org/pdf/2610.15206v2#page=5),
the maximum equals $`2/e`$ and every maximizer is a rotation of the stated
example. Conversely each rotation attains the value by expansion.
The argument applies to every actual maximizer, counting only distinct
positive atoms. If atoms coalesce or disappear, their actual smaller
support is already covered. No assumption of nondegeneracy or of
strict separation enters this conclusion. For larger $`n`$ this method
still leaves deficient degrees $`8n/9<N<n`$.

## Reproducing the table

Only elementary enclosures are needed. In addition to the recipes in
[the slope comparison](slope.md#coupling-and-summation), expand the
polynomials in the integrals of $`H`$ and $`H'`$ and use, for $`k=0,\ldots,4`$,
```math
 \int_0^{q_a}u^k(V(u)-\tau_a)\,du
 =(\sqrt2)^{k+1}\sum_{j=0}^{2k}(-1)^j\binom{2k}j
 \big((1+\tau_a)L_{j-k-2}-\tau_a L_{j-k}\big),
 \quad L_i=\int_1^{\sqrt a}w^i\,dw.
```
This follows by $`u=\sqrt2(w-1)^2/w`$. For $`L_{-1}=\log\sqrt a`$ put
$`z=(\sqrt a-1)/(\sqrt a+1)`$ and sum $`2z^j/j`$ over positive odd $`j\le41`$,
with tail between zero and $`2z^{43}/(43(1-z^2))`$.
The [rational arithmetic check](../code/crossing_bound.py) verifies the
integer polynomial test and these intervals. It does not check the analytic steps.

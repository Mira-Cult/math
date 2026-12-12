# A two-fifths frequency bound by resampling pairs

[Back to the collection overview](../README.md)


This argument addresses Frankl's union-closed sets conjecture. It uses
conditional resampling of pairs as in [YZ26](../references.md), §4.3.
The resampled pairs agree on their union. At coordinates of large conditional
entropy we also give them a common randomized signal about the number
of sets in the pair that contain the coordinate.

**Frequency theorem.** Every finite union-closed family with nonempty
union has an element present in strictly more than $`0.4000032`$ of its members.
This is a computer-assisted bound. The [two integer verifiers](../code/README.md)
cover complementary ranges of the conditional entropy.

We prove the following entropy statement with natural logarithms. Let $`X`$
be a random subset of a finite ground set such that every element has
omission probability $`q=3/5`$. There are two unions $`U,G`$ of samples
from this law, with the dependence specified below, such that
```math
H(U)+\frac{17}{20}H(G)\ge
 \left(\frac{37}{20}+0.0000148\right)H(X).\qquad\text{(1)}
```
The [exact-mean reduction](low-entropy.md#the-frequency-consequence)
then gives the frequency theorem. In particular it handles omission
probabilities greater than $`3/5`$ in a hypothetical counterexample. The
argument leaves open the frequency threshold $`1/2`$.

## The pairs and their common record

Fix a coordinate order. Take independent copies $`A,B`$ of $`X`$ and
let $`G=A\cup B`$. At each coordinate $`i`$, use omission indicators and
label the possibilities $`(1,1),(1,0),(0,1),(0,0)`$ for the pair
by $`0,1,2,3`$, respectively. Let $`x,y`$ be the probabilities of omission
given the separate histories of $`A,B`$ before $`i`$. These are independent
with identical law. Write $`h`$ for binary entropy with $`0\log 0=0`$ and put
```math
e_i=\mathbb E h(x),\qquad \mathbb E x=q=3/5,\qquad
 \pi(x,y)=(xy,x(1-y),(1-x)y,(1-x)(1-y)).
```
The conditional label law given the pair of histories is $`\pi(x,y)`$.

Given $`A,B`$, generate signals $`M_i`$ independently. If $`e_i<3/5`$, the
signal space has size $`D_i=1`$ and the signal is constant. Otherwise put
$`D_i=2^{40}`$, $`\rho=5/8`$, and choose a symmetric function $`b=b(x,y)`$
taking values strictly between $`0`$ and $`1`$ with $`D_i b`$ integral.
The [checker](../code/verify_pairs.cpp) specifies the choice described below.
Use the uniform reference measure on $`s\in\{0,1/D_i,\ldots,(D_i-1)/D_i\}`$.
For a pair of label $`j`$ the signal has the following density on this space,
```math
\ell_0(s)=1,\quad
 \ell_1(s)=\ell_2(s)=1-\rho+\rho\frac{1_{s\lt b}}b,\quad
 \ell_3(s)=1-\rho+\rho\frac{1_{s\ge b}}{1-b}.
```
For a constant signal all four densities are $`1`$. In either case the
distribution depends on the two sets only through the histories and
current label.

Put $`M=(M_i)_i`$ and $`Z=(G,M)`$. Given $`Z`$, draw a second pair $`C,D`$
independently of $`A,B`$ with the same conditional law. In particular
each pair separately has the law of two independent copies of $`X`$.
Let $`U=A\cup C`$. The four choices of a member of each pair yield unions
with the same law as $`U`$, by symmetry within the pairs.

At coordinate $`i`$ write $`S_r`$ for the label in pair $`r=1,2`$ and $`F_r`$
for the two histories of that pair. Set $`F=(F_1,F_2)`$. Let
$`P_{jk}=\Pr(S_1=j,S_2=k\mid F)`$. The common union forces
$`(S_1,S_2)`$ to be $`00`$ or one of the nine $`jk`$ with $`j,k\ge1`$.
The probabilities of omission in the four recombined unions, given $`F`$,
are $`P_{00}+P_{st}`$ with $`1\le s,t\le2`$. Define
```math
\begin{aligned}
 L_i&=\tfrac14\mathbb E\sum_{s,t=1}^2 h(P_{00}+P_{st}),\\
 R_i&=4e_i+2H(M_i\mid A,B)-\log D_i-H(S_1,S_2,M_i\mid F).
 \end{aligned}
```
The chain rule and conditioning on the four histories show
$`H(U)\ge\sum_i L_i`$. We also have $`H(G)\ge\sum_i R_i`$. Indeed,
conditional independence given $`Z`$ and the fact that $`G`$ is determined
by either pair give
```math
\begin{aligned}
 H(A,B,C,D,M)
 &=2H(A,B,M)-H(G,M)\\
 &=4H(X)+2\sum_i H(M_i\mid A,B)-H(G)-H(M\mid G).
 \end{aligned}
```
The left side is at most $`\sum_i H(S_1,S_2,M_i\mid F)`$ because
including the past signals in each conditioning can only decrease
entropy. Now use $`H(M\mid G)\le\sum_i\log D_i`$ and $`\sum_i e_i=H(X)`$.

With $`\kappa=17/20`$ we will prove
```math
L_i+\kappa R_i\ge (1+\kappa+0.0000148)e_i.\qquad\text{(2)}
```
This implies (1) by summation. For $`e_i\le4/25`$ use the
[low-entropy comparison](low-entropy.md#local-setting-and-claim).
Its hypotheses hold because $`M_i`$ is constant and the two pairs
are conditionally independent and identically distributed given $`Z`$.
Its additive gain $`\min\{.005e_i,10^{-5}\}`$ suffices as $`e_i\le 4/25`$.
We prove the rest of (2) below.

## A local comparison with four positive weights

Suppress $`i`$ and let $`4/25\le e\le h(q)<0.673012`$. Take positive
four-vectors $`z=z(x,y)`$ determined by the two forecasts of one pair.
Write $`w`$ for another value from the same range and $`\ell,\ell'`$
for the respective signal densities. For $`p=(p_{st})_{s,t=1}^2\in[0,1]^4`$
and $`\alpha=1/(4\kappa)=5/17`$, let
```math
K_*(p)=\prod_{s,t}p_{st}^{\alpha},\qquad
 K_{jk}(p)=\prod_{s,t}
 \begin{cases}
 p_{st}^{\alpha}&(s,t)=(j,k),\\
 (1-p_{st})^{\alpha}&(s,t)\ne(j,k)
 \end{cases}
 \quad(j,k\in\{1,2,3\}).
```
Require for any two possible forecast pairs, using the uniform
inner product of the densities, that
```math
N(z,w)=\max_p\left[z_0w_0 K_*(p)+
 \sum_{j,k=1}^3 z_jw_k\langle\ell_j,\ell'_k\rangle K_{jk}(p)\right]\le1.
\qquad\text{(3)}
```
Here $`N`$ also depends on the two associated signal thresholds.

Given $`F`$, use the two actual forecast pairs, and set
$`p_{st}=P_{00}+P_{st}`$. The summands in (3), before averaging the
densities, divided by $`D_i`$, define a subprobability measure on
$`(S_1,S_2,M_i)`$. The log-sum inequality bounds the entropy of the
conditional law by its cross entropy against this measure. After
averaging, the $`K`$ factors contribute $`L/\kappa`$. The two weight
vectors contribute $`-2\mathbb E[\pi\cdot\log z]`$ by conditioning
on each pair's own histories. The densities and uniform reference
contribute $`2H(M_i\mid A,B)-\log D_i`$ because
$`\mathbb E\log\ell_{S_1}(M_i)=\log D_i-H(M_i\mid A,B)`$, and likewise
for pair two. Rearranging gives
```math
L+\kappa R\ge\mathbb E J_z(x,y),\qquad
 J_z(x,y)=\tfrac{17}{10}\left[h(x)+h(y)+\pi(x,y)\cdot\log z\right].
\qquad\text{(4)}
```

## Certification by rectangles

The [integer checker](../code/verify_pairs.cpp) covers
$`[4/25,0.673012]`$ by closed intervals with one coefficient list per
interval. At shared endpoints choose the list matching the signal rule
above. For the chosen interval $`[e_-,e_+]`$, let $`W,V`$ be continuous
piecewise linear functions on $`[0,1]`$, with the listed knot values
and zero endpoints. Let $`Q`$ be piecewise linear on the same partition
with zero endpoints and values $`Q(a)=\min(e_-V(a),e_+V(a))`$ at knots.
Put
```math
\begin{aligned}
 B(x,y)={}&a_0+a_1(x+y)+a_2xy+a_3(h(x)+h(y))
     +a_4(xh(y)+yh(x))+a_5h(x)h(y)\\
 &+W(x)(y-q)+W(y)(x-q)+V(x)h(y)+V(y)h(x)-Q(x)-Q(y).
 \end{aligned}
```
Since $`Q(x)\le eV(x)`$, independence and the exact mean give
```math
\mathbb E B(x,y)\ge a_0+2a_1q+a_2q^2+2(a_3+a_4q)e+a_5e^2.
```
The checker verifies $`a_5\le0`$ and verifies that the right side exceeds
$`37e/20+10^{-5}`$ at both ends of the interval. Concavity in $`e`$
extends this bound to the interval.

A grid including all knots partitions the forecast square into
rectangles $`I`$. For each rectangle the checker supplies a nominal
positive vector $`z_I`$ and, when the signal is used, an integer
$`D_i b_I`$ strictly between $`0`$ and $`D_i`$. It computes a lower bound
$`d_I`$ for $`J_{z_I}-B`$ at all four corners. This suffices on the
entire rectangle by separate concavity. Indeed the coefficient of
$`h(x)`$ in the difference is
```math
17/10-a_3-a_4y-a_5h(y)-V(y).
```
It is nonnegative at the grid nodes by direct tests and concave
between nodes. All other terms are affine in $`x`$ there. The same
holds with $`x,y`$ interchanged.

Use $`z=z_I\exp(-10d_I/17)`$ throughout this rectangle, so $`J_z\ge B`$.
Equation (3) for these scaled vectors follows by homogeneity from
the checked inequalities
```math
17\log N(z_I,z_{I'})\le 10(d_I+d_{I'})\qquad\text{(5)}
```
for all pairs of rectangles. The checker uses only rectangles whose
first interval index is at least the second. For the transposed
rectangle exchange entries $`1,2`$ in the vector and leave the signal
threshold unchanged. This preserves (5) by permutation of rows or
columns of $`p`$. Exchanging the two rectangles transposes $`p`$, so
only unordered pairs with repetition are needed. At any grid node use
a fixed rule for the incident interval, the same for each forecast.
This defines symmetric thresholds as required. Equations (4) and
(5) prove (2), since the additive gain $`10^{-5}`$ is at least
$`0.0000148e`$ by the upper bound $`e\le0.673012`$.

## Bounding the continuous maximum

Group the summands of (3) by the four binary choices of factors.
Let $`A`$ multiply $`\prod_i p_i^\alpha`$, $`B`$ multiply
$`\prod_i(1-p_i)^\alpha`$, and $`C_i`$ multiply
$`p_i^\alpha\prod_{j\ne i}(1-p_j)^\alpha`$, with $`i`$ now ranging
over the four positions. The coefficients include the density inner
products. When both labels are mixed, meaning in $`\{1,2\}`$, the
inner product for thresholds $`b,b'`$ is
```math
\frac{39}{64}+\frac{25}{64}\frac1{\max(b,b')}.
```
When both are $`3`$, replace $`b,b'`$ by $`1-b,1-b'`$. For a mixed label
at threshold $`b`$ and label $`3`$ at $`b'`$ it is
```math
\frac{39}{64}+\frac{25}{64}\frac{(b-b')_+}{b(1-b')}.
```
These formulas follow by counting the intersection of the respective
signal intervals. With no signal all factors are one.

Use a probability vector $`\lambda`$ on the six summands, with mass $`t`$
on the all-$`p`$ summand and remaining masses $`(1-t)m_j`$ for $`0\le j\le4`$,
where $`m`$ is a probability vector. Write $`b_0=B`$ and $`b_i=C_i`$ for
$`1\le i\le4`$. Set $`u_i=t+(1-t)m_i`$. The log-sum variational formula gives
```math
\log N=\max_{t,m}\Phi(t,m),\qquad
 \Phi=h(t)+(1-t)H(m)+t\log A+(1-t)\sum_{j=0}^4m_j\log b_j
       -\frac5{17}\sum_{i=1}^4 h(u_i).
```
Indeed for fixed interior $`p`$, maximizing entropy plus the expected
log summand over $`\lambda`$ gives the log of their sum. For fixed
$`\lambda`$, the maximizing $`p_i`$ is $`u_i`$, using limits at the
boundary. Taking both suprema gives the identity by continuity.

For positive trial $`m^*`$ and $`0<t^*<1`$, define
$`u_i^*=t^*+(1-t^*)m_i^*`$. Write $`d`$ for binary relative entropy and
$`D`$ for relative entropy. We have
```math
\sum_{i=1}^4 d(u_i\|u_i^*)
 \le 4d(t\|t^*) + 2(1-t)D(m\|m^*).\qquad\text{(6)}
```
For each $`i`$, observe whether the first summand occurs, and if it
does not, whether the remaining label is $`i`$. Taking the logical
OR of the two events and using data processing gives the bound
$`d(t\|t^*)+(1-t)d(m_i\|m_i^*)`$ for that $`i`$.

To finish (6), $`\sum_{i=1}^4 d(m_i\|m_i^*)\le2D(m\|m^*)`$ follows
from the tangent inequality for the concave function
$`2H(m)-\sum_{i=1}^4h(m_i)`$. For concavity it suffices to show
$`2H(m)-\sum_{i=0}^4h(m_i)`$ concave and add back $`h(m_0)`$.
The Hessian test in the interior, for $`\sum_j v_j=0`$, is
```math
\sum_{j=0}^4\frac{v_j^2}{1-m_j}\le\sum_{j=0}^4\frac{v_j^2}{m_j}.
```
This is immediate if every $`m_j\le1/2`$. If $`m_k>1/2`$, each $`j\ne k`$
satisfies $`(1-2m_j)/(1-m_j)\ge(2m_k-1)/m_k`$. Cauchy-Schwarz gives
$`\sum_{j\ne k}v_j^2/m_j\ge v_k^2/(1-m_k)`$, proving the test.
The tangent inequality extends to boundary values of $`m`$ by continuity.

Let $`r=t^*/(1-t^*)`$ and set
```math
\begin{aligned}
 L_A&=17\log A+5\sum_{i=1}^4\log\frac{r+m_i^*}{r},\\
 L_B&=5\sum_{i=1}^4\log(1-m_i^*)+
 \max\left\{17\log\frac B{m_0^*},
 \max_{1\le i\le4}\left(17\log\frac{C_i}{m_i^*}
                     +5\log\frac{r+m_i^*}{1-m_i^*}\right)\right\}.
 \end{aligned}
```
Then
```math
17\Phi(t,m)\le tL_A+(1-t)L_B-3h(t).\qquad\text{(7)}
```
To check this, write $`-h(u_i)`$ as
$`u_i\log u_i^*+(1-u_i)\log(1-u_i^*)+d(u_i\|u_i^*)`$.
Use (6), expand $`d(t\|t^*)`$, and use
$`17H(m)+10D(m\|m^*)\le-17\sum_jm_j\log m_j^*`$.
Bounding the resulting average over $`m`$ by its largest summand
gives (7).

The right side of (7) is convex in $`t`$. Any trial $`r,m^*`$ can therefore
certify an entire interval of $`t`$ by testing its two endpoints against
the right side of (5). The checker starts with $`[0,1]`$ and bisects
when needed, choosing fresh trials on the two closed halves.

## Exact arithmetic

The grids, knots, entropy ranges and coefficients are stored in units
of $`10^{-8}`$. The checker evaluates the inequalities with integer bounds
in units of $`2^{-40}`$ and signed 128-bit intermediates. The logarithm
on $`[1,2]`$ is bounded by setting $`v=(x-1)/(x+1)`$ and using
```math
0\le\log x-2\sum_{j=0}^{15}\frac{v^{2j+1}}{2j+1}
 \le\frac{2(1/3)^{33}}{33(1-1/9)}<2^{-40}.
```
Powers of two reduce other positive inputs to this interval. For
frequent calls the checker tabulates logarithm intervals at
$`1+j/2048`$ and uses
$`u-u^2/2\le\log(1+u)\le u-u^2/2+u^3/3`$ for the residual factor
$`1+u`$ with $`0\le u<1/2048`$.

Rounding the six coefficients upward preserves an upper bound on $`N`$.
The computed trial vectors in (7) are positive rational probability
vectors, and the trial odds are positive rationals. Floating-point
operations propose weights, signal thresholds and trial vectors. All
inequalities are checked for the proposed rational values, so the
verification needs no assumption on the accuracy of those proposals
or the optimization used to find the coefficient lists.

The routine “same” first multiplies two weights in units $`2^{-40}`$.
Writing $`S=2^{40}`$, their integer product is at most $`4S^2`$. Scaling
it by $`S`$ and dividing upward by an integer threshold at least one
gives at most $`4S^3`$. Thus even the numerator
$`39\cdot 4S^2+25\cdot4S^3`$ fits below $`2^{127}`$. Other products of
fixed-point interval endpoints use inputs of magnitude below $`2^{60}`$.
For the table logarithms the normalized word is
$`(2048+j)2^{52}(1+u)`$, so shifting the low 52 bits right by 12
and dividing by $`2048+j`$ gives $`\lfloor Su\rfloor`$. The upper
bound adds a unit for the linear part and rounds the cubic remainder
up using $`u\le 1/2048`$. The trials in (7) are ratios of integers to
$`S`$, with positive residual mass for $`m_0^*`$, even after rounding.
The limit of 20 bisections is only a failure condition. Every
successful leaf certifies both endpoints.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

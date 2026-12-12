# Large upper sets near the abundance infimum

[Back to the collection overview](../README.md)


Let $`c`$ be the [infimum of abundances](nonattainment.md).
Suppose $`c<1/2`$. We prove a necessary condition that concerns families
of abundance very close to $`c`$, and a quantitative gap to the infimum.
All logarithms are natural.

**Theorem.** There exist $`\delta>0`$ and $`C>0`$ depending only on $`c`$
such that the following holds. Let $`\mathcal F`$ be a
[family in the model](../README.md#the-conjecture) of $`m`$ rows with
abundance $`a\le c+\delta`$. Put $`L=\log m`$ and let $`X`$ be a uniform
row with membership probabilities $`p_i`$. Put $`V=\{i:p_i\ge c-\delta\}`$.
For every probability vector $`w`$ on $`V`$,
```math
-\log\Pr\left(\sum_i w_i X_i\ge1/2+\delta\right)
 \le C\big(1+(a-c)L\big).\qquad\text{(1)}
```
There is an increasing probability law on $`\mathcal F`$ of entropy
at least $`L-C(1+(a-c)L)`$ under which **every** point of $`V`$ occurs
with probability at least $`1/2+\delta`$.

Along any sequence with $`a\to c`$, each upper set in (1) therefore has
$`m^{1-o(1)}`$ rows, uniformly in the weights. For a regular sequence
all points are included. In addition we will obtain
```math
a-c=\Omega_c\!\left(\frac{\log\log m}{\log m}\right) \qquad(m\to\infty)
\qquad\text{(2)}
```
for all families under the assumption $`c<1/2`$. This strengthens the
[inverse-logarithmic bound](nonattainment.md). Neither conclusion
decides Frankl's union-closed sets conjecture.

## A one-coordinate estimate

Put $`q=1-c`$ and $`\phi=(1+\sqrt5)/2`$. By
[Saw22](../references.md) we have $`1/2<q\le1/\phi`$. Write $`h`$ for
binary entropy. Let $`Z`$ have any law on $`[0,1]`$ of mean $`q`$ and take
independent copies $`Z_1,\ldots,Z_t`$. For each integer $`t\ge2`$,
```math
\mathbb E h(Z_1\cdots Z_t)-\mathbb E h(Z)+\log2-h(q^t)>0 .\qquad\text{(3)}
```
For each fixed $`t`$ the lower bound is uniform over such laws and
remains strictly positive near this mean. Indeed the space of laws
on the compact interval is weakly compact and the expression is
continuous, including the product expectation. We prove (3) next.

Put $`e=\mathbb E h(Z)`$, $`a_j=\mathbb E Z^j`$ and
$`\Delta_b=h(bq)-\mathbb E h(bZ)`$ for $`0\le b\le1`$.
Expansion of $`h(x)=-x\log x+x-\sum_{j\ge2}x^j/(j(j-1))`$ gives
```math
\begin{aligned}
 \mathbb E h(Z_1\cdots Z_t)-tq^{t-1}e
 &=-(t-1)q^t+\sum_{j\ge2}\frac{t q^{t-1}a_j-a_j^t}{j(j-1)},\\
 b\Delta_1-\Delta_b
 &=\sum_{j\ge2}\frac{(b-b^j)(a_j-q^j)}{j(j-1)} .
 \end{aligned}\qquad\text{(4)}
```
We have $`q^j\le a_j\le q`$. The concave numerator
$`tq^{t-1}a-a^t`$ in the first line lies above its chord from
$`a=q^j`$ to $`a=q`$. That chord has slope
$`\sum_{\ell=1}^{t-1}q^{t-1-\ell}(q^\ell-q^{j\ell})`$.
Using the second line in (4) therefore gives
```math
\mathbb E h(Z_1\cdots Z_t)-e
 \ge h(q^t)-h(q)+(1-q^{t-1})\Delta_1
      -\sum_{\ell=1}^{t-1}q^{t-1-\ell}\Delta_{q^\ell}.\qquad\text{(5)}
```

Write $`d(x\Vert y)`$ for Bernoulli relative entropy, so
$`\Delta_b=\mathbb E d(bZ\Vert bq)`$. We claim
```math
\Delta_{q^\ell}\le q^{\ell-1}\Delta_q,\qquad
 \Delta_q\le R(q)\Delta_1,\qquad
 R(q)=\frac{\log(1/(1-q^2))}{\log(1/(1-q))}\le\tfrac12 .
```
The first inequality is convexity of relative entropy, mixing both
laws with a common atom at zero. For the second, the ratio
$`d(qx\Vert q^2)/d(x\Vert q)`$ decreases in $`x`$.
Both functions vanish to first order at $`q`$ and the ratio of second
derivatives is $`q(1-x)/(1-qx)`$, decreasing. Integrating from $`q`$ gives
the ratio of first derivatives as a weighted average of this decreasing
function over the interval from $`q`$ to $`x`$, with the positive second
derivative of the denominator as weight. This average decreases in $`x`$
on both sides, with common limit at $`q`$. Repeat for the functions
themselves, using the absolute value of the denominator's derivative as
weight. The maximum ratio is thus $`R(q)`$ at zero.
The last bound follows from $`q+q^2\le1`$.

For $`t\ge3`$ the coefficient
$`1-q^{t-1}-(t-1)q^{t-2}/2`$ is nonnegative. At three this is
$`1-q^2-q\ge0`$ and both subtracted terms decrease thereafter, since
$`q\,t/(t-1)<1`$. Thus (5) gives (3) with margin $`\log2-h(q)`$.
For $`t=2`$ and $`q\le13/25`$ use $`R(q)\le12/25\le1-q`$ in (5).
Indeed $`R`$ increases with $`q`$ since the ratio of derivatives of its
logarithms is $`2q/(1+q)`$, increasing, and
$`(1-(13/25)^2)^{25}\ge(12/25)^{12}`$.

It remains to treat $`t=2`$ and $`13/25\le q\le1/\phi`$. Put
$`D=2-\phi`$ and $`B(q)=2q h(q)-h(q^2)`$. The first line in (4), using
monotonicity of the numerator for $`a\le q`$, and
[CL22](../references.md), Corollary 3.2, give
```math
\mathbb E h(Z_1Z_2)-e\ge
 \max\{(2q-1)e-B(q),(\phi q-1)e\}.
```
The slopes have opposite weak signs. At the crossing
$`e=B(q)/(D q)`$ the maximum takes its minimum value
```math
h(q^2)-h(q)-(2q-1)\frac{f(q)}{D q},\qquad
 f(q)=h(q^2)-\phi q h(q).
```
On $`[1/2,1/\phi]`$ we have $`f(q)\le f(1/2)<0.002`$. Indeed
```math
f'''(q)=\frac{\phi(2-q)(1+q)^2-4(1+q^2)}
                {q(1-q)^2(1+q)^2}>0,
```
as the numerator is concave and positive at both endpoints.
Also $`f''(1/2)=2\log3-16/3+2\phi>0`$ and $`f'(1/\phi)=0`$, so $`f`$
decreases. The bound
$`f(1/2)=(2-\phi/2)\log2-(3/4)\log3<0.002`$ follows from
$`\phi>1.618`$, $`\log2<0.69315`$ and $`\log3>1.09861`$.
The logarithm bounds follow by summing
$`2\sum_{j=0}^9 x^{2j+1}/(2j+1)`$ for $`x=1/3,1/2`$, with remainder
at most $`2x^{21}/(21(1-x^2))`$. Now $`Dq>0.19`$ while
$`\log2-h(q)\ge2(q-1/2)^2\ge0.02(2q-1)`$ on this remaining range.
The margin exceeds the loss, completing (3).

## Sampling exact patterns

For now suppose $`\varnothing\in\mathcal F`$. Fix a probability vector
$`w`$ supported on points with $`|p_i-c|\le2\delta`$.
Put $`W=\sum_i w_i X_i`$, $`s=1/2+\delta`$ and
$`K=-\log\Pr(W\ge s)`$. Since the top row occurs, $`K\le L`$.
We first choose constants depending only on $`c`$. Take an integer
$`T\ge3`$ large enough that
```math
\log2-h(q^T)>h(c).
```
For $`2\le t\le T`$ put $`b_t=\log((1-q^t)/q^t)>0`$. Thus
```math
b_t(1-q^t)-\log((1+e^{b_t})/2)=\log2-h(q^t).
```
By (3), compactness and finiteness of $`T`$, we may choose small
$`\delta,\gamma>0`$, with $`c+2\delta<1/2`$, so that for every law of
$`Z`$ on $`[0,1]`$ with mean $`v`$ satisfying $`|v-q|\le2\delta`$ we have
```math
\mathbb E h(Z_1\cdots Z_t)-\mathbb E h(Z)
   + b_t(1-v^t)-\log(1+(e^{b_t}-1)s)\ge 2\gamma
 \quad (2\le t\lt T).
```
At $`t=T`$ require instead
```math
b_T(1-v^T)-\log(1+(e^{b_T}-1)s)\ge h(v)+2\gamma .
```

Take $`k=\lfloor K/(1+b_T)\rfloor`$. It suffices to treat $`k`$ above
a fixed constant, since otherwise (1) follows by increasing $`C`$.
Draw an ordered list $`S`$ of $`k`$ points independently with law $`w`$,
allowing repetitions. For fixed $`S`$ write $`P_S`$ for the law of the
pattern $`X_S`$ and $`Q_{S,t}`$ for the law of the coordinatewise OR
of $`t`$ independent such patterns. Each nonempty subfamily
```math
\mathcal F_{S,z}=\{X\in\mathcal F:X_S=z\}
```
is union-closed. Unions of rows of specified patterns belong to the
subfamily of the output pattern. In particular $`Q_{S,t}`$ is supported
on the support of $`P_S`$.

Relative to $`L`$, the logarithmic size deficit of $`\mathcal F_{S,z}`$
is $`-\log P_S(z)`$. Let $`D_1=\mathbb E_S H(P_S)\le k\log2`$.
Writing $`|u|`$ for the number of ones in a pattern, we claim
```math
\begin{aligned}
 D_t&:=\mathbb E_{S,\,u\sim Q_{S,t}}[-\log P_S(u)]
                  \ge D_1+\gamma k && (2\le t\lt T),\\
 D_T^*&:=\mathbb E_{S,\,u\sim Q_{S,T}}
       [-\log P_S(\{z:|z|\ge|u|\})]\ge D_1+\gamma k .
 \end{aligned}\qquad\text{(6)}
```
The last bound remains useful for arbitrarily many additional inputs
because their union preserves the lower bound on the number of ones.

Indeed for $`b=b_t`$,
```math
\mathbb E_S\mathbb E_{z\sim P_S}e^{b|z|}
 =\mathbb E\big[(1+(e^b-1)W)^k\big]
 \le (1+(e^b-1)s)^k+e^{bk-K}
 \le 2(1+(e^b-1)s)^k .
```
The equality conditions on the row before sampling the list.
Tilting $`P_S`$ by $`e^{b|z|}`$, nonnegativity of relative entropy and
Jensen's inequality give
```math
\mathbb E_S D_{\rm KL}(Q_{S,t}\Vert P_S)
 \ge b_t\mathbb E|u|-k\log(1+(e^{b_t}-1)s)-\log2.\qquad\text{(7)}
```
The same right side bounds $`D_T^*`$ from below for $`t=T`$, by the
exponential Markov inequality.

For a position of the fixed list with marginal absence probability
$`v`$, take $`Z`$ to be its conditional absence probability given preceding
positions of a single input. It has mean $`v`$. That position contributes
$`1-v^t`$ to the expectation of $`|u|`$. By conditioning on the histories
of all $`t`$ inputs in the chain rule for the output, its contribution
to $`H(Q_{S,t})-H(P_S)`$ is at least
$`\mathbb E h(Z_1\cdots Z_t)-\mathbb E h(Z)`$. Thus (7) and our choice
of constants give $`D_t\ge D_1+2\gamma k-\log2`$, since $`D_t`$ is the
sum of the mean output entropy and the relative entropy in (7).
For $`D_T^*`$ use instead the bound $`H(P_S)\le\sum h(v)`$ over positions.
Taking $`k\ge(\log2)/\gamma`$ proves (6).

## Unions of products

We adapt the [product construction](nonattainment.md#a-construction-with-union-closed-subfamilies).
Choose a constant $`0<\eta<1`$ so small that
```math
\eta\le\gamma/4,\qquad
 (1-\eta)^T(\log2+\gamma)>\log2+\gamma/2 .
```
Take a rational $`\rho`$ between $`\eta k/(2L)`$ and $`\eta k/L`$. For
each fixed list $`S`$, the symbols are a special symbol for the family
$`\{\varnothing\}`$ with probability $`\rho`$, and the ordinary patterns
$`z`$ of positive probability for the families $`\mathcal F_{S,z}`$ with
probabilities $`(1-\rho)P_S(z)`$. Their mean single-symbol deficit
averaged over the lists is
```math
(1-\rho)D_1+\rho L\le D_1+\gamma k/4 .
```
For $`t`$ independent symbols of one list with $`2\le t<T`$, use on the
event that all are ordinary the deficit bound $`-\log P_S(u)`$ for the
output pattern. For $`t\ge T`$ use the first $`T`$ symbols when ordinary
and the deficit from the second line of (6). All other deficits are
nonnegative. Averaged over the lists each lower bound is at least
$`(1-\rho)^T(D_1+\gamma k)>D_1+\gamma k/2`$.

Approximate the list probabilities by rational proportions preserving
these finitely many strict inequalities. For each list use all words
of a common length $`l`$ with integral symbol counts in the proportions
above. Choose $`l`$ large enough that the strict inequalities persist
for sampling without replacement. This is possible since every lower
bound uses at most $`T`$ positions and parameters other than $`l`$ are
now fixed. Index copies of the ground set by a list and a word of its
type, with multiplicities proportional to the rational list law times
the uniform law on its words. Repeat the resulting integral multiset
$`M`$ times.

For each position in $`[l]`$ take the product of its indicated subfamilies
over the copies. Close the union of the $`l`$ products under unions.
Every single product has the same cardinality by symmetry. Each union
involving at least two distinct products ranges over exponentially
fewer rows as $`M\to\infty`$ by the logarithmic deficits above. Multiple
rows from the same product can be combined first. As in the linked
construction, overlaps are negligible too. Uniform counting therefore
differs by $`o(1)`$ in total variation from the uniform mixture over the
$`l`$ single products. In each copy the fixed symbol counts give every
point $`i`$ frequency $`(1-\rho)p_i`$ in the mixture by total probability
over the patterns. The resulting family has nonempty union, so
```math
c\le (1-\rho)a,\qquad
 (a-c)L\ge c\eta k/2 .
```
The definition of $`k`$ now gives (1).

If the empty row is missing, adjoin it. This decreases the abundance,
changes each original $`p_i`$ by at most $`1/(m+1)`$ and cannot increase
the upper-tail probability. For large $`m`$ every point of $`V`$ still
satisfies $`|p_i-c|\le2\delta`$ for the enlarged family. Replacing $`L`$
by $`\log(m+1)\le 2L`$ and adjusting $`C`$ also for bounded $`m`$ proves
(1) in general.

## Consequences

The upper sets in (1) support increasing laws uniform on those sets.
There are only finitely many different laws so obtained for each
family. Their convex hull consists of increasing probabilities with
the same entropy lower bound by concavity. For every probability
vector on $`V`$ some such law gives weighted mean frequency at least
$`1/2+\delta`$. Finite minimax gives one law for which every point
of $`V`$ has frequency at least that large.

Finally suppose $`\varnothing\in\mathcal F`$ and set $`\epsilon=a-c`$.
For $`\epsilon`$ sufficiently small use the
[concentration estimate](nonattainment.md#a-concentration-condition)
with a fixed upper bound $`c+\delta<1/2`$. It supplies a probability
vector $`u`$ on all points such that $`Y=\sum_i u_i X_i`$ satisfies
```math
0\le a-\mathbb E Y\le\epsilon,\qquad
 \mathrm{Var}(Y)=O_c(\epsilon).
```
The mass of $`u`$ outside $`V`$ is at most $`\epsilon/\delta`$. Renormalizing
its restriction to $`V`$ gives a vector $`w`$ whose weighted average differs
pointwise from $`Y`$ by at most $`\epsilon/\delta`$. Hence the probability
in (1) is $`O_c(\epsilon)`$ by Chebyshev's inequality. Thus
$`\log(1/\epsilon)\le C(1+\epsilon L)+O_c(1)`$. Either
$`\epsilon\ge L^{-1/2}`$ or $`\log(1/\epsilon)\ge(\log L)/2`$.
Both imply (2). For families missing the empty row, adjoining it
again suffices.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

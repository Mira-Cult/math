# A third frequent column below one half

[Back to the collection overview](../README.md)


Let $`c`$ be the [abundance infimum](nonattainment.md) and put
$`r=\min(c,.411)`$. The [frequency bound](../paper/paper.pdf) gives
$`r\ge.4010002`$.

**Theorem.** In any [family](../README.md#the-conjecture) of
abundance below $`1/2`$, at least three distinct incidence columns have
frequency strictly above $`r`$.

The proof uses the [universal law](random-families.md) $`\beta`$ on
integers $`t\ge2`$, where $`\mathbb E_\beta t\le1/c\le5/2`$.
It also uses the [sharp entropy difference at a coordinate](#the-entropy-difference-at-a-coordinate)
and a [finite rational check](../code/verify-third.py).
It leaves Frankl's union-closed sets conjecture open.

## Testing projections

Retain just one point per distinct incidence column, preserving the
row count and all the retained frequencies. By the
[two-column result](random-families.md#two-frequent-columns), there are
two points with frequency above $`c`$. Suppose all remaining points
have frequency at most $`r`$. For a uniform row, let $`P`$ be the joint
law on the two distinguished points, written in order $`00,10,01,11`$ as
```math
P=(a,b,f,d),\qquad .4\lt b+d,f+d<.5 .
```
Thus $`a>d>0`$ by the frequency bounds and the presence of the full row.
Write $`P_t`$ for the coordinatewise OR of $`t`$ independent samples
from $`P`$, and $`\overline P=\mathbb E_\beta P_t`$. Put
```math
G(y)=\mathbb E_\beta y^t,\qquad K(y)=y-G(y).
```
All logarithms are natural.

Each pattern $`z`$ in the support of $`P`$ defines a nonempty
union-closed family of size $`mP_z`$, by taking rows with this pattern
and deleting both distinguished points. Here $`m`$ is the original
number of rows. Unions from any such families lie in the family
prescribed by the OR of their patterns. Thus if patterns are chosen
with law $`Q`$ on this support, the universal law implies
```math
\sum_z (Q_z-\overline Q_z)\log P_z\le0                     \tag{1}
```
whenever all mean frequencies in these random families are at most
$`c`$. The notation $`\overline Q`$ uses the same operation as for $`P`$.
Use a dummy point of frequency zero if the remaining ground is empty.
In particular (1) holds with $`Q=P`$. Zero-probability states can
always be omitted since the support is closed under OR.

In fact
```math
d>\max(b,f).                                              \tag{2}
```
To prove this, the left side of (1) at $`P`$ is
```math
K(a)\log(a/d)+[K(a+b)-K(a)]\log(b/d)
                  +[K(a+f)-K(a)]\log(f/d).                 \tag{3}
```
For $`q=a+b\le.6`$, put $`u_t=(q^t-a^t)/b`$ if $`b>0`$. The derivatives
$`t x^{t-1}`$ decrease with $`t\ge2`$ on $`[0,.6]`$, so $`u_t\le u_2=q+a`$.
Also $`u_t-u_{t+1}\le1/3`$, by bounding the derivative of $`x^t(1-x)`$
by its maximum $`((t-1)/(t+1))^{t-1}`$. This maximum decreases since
$`(1+2/k)^k`$ increases by its binomial expansion. Consequently
```math
b(1-q-a)\le K(q)-K(a)\le b(1-q-a+1/6)\le b(b+1/6).
```
The same bounds hold with $`f`$ in place of $`b`$.

If $`b\ge d`$, then $`b>.2`$, so $`q+a=2q-b<1`$ and the second term
in (3) is nonnegative. We may assume $`f<d`$ since otherwise (3) is
strictly positive. Now $`d<.25`$ and $`d-f\le b-f\le a-d`$ since
$`b+d<.5`$. The last term in (3) is at least
$`-(f+1/6)(d-f)`$ by $`\log(d/f)\le(d-f)/f`$, also valid by continuity
at $`f=0`$. The first term is at least $`(1-a)(a-d)`$, which more than
pays for this since $`a<d+.2<.45`$ and $`f<.25`$. This contradicts (1).
Interchanging $`b,f`$ proves (2). In particular $`a>.25`$, $`b,f<.25`$
and $`d>.2`$.

## Reversing the change of pattern

Set
```math
D=(P_2)_{11}-d=d(1-d)+2bf,\qquad
 Q=P+\frac dD(P-P_2).
```
This is a probability law with $`Q_{11}=0`$ supported on the support
of $`P`$. Indeed $`d/D\le1/(1-d)`$, and
$`Q_{10}=b[1+(d/D)(1-2a-b)]\ge0`$ since $`2a+b\le1.2`$ and $`d<.5`$.
Similarly $`Q_{01}\ge0`$. Also $`Q_z\le2P_z`$ since $`a>d`$ and
$`1-2a-b\le 1-d`$, with the analogous bound for $`f`$.

Write $`x=Q_{00}`$ and let $`y`$ be either $`Q_{10}`$ or $`Q_{01}`$. We
claim
```math
K(x+y)\le K(x).                                           \tag{4}
```
First $`x-Q_{10}\ge a-b+.4d>.1`$, since
```math
x-Q_{10}
 =a-b+\frac dD[2a(1-a)-(a+b)(1-a-b)],
```
$`D=(a+b)(1-a-b)+(a+f)(1-a-f)-a(1-a)\le .5-a(1-a)`$, and
$`a(1-a)\ge .1875`$ as $`.25<a\le.6`$. Here $`a-b+.4d>a-.6b>.1`$ by (2).
The same argument applies to $`Q_{01}`$. Thus $`2x+y>1.1`$.

For $`y>0`$ put $`v_t=((x+y)^t-x^t)/y`$. It suffices for (4) to show
$`\mathbb E_\beta v_t\ge1`$. If $`2x+y\ge1.125`$, then
$`v_2-v_3=(2x+y)-[3(2x+y)^2+y^2]/4\le1/4`$ and $`v_t-v_{t+1}\le1/4`$
for $`t\ge3`$ by the derivative bound above. This proves (4) in this
case.

If $`2x+y<1.125`$, the difference of $`x`$ and the other one of
$`Q_{10},Q_{01}`$ is below $`.125`$. The bound $`a-b+.4d\ge a-.6b`$
and its counterpart give $`a<.275`$. Thus $`b,f\ge.5-a>.225`$,
$`d>.225`$, and $`d/D>.225/.3125=.72`$. The formula for $`Q_{10}`$
and its counterpart give $`y>.225(1+.72\cdot .2)>.255`$.
Now $`v_t`$ is a polynomial with nonnegative coefficients in $`2x+y`$
and $`y`$, by expanding the difference of powers about their midpoint.
At $`2x+y=1.1,\ y=.255`$ the values for $`t=3,4,5,6,7`$ exceed
$`.92,.701,.506,.35,.24`$ respectively. Hence
$`v_t\ge1.1-.2(t-2)`$ for all $`t\ge2`$, with the bound automatic
for $`t\ge8`$. This proves (4), including the trivial $`y=0`$ case.

The expression in (1) now equals (3) with $`K`$ evaluated at the
corresponding masses of $`Q`$, keeping $`P`$ in the logarithms. It is
strictly positive by (2), (4) and $`0<x<1`$. Hence some remaining
point has conditional frequencies $`z_s`$ at the four patterns $`s`$
satisfying, in vector notation,
```math
Q\cdot z>c,\qquad .2\lt p=P\cdot z\le r,\qquad P_2\cdot z\lt p. \tag{5}
```
Here $`p>.2`$ uses $`Q_s\le2P_s`$. Values on null patterns are immaterial.

## Controlling the average OR law

To make use of the last inequality in (5), define
```math
\tau=\frac{K(a)}{a(1-a)},\qquad Y=P+\tau(P_2-P).
```
We claim that $`Y`$ is a probability vector and
```math
D_{\rm KL}(\overline P\Vert Y)<.0235(b+f).                     \tag{6}
```
For $`0<v<1`$,
```math
\frac{K(v)}{v(1-v)}
 =1+\mathbb E_\beta\sum_{j=1}^{t-2}v^j\le1+v/2 .
```
Thus $`Y_{00}=\overline P_{00}`$, and for $`q=a+b`$,
```math
e_b=Y_{10}-\overline P_{10}
 =q(1-q)\mathbb E_\beta\sum_{j=1}^{t-2}(q^j-a^j)\ge0 .
```
Define $`e_f`$ analogously. If $`a+q\le1`$, then
$`q^j-a^j\le b`$ for all $`j\ge1`$ by the secant bound above, so
$`e_b\le .125b`$. Also
$`Y_{10}=b[1-\tau(1-a-q)]\ge.7b`$
since $`(1+a/2)(.5-a)\le.282`$ when $`.25\le a\le.5`$.
If $`a+q>1`$, then $`b<.2`$ and $`q^j-a^j\le1.2b`$ by the same secant
bound. Hence $`e_b\le.15b`$ and $`Y_{10}\ge b`$.
The same estimates hold for $`e_f,Y_{01}`$. Finally
$`Y_{11}=d+\tau D\ge 2d-d^2+2bf>.44`$. Indeed if $`d<.4`$,
then $`b,f>.4-d`$ and $`2d-d^2+2(.4-d)^2>.44`$ for $`d>.2`$.
For $`d\ge.4`$ this bound is immediate.
Also $`\overline P_{11}=Y_{11}+e_b+e_f`$.

Use the second derivative $`1/(1+v)`$ of $`(1+v)\log(1+v)`$.
The linear terms cancel in the divergence, and
$`(e_b+e_f)^2\le2(e_b^2+e_f^2)`$. Thus the divergence is at most
```math
\frac{e_b^2}{2(Y_{10}-e_b)}+\frac{e_b^2}{Y_{11}}
 +\frac{e_f^2}{2(Y_{01}-e_f)}+\frac{e_f^2}{Y_{11}} .
```
The first two terms together are at most
```math
b\max\left\{.125^2\left(\frac1{2(.7-.125)}+\frac{.25}{.44}\right),
              .15^2\left(\frac1{2(1-.15)}+\frac{.2}{.44}\right)\right\}
 \le .02347 b
```
since $`b<.25`$ in the first case and $`b<.2`$ in the second case.
Apply the same estimate for $`f`$ to prove (6), using that $`b+f>0`$ by
the distinctness of the two columns.

## The entropy difference at a coordinate

Write $`h`$ for binary entropy in natural units. If $`Z_1,\ldots,Z_t`$
are independent copies of $`Z\in[0,1]`$ with mean $`q`$ and $`t\ge2`$ is
an integer, then
```math
\mathbb E h(Z_1\cdots Z_t)-\mathbb E h(Z)
 \ \ge\ \min\{0,h(q^t)-h(q)\}. \tag{*}
```
Both alternatives are sharp by taking $`Z`$ supported on $`\{0,1\}`$
or taking $`Z`$ constant.

The cases $`\mathbb E h(Z)=0`$ are immediate. Otherwise put
$`B(u)=h(u)/u`$ and choose $`z\in[q,1)`$ with
$`B(z)=\mathbb E h(Z)/q`$. This is possible by concavity of $`h`$
and $`u^2 B'(u)=\log(1-u)`$. The tilted Jensen estimate of
[YZ26](../references.md), Lemma 3.4, as iterated in the
[sparse-law proof](sparse-laws.md#higher-variance), gives
```math
\mathbb E h(Z_1\cdots Z_t)\ge q^t B(z^t).
```
That argument applies to every $`q\in(0,1)`$ and integer $`t\ge2`$,
using $`A(s)=B(e^{-s})`$ there.

Let $`r`$ solve $`r+r^t=1`$. The ratio $`B(u^t)/B(u)`$ increases for
$`r\le u<1`$. Indeed the logarithmic derivative has the sign of
$`D(u)-D(u^t)`$, where $`D(v)=\log v\log(1-v)/h(v)`$, as in
[Ho26](../references.md), §2, (7)–(8). The reciprocal
$`1/D(v)=\int_0^1(v^x+(1-v)^x)\,dx`$ is symmetric and concave,
and $`1-u\le u^t\le u`$. Thus for $`q\ge r`$,
$`q^{t-1}B(z^t)/B(z)\ge q^{t-1}B(q^t)/B(q)=h(q^t)/h(q)\ge1`$.

For $`q\le r`$ fix $`z`$ and put
```math
F(v)=B(v)-B(z)+v^{t-1}[B(z^t)-B(v^t)] .
```
For $`0<v\le\min(r,z)`$,
```math
v^2 F'(v)\le\log(1-v)-t\log(1-v^t)\le0 .
```
The first inequality uses that $`B`$ decreases. For the second,
$`[-\log(1-v^t)]/[-\log(1-v)]`$ increases, since the ratio of the
derivatives is $`t v^{t-1}/(1+v+\cdots+v^{t-1})`$, increasing, and
both functions vanish at zero. At $`r`$ the ratio of the functions is
$`1/t`$. Now $`F(z)=0`$ if $`z\le r`$, and $`F(r)\ge0`$ if $`z\ge r`$ by
the previous case at $`r`$. Thus $`F(q)\ge0`$, which proves (*) by
multiplying by $`q`$.

## Refining by the third point

Now apply (1) to the three-bit law $`P^*`$, with $`Q=P^*`$ there.
This is allowed by the assumption on every remaining frequency.
Put
```math
B_t=\sum_s ((P_t)_s-P_s)\log P_s.
```
The left side of (1) for three bits equals
$`-\mathbb E_\beta B_t`$ plus the mean change of the conditional
cross entropy of the third bit, evaluated with the original
conditional probabilities $`z_s`$. We bound this change from below.

Write $`h`$ for binary entropy in natural units and $`u=1-p`$.
Given all $`t`$ input patterns on the first two bits, the output third
bit has omission probability the product of the corresponding
$`1-z_s`$. Conditioning only on the output pattern gives at least as
much entropy on average. Thus by the
[entropy difference bound](#the-entropy-difference-at-a-coordinate) the conditional
entropy changes by at least
$`\min(0,h(u^t)-h(p))`$.

The rest of the conditional cross entropy is the expected conditional
relative entropy to the original third-bit law. For any $`k>1`$,
exponential tilting by a factor $`k`$ on a one bounds this divergence
from below, after averaging also over $`t`$, by
```math
(\log k)\mathbb E_\beta(1-u^t)
 -\sum_s\overline P_s\log(1+(k-1)z_s).
```
By the relative entropy inequality the sum is at most
$`\log(1+(k-1)Y\cdot z)+D_{\rm KL}(\overline P\Vert Y)`$.
By (5) and (6) this is below $`\log(1+(k-1)p)+.0235(b+f)`$.
Consequently the left side of (1) on three bits is greater than
```math
\mathbb E_\beta[T_t(p,k)-B_t]-.0235(b+f),\qquad
 T_t(p,k)=\min(0,h(u^t)-h(p))+(1-u^t)\log k-\log(1+(k-1)p).
```

The bounds below give
```math
T_t(p,k)-B_t-.0235(b+f)\ge \alpha-\gamma(t-2)
```
with the following choices.

| Range of $`p`$ | $`k`$ | $`\alpha`$ | $`\gamma`$ |
|---|---:|---:|---:|
| $`[.2,.27]`$ | $`9/4`$ | $`.021`$ | $`.029`$ |
| $`[.27,.34]`$ | $`5/2`$ | $`.040`$ | $`.057`$ |
| $`[.34,.405]`$ | $`13/4`$ | $`.0415`$ | $`.0791`$ |
| $`[.405,.408]`$ | $`13/4`$ | $`.0389`$ | $`.0806`$ |
| $`[.408,.410]`$ | $`13/4`$ | $`.0371`$ | $`.0816`$ |
| $`[.410,.411]`$ | $`13/4`$ | $`.0362`$ | $`.0821`$ |

Each row has $`\alpha>\gamma(1/\max(.4,p)-2)`$.
Since $`c\ge\max(.4,p)`$ and $`\mathbb E_\beta t\le1/c`$,
the three-bit expression is positive, contradicting (1) and
proving the theorem.

## Scalar bounds

By (2) we may discard the nonpositive $`00`$ term in $`B_t`$ after
subtracting $`\log d`$ from each logarithm. The term for $`10`$ is
$`[b-(a+b)^t+a^t]\log(d/b)`$, where $`a+b>.5`$ and $`d<.5-b`$.
When the coefficient is positive it is at most
$`b-2^{-t}+(.5-b)^t`$, by monotonicity of the increment. Thus
```math
B_t+.0235(b+f)\le \sup_{0\lt b\le.25}
 \left\{2[b-2^{-t}+(.5-b)^t]\log((.5-b)/b)+.047 b\right\}.
```
The upper bounds used for $`t=2,\ldots,11`$ in order are
```math
.047,\ .124,\ .187,\ .229,\ .254,\ .268,\ .276,\ .280,\ .282,\ .283 .
```
For all $`t`$ the bound $`.284`$ follows by replacing the bracket by $`b`$,
putting $`v=(.5-b)/b`$, and using
$`\log v+.0235\le.284(1+v)`$. Indeed the maximum of $`\log v+.0235-.284v`$ is
$`-\log(.284)-1+.0235<.284`$.

For each row in the table $`T_t(p,k)`$ is at least its smaller endpoint
value. To see this, write it as the minimum of two functions according
to the two terms of the minimum defining it. For the function without
the entropy difference, the derivative has the sign of
$`t(\log k) u^{t-1}(1+(k-1)p)-(k-1)`$. This decreases in $`p`$ in
the indicated ranges, since $`(k-1)u\le1+(k-1)p`$. Where the entropy
difference is negative, $`u^t<p`$ and $`u^t\le.383`$ since
$`\min(1-u,u^2)\le(3-\sqrt5)/2`$. The derivative of the second function is
```math
t u^{t-1}(\log k-h'(u^t))-\log(u/p)-\frac{k-1}{1+(k-1)p}<0 .
```
Indeed $`t u^{t-1}\le2.1`$ since $`u\le.8`$, $`h'(u^t)>.47`$,
$`\log(u/p)>.35`$, and substitution gives the strict bound in each
row. This proves the endpoint reduction, since the negative entropy
difference occurs on a final interval.

The [checker](../code/verify-third.py) verifies the rational and
logarithmic bounds. For the first ten powers substitute $`y=1-4b`$
in the pair bound. Use
```math
\log\frac{1+y}{1-y}\le
 2\left(y+\frac{y^3}3+\frac{y^5}5+\frac{y^7}7+
 \frac{y^9}{9(1-y^2)}\right).
```
After multiplication by $`1-y^2`$, the resulting polynomial lower
bound on the slack has nonnegative coefficients on each of the 32
intervals of length $`1/32`$ under the substitution
$`y=(l+hx)/(1+x)`$, multiplied by $`(1+x)^{\deg}`$, for endpoints
$`l,h`$ and $`x\ge0`$. The endpoint checks for $`T_t`$ use the powers
$`2`$ through $`17`$. For $`t\ge18`$ use $`h(u^t)\ge0`$ and
$`1-u^t\ge1-u^{18}`$, while the required affine lower bound only decreases.
All logarithms in the checker are bounded after power-of-two scaling
to $`[1,2]`$ by the same series through degree 17 and the analogous
geometric remainder bound.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

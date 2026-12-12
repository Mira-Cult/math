# An entropy deficit at the abundance infimum

[Back to the collection overview](../README.md)


Let $`c<1/2`$ be the [abundance infimum](nonattainment.md), assumed
strictly below half. In a [family](../README.md#the-conjecture)
$`\mathcal F`$ of size $`m`$ write $`\pi`$ for the uniform law and $`X_i`$
for the membership bits. Put
```math
L=\log m,\qquad r(V)=\log|\{X_V:X\in\mathcal F\}|.
```
For **any** law $`\sigma`$ on this family let
```math
D=L-H(\sigma),\quad p_i=\mathbb E_\sigma X_i,\quad
 V_y=\{i:p_i>y\},\quad a=\max_i p_i,\quad \tau=(a-c)_+ .
```

**Theorem.** With constants depending only on $`c`$,
```math
\tau L+\sqrt{DL}=\Omega_c(\log L)\qquad(L\to\infty).           \tag{1}
```
In particular if $`a\le c`$ then
```math
L-H(\sigma)=\Omega_c\big((\log L)^2/L\big).
```
The [entropy loss below the infimum](entropy-below-infimum.md)
gives a positive fractional loss if $`a`$ stays strictly below $`c`$.
Here the deficit applies also at $`c`$ itself.

More precisely, take $`d=\tau+\sqrt D`$. For all sufficiently small
$`d>0`$ and every $`0<\eta<c/2`$ we have
```math
\frac D\eta+\int_{c-\eta}^{a}r(V_y)\,dy
       \ \ge\ \Omega_c\big(\log(1/d)\big),                   \tag{2}
```
where the integral is zero if its upper endpoint is smaller.
For example if $`a\le c`$ and $`D\to0`$, then for some constant $`C>0`$
```math
r\big(V_{c-CD/\log(1/D)}\big)
             =\Omega_c\big((\log(1/D))^2/D\big).             \tag{3}
```
Thus when the entropy deficit is of order $`(\log L)^2/L`$, the
logarithm of the number of patterns on the points with frequencies
within $`O_c((\log L)/L)`$ of $`c`$ must already be of order $`L`$.

## Exact projections of a tilted law

We first give a finite inequality. Suppose
```math
\mu(X)\propto\exp\left(-\sum_i\lambda_i X_i\right),
 \qquad \lambda_i\ge0.
```
Write $`q_i=\Pr_\mu(X_i=0)`$ and $`D_\mu=L-H(\mu)`$. Given $`X\sim\mu`$,
mark each absent point independently with probability
$`\alpha_i=1-e^{-\lambda_i}`$ and write $`M`$ for the set of marks.
Given $`M`$ the row is uniform on the members of $`\mathcal F`$
avoiding $`M`$. Indeed the joint law gives every such row weight
proportional to $`\prod_{i\in M}(e^{\lambda_i}-1)`$.
This is the [negative-cylinder representation](entropy-below-infimum.md#negative-cylinders).

Fix a set of coordinates $`S`$. Let $`P_S,P_S^0`$ denote the pattern laws
there under $`\mu,\pi`$ respectively. Let $`D_t(S)`$ be the expected
value of $`-\log P_S^0(Z)`$ when $`Z`$ is the OR of $`t`$ independent
patterns of law $`P_S`$. With the [universal distribution](random-families.md)
$`\beta`$ we claim
```math
\begin{aligned}
 \sum_{t\ge2}\beta_t D_t(S)-H(P_S)
 &\le D_\mu+I_\mu(X;M\mid X_S)
         +(1+1/c)\int_0^1 r(J_u)\,du,\\
 J_u&=\{i\notin S:(1-u)(1-q_i)>c\}.
 \end{aligned}                                              \tag{4}
```

Indeed, choose $`u`$ uniformly on $`[0,1]`$ independently of $`X,M`$.
Take all rows avoiding $`M`$ and agreeing with $`X`$ on $`S\cup J_u`$.
Erase $`S\cup J_u`$ within this fibre, which is injective. This
gives a random nonempty union-closed family $`A`$. The mean frequency
in $`A`$ at any $`i\notin S`$ is
$`(1-q_i)\Pr(i\notin J_u)=\min(1-q_i,c)`$ by conditional uniformity.
At $`i\in S`$ it is zero. In the notation of the universal distribution,
```math
L_1(A)\ge H(\mu)-H(P_S)-I_\mu(X;M\mid X_S)
                                  -\int_0^1r(J_u)\,du .
```
Indeed the mean log size is the entropy of $`X`$ conditional on
$`M,u,X_{S\cup J_u}`$. For $`t\ge2`$ the pre-erasure union lies in
the fibre of $`Z`$. The [nested erasure count](frequent-columns.md#erase-after-conditioning)
gives
```math
L_t(A)\le L-D_t(S)+t\int_0^1r(J_u)\,du.
```
In detail, sort the thresholds $`u_1<\cdots<u_t`$. Given the pre-erasure
union one needs only the pattern on each $`J_{u_j}\setminus J_{u_{j+1}}`$
for $`1\le j<t`$. It comes from the union of the pre-erasure rows in
positions $`j+1,\ldots,t`$, so has at most $`\exp r(J_{u_j})`$
possibilities. Now use $`L_1(A)\le\sum_t\beta_t L_t(A)`$ and
$`\sum_t t\beta_t\le1/c`$ to get (4).

By conditional independence of the marks,
```math
I_\mu(X;M\mid X_S)
 \le\sum_{i\notin S}\big[h(q_i\alpha_i)-q_i h(\alpha_i)\big]
 \le\sum_{i\notin S}\min\{h(q_i),-q_i\log q_i\cdot\lambda_i\}.   \tag{5}
```
Indeed conditional on $`X_S`$ the marks inside $`S`$ are independent of
the row and the remaining marks. Use subadditivity for the remaining
marks and bound each term by the information between a bit and its
own mark. This is at most the bit entropy. For $`0<q<1`$ the
derivative in $`\lambda`$ of
$`h(q(1-e^{-\lambda}))-qh(1-e^{-\lambda})`$ is
$`q e^{-\lambda}\log(1+(1-q)e^\lambda/q)`$, decreasing from
$`-q\log q`$. The endpoint cases follow directly.

## Applying the exact-pattern estimate

Fix constants $`\delta,\gamma,T,b_T`$ from the
[exact-pattern estimate](large-upper-sets.md#sampling-exact-patterns).
Let $`w`$ be any probability vector supported on points with
$`\mu`$-frequencies within $`\delta`$ of $`c`$. Set
```math
K=-\log\Pr_\pi(w\cdot X\ge1/2+\delta),\qquad
 k=\lfloor K/(1+b_T)\rfloor .
```
As in the [two-law argument](equal-readings.md#large-upper-sets-for-laws-of-nearly-full-entropy),
sample a list of $`k`$ independent points of law $`w`$ and write $`S`$
for the set of its distinct points. For $`k`$ above a fixed constant,
```math
\mathbb E_S[D_t(S)-H(P_S)]\ge\gamma k\qquad(t\ge2).           \tag{6}
```
This uses the proof of (14) there, whose gain is $`\gamma`$ times
the list length. The exponential moment is taken under $`\pi`$,
and the independent input patterns have law $`P_S`$ under $`\mu`$.
For $`t\ge T`$ use the bound involving the weight of the OR of the
first $`T`$ patterns. Removing repetitions from the ordered list does
not change the pattern probabilities or entropies on the left.

It follows from (4) and (6) that
```math
K\le C_1\left(1+D_\mu+I_\mu(X;M)
      +\int_0^1 r\big(\{i:(1-u)(1-q_i)>c\}\big)\,du\right).   \tag{7}
```
Here $`I_\mu(X;M\mid X_S)\le I_\mu(X;M)`$ by the chain rule.

## Relaxing the frequency bounds

For the given law $`\sigma`$ and $`\eta>0`$, minimize
```math
\log Z(\lambda)+\sum_i\lambda_i(p_i+\eta),\qquad
 Z(\lambda)=\mathbb E_\pi\exp\Big(-\sum_i\lambda_i X_i\Big)
```
over $`\lambda\ge0`$. Relative entropy of $`\sigma`$ to the tilted
law $`\mu`$ gives the lower bound $`\eta\sum_i\lambda_i-D`$ on this
objective. Thus a minimizer exists with $`\sum_i\lambda_i\le D/\eta`$.
The first-order conditions give $`1-q_i\le p_i+\eta`$, with equality
at positive multipliers. They also give
```math
D_\mu+\eta\sum_i\lambda_i\le D,
```
since $`D(\sigma\Vert\mu)=D-D_\mu-\eta\sum_i\lambda_i`$.

In (7), (5) bounds the information by $`D/\eta`$, and the integral
is at most
```math
\int_0^1 r\big(\{i:(1-u)(p_i+\eta)>c\}\big)\,du
 \le c^{-1}\int_{c-\eta}^{a}r(V_y)\,dy
```
by the substitution $`y=c/(1-u)-\eta`$. It remains to give a
suitable $`w`$ with $`K`$ large.

Uniform frequencies differ from the corresponding $`\sigma`$-
and $`\mu`$-frequencies by at most $`\sqrt{D/2}`$ by Pinsker's inequality.
Thus the uniform abundance is at most $`c+d`$.
By the [concentration estimate](nonattainment.md#a-concentration-condition)
there is a probability vector $`w`$ on points with uniform
frequencies within $`\delta/2`$ of $`c`$ such that
$`\Pr_\pi(w\cdot X\ge1/2+\delta)=O_c(d)`$.
Indeed with the empty row present the original weights give mean
at least $`c`$ and variance $`O_c(d)`$. Their mass on the excluded
points is $`O_c(d)`$, so one can restrict and renormalize and then
use Chebyshev's inequality. If the empty row is missing, adjoin
it for this argument. All uniform frequencies then decrease by at
most $`1/(m+1)`$, which must be at most $`d/c`$ since the enlarged
family still has abundance at least $`c`$. The upper-tail probability
in the original family increases by a factor of at most two.
For small enough $`d`$ these weights use only points with
$`\mu`$-frequencies within $`\delta`$ of $`c`$.

Now $`K\ge\log(1/d)-O_c(1)`$, proving (2). To deduce (1), it
suffices to treat $`\tau L+\sqrt{DL}\le\log L`$. Then
$`d=O((\log L)/\sqrt L)`$, and $`d>0`$ by
[nonattainment](nonattainment.md). Bound the integral by
$`(\eta+\tau)L`$ and choose $`\eta=\sqrt{D/L}`$, taking a limit if
$`D=0`$. Finally (3) follows from (2) by taking
$`\eta=CD/\log(1/D)`$ for sufficiently large $`C`$.

## Multipliers at the infimum

Suppose $`\varnothing\in\mathcal F`$. For the law $`\mu`$ of maximum
entropy subject to all frequencies at most $`c`$, the exact tilted
representation holds with all caps $`c`$. Indeed the empty row gives
coercivity in the dual minimization and the first-order conditions
give complementary slackness. Relative entropy to the resulting
tilted law proves optimality and uniqueness. For any such multipliers
write $`B=\sum_i\lambda_i`$ and let the uniform abundance be
$`c+\varepsilon`$. As $`\varepsilon\downarrow0`$,
```math
D_\mu+I_\mu(X;M)=\Omega_c(\log(1/\varepsilon)),
 \qquad B=\Omega_c(\log(1/\varepsilon)).                     \tag{8}
```
Furthermore, if $`D_\mu\to0`$, then
```math
I_\mu(X;M)=\Omega_c(\log(1/D_\mu)),\qquad
 \sum_i\min(1,\lambda_i)=\Omega_c(\log(1/D_\mu)).              \tag{9}
```

Indeed $`B>0`$ by [nonattainment](nonattainment.md). Take
$`w_i=\lambda_i/B`$, so that all points in its support have
$`\mu`$-frequency exactly $`c`$. For $`Y=w\cdot X`$ we have
```math
\log(\pi/\mu)=B(Y-c)-D_\mu,\qquad
 D_\mu+D(\pi\Vert\mu)=B(\mathbb E_\pi Y-c)\le B\varepsilon .
```
Here $`D(\pi\Vert\mu)`$ denotes relative entropy.
By (5), $`I_\mu(X;M)\le B`$. Also $`B`$ stays bounded away from zero.
Otherwise on taking $`S=\{i\}`$ for any active point in (4) the left
side is at least
```math
c(1-c)\log((1-c)/c)-o(1)>0
```
since $`\pi`$ and $`\mu`$ are then within $`o(1)`$ in total variation,
and the OR frequency is at least $`1-(1-c)^2`$. But the right side
is $`o(1)`$, since there is no erasure cost.

Let $`E=\{Y\ge1/2+\delta\}`$ for the constant of (7). On $`E`$,
$`\log(\pi/\mu)\ge B\delta`$ for all sufficiently small $`\varepsilon`$,
since $`D_\mu\le B\varepsilon`$ and $`\varepsilon<1/2-c`$. Since
$`\log(\pi/\mu)`$ and $`\pi-\mu`$ have the same sign,
```math
B\varepsilon
 \ge\sum_x(\pi(x)-\mu(x))\log(\pi(x)/\mu(x))
 \ge B\delta(1-e^{-B\delta})\pi(E).
```
Thus $`\pi(E)=O_c(\varepsilon)`$, which proves (8) by (7).
For (9), on $`E`$ we have $`\mu/\pi\le e^{-B\delta}`$ bounded away
from one. Since
$`D_\mu=\mathbb E_\pi[f\log f-f+1]`$ for $`f=\mu/\pi`$,
this also gives $`\pi(E)=O_c(D_\mu)`$. Use (7) and (5) once more.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

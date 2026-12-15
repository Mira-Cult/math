# Low conditional entropy via resampled pairs

[Back to the collection overview](../README.md)


This is the companion to the [two-fifths bound](pair-frequency.md).
The [integer checker](../code/verify_psd.cpp) verifies the finite
inequalities in the last part of the proof.

## The frequency consequence

Suppose the entropy inequality (1) of the [main argument](pair-frequency.md)
holds for every random subset of a finite ground set with all omission
probabilities equal to $`q_0=3/5`$. We show that every family in the
[finite model](../README.md#the-conjecture) has abundance strictly
greater than $`0.4000032`$.

Adjoin the empty set if necessary. It suffices to prove the result
for the enlarged family $`\mathcal F`$ of $`N\ge2`$ distinct rows on
$`n`$ points. Suppose its abundance is at most $`0.4000032`$. Put
$`r=125000/125001`$ and take $`X`$ uniform on the rows with probability
$`r`$, equal to the empty row otherwise. Every omission probability
$`q_i`$ is at least $`q_0`$ since $`r\cdot0.4000032=2/5`$. By strict
concavity $`H(X)>r\log N`$.

Take $`m`$ independent copies $`X_l`$ of $`X`$ and independent auxiliary
membership bits $`B_{ij}`$ with omission probabilities $`q_0/q_i`$,
for $`1\le i\le n`$, $`1\le j\le k`$. Form
```math
Y_{lij}=X_{l,i}\vee B_{ij}.
```
The same auxiliary bits are used for all $`l`$. Every omission
probability for $`Y`$ equals $`q_0`$. Its support lies in the image of
$`\mathcal F^m\times\{0,1\}^{nk}`$ under this map. This image is
union-closed because the map preserves unions, and its log-cardinality
is at most $`m\log N+nk\log2`$. Given $`B`$, all original rows can be read
from $`Y`$ whenever each $`i`$ has at least one zero among its $`B_{ij}`$.
This event has probability at least $`1-n(1-q_0)^k`$. Consequently
```math
H(Y)\ge H(Y\mid B)\ge [1-n(1-q_0)^k]mH(X).
```
Apply the entropy inequality to $`Y`$. Both output entropies are at most
the log-cardinality of the image. Divide by $`m`$, let $`m`$ tend to infinity
and then let $`k`$ tend to infinity. We obtain
```math
\tfrac{37}{20}\log N
 \ge (\tfrac{37}{20}+0.0000148)H(X)
 > (\tfrac{37}{20}+0.0000148)r\log N
 =\tfrac{37}{20}\log N,
```
a contradiction.

## Local setting and claim

All logs are natural, and $`h`$ denotes binary entropy. Consider two pairs of samples. Each pair separately has the law of two independent copies of $`X`$. The pairs are conditionally independent and identically distributed given a shared record $`Z`$ that includes their common union $`G`$. The record may include auxiliary signals at other coordinates. Fix a coordinate and a revelation order. Let $`F_r`$ be the histories of the two sets of pair $`r`$, and let $`F`$ contain both histories and any shared past signals used in the entropy chain rule.

Within a pair, use omission indicators and label their outcomes $`(1,1),(1,0),(0,1),(0,0)`$ by $`0,1,2,3`$. Write $`S_r`$ for its outcome and $`T=1_{S_r=0}`$ for omission in $`G`$. Let $`x,y`$ be the omission probabilities of the two sets of one pair given their own histories. They are independent with identical law $`\mu`$, and
```math
q=\mathbb E x=3/5,\qquad e=\mathbb E h(x),\qquad u=\mathbb E h(xy).
```
Conditional on $`F_r`$, the status probabilities are $`g=xy`$ and $`(1-g)\tau`$, where
```math
\tau=\frac{(x(1-y),(1-x)y,(1-x)(1-y))}{1-xy}.
```
The value of $`\tau`$ when $`g=1`$ is immaterial. Define
```math
R=4e-H(S_1,S_2\mid F),\qquad
 L=\tfrac14\mathbb E\sum_{s,t=1}^2 h(\Pr(S_1=S_2=0\mid F)+\Pr(S_1=s,S_2=t\mid F)).
```
The claim at a site with $`e\le4/25`$ and no new auxiliary signal there is
```math
L+\frac{17}{20}R\ge\frac{37}{20}e+\min\{.005e,10^{-5}\}.\qquad\text{(1)}
```
The absence of a new auxiliary signal is relevant to the global chain rule. The local proof uses only the stated conditional independence and marginal properties. In particular, the forecasts used below are functions of $`F_r`$ alone, even if $`F`$ also contains past signals.

## A tilted product comparison

Set $`\kappa=17/20`$, $`A=\kappa+3/4=8/5`$. On $`T=0`$ choose deterministically one of labels $`1,2`$ from each pair by the same rule applied to its own forecasts. Denote by $`a`$ the conditional probability of the selected ordered pair of labels given $`F,T=0`$, and let $`w=\Pr(T=0\mid F)`$. The four conditional probabilities $`a_j`$ of ordered label pairs in $`\{1,2\}^2`$ sum to at most one. For fixed $`w`$ and selected entry $`a`$, the concave function $`\sum_j h(w(1-a_j))`$ of the remaining three entries has a minimum at a vertex. At such a vertex either all three entries are zero or one is $`1-a`$. The first case gives at least $`3h(w)+wh(a)`$ by concavity. In the second case use $`h(wa)+h(w(1-a))\ge h(w)+wh(a)`$, the subadditivity inequality for two disjoint events. Hence
```math
L\ge\tfrac34 H(T\mid F)+\tfrac14\mathbb E w h(a).
```

Let $`P`$ be the conditional joint law of the two statuses given $`F,T=0`$, and $`Q=\tau_1\otimes\tau_2`$. Since $`H(S_r\mid F_r)=2e`$ and $`H(T\mid F_r)=u`$, expansion of conditional entropies gives
```math
R=u+[u-H(T\mid F)]+\mathbb E w D(P\|Q).
```
Here $`D`$ denotes relative entropy. The bracket is nonnegative. For any probability vector $`\widetilde\tau(x,y)`$ on the three labels containing the support of $`\tau`$, use the product $`\widetilde Q=\widetilde\tau_1\otimes\widetilde\tau_2`$. By conditioning the two log ratios on their own histories,
```math
\mathbb E w D(P\|Q)
 =\mathbb E w D(P\|\widetilde Q)-2\mathbb E(1-g)D(\tau\|\widetilde\tau).
```
Write $`t=t(x,y)`$ for the probability that $`\widetilde\tau`$ assigns to the selected label. Under $`\widetilde Q`$ the selected ordered pair has probability $`b=t_1t_2`$. By data processing $`D(P\|\widetilde Q)\ge d(a\|b)`$, with $`d`$ binary relative entropy.

We use the elementary bound
```math
h(a)+\tfrac{17}5 d(a\|b)\ge\tfrac{271}{100}b(1-b).\qquad\text{(2)}
```
For $`0<b<1`$ let $`b_*=b^{3/2}/(b^{3/2}+(1-b)^{3/2})`$, $`z=\sqrt{b(1-b)}`$, $`v=3z^2-2z^3`$. The left side equals
```math
-\log(1-v)+2d(a\|b_*)+\tfrac25d(a\|b).
```
The bound $`d(a\|b)\ge2(a-b)^2`$ follows by twice differentiating in $`a`$. Applying it to both divergences and minimizing the quadratic gives an additional term at least
```math
\tfrac23(b-b_*)^2=\frac{2z^4(1-2z)}{3(1-v)}\ge\tfrac23 z^4(1-2z).
```
For $`0\le z\le1/2`$ the polynomial
```math
\frac{v+v^2/2+v^3/3+v^4/4+\tfrac23 z^4(1-2z)}{z^2}
```
has the following degree-ten Bernstein coefficients in the variable $`2z`$, obtained by expansion,
```math
3,\ \tfrac{29}{10},\ \tfrac{611}{216},\ \tfrac{4001}{1440},\
 \tfrac{9223}{3360},\ \tfrac{32959}{12096},\ \tfrac{438019}{161280},\
 \tfrac{31291}{11520},\ \tfrac{11761}{4320},\ \tfrac{131}{48},\ \tfrac{131}{48}.
```
Each is greater than $`271/100`$. This proves (2) by the log series, with boundary cases immediate.

Define $`f(t)=\sqrt{271/100}\,t\sqrt{1-t^2}`$. Since $`1-t_1t_2\ge\sqrt{(1-t_1^2)(1-t_2^2)}`$, the right side of (2) is at least $`f(t_1)f(t_2)`$. The pair histories are conditionally independent and identically distributed given $`Z`$, and $`T`$ is determined by $`Z`$. Thus
```math
\mathbb E w f(t_1)f(t_2)
 =\mathbb E[(1-T)\mathbb E(f(t_1)\mid Z)^2]
 \ge\frac{[\mathbb E(1-g)f(t)]^2}{1-q^2}.
```
Combining these estimates gives the main comparison
```math
L+\kappa R\ge A u-2\kappa\mathbb E(1-g)D(\tau\|\widetilde\tau)
       +\frac{[\mathbb E(1-g)f(t)]^2}{4(1-q^2)}.\qquad\text{(3)}
```

## Very low entropy

Suppose $`0<e\le.003`$. When $`e=0`$ the claim follows from (3) with $`\widetilde\tau=\tau`$. Use these same priors and select a label of larger prior probability among $`1,2`$. Its probability is $`m=\max\{x(1-y),y(1-x)\}/(1-xy)`$ if $`xy<1`$.

The independent entropy kernel identity of [Peng26](../references.md), §2.1 (4), gives
```math
2qe-u\le(\mathbb E\sqrt{D_0(x)})^2,\qquad
 D_0(x)=2xh(x)-h(x^2)=(1-x)^2\log(1-x)+(1-x^2)\log(1+x).
```
Indeed $`xh(y)+yh(x)-h(xy)=\sum_{k\ge2}(x-x^k)(y-y^k)/(k(k-1))`$ by expansion, and Cauchy-Schwarz bounds the kernel by $`\sqrt{D_0(x)D_0(y)}`$. The series also gives $`D_0(x)\le x^2`$. Let
```math
S=\mathbb E 1_{x>.9}\sqrt{D_0(x)},\qquad z_0=\mathbb E 1_{x\le.9}h(x).
```
We have $`D_0(x)\le h(x)^2`$ for $`x\le.9`$. For $`x\le1/2`$ this follows from $`h(x)\ge2x\log2`$. Otherwise $`r=1-x\in[.1,.5]`$ and $`\ell=\log(1/r)`$ satisfy
```math
D_0(x)\le r[2\log2-r(\ell+\log2+1-r/2)],\qquad h(x)\ge r(\ell+1-r).
```
The required comparison follows from $`r[(\ell+1-r)^2+\ell+\log2+1-r/2]\ge2\log2`$. The left side has second derivative $`(1+2r)(-2\ell-1+3r)/r<0`$, so checking both endpoints suffices. Thus $`2qe-u\le(S+z_0)^2`$.

For $`x>.9`$,
```math
D_0(x)/(1-x^2)=\log(1+x)+\frac{1-x}{1+x}\log(1-x)
 \le\log2-\tfrac{1+\log10}{2}(1-x)\le x^2\log2.
```
If $`x\ge y`$, then $`m=x(1-y)/(1-xy)\le x`$, giving $`(1-xy)f(m)\ge(1-y)f(x)`$. When $`x\ge y>.9`$ this strengthens by a factor of two. Indeed the squared ratio is
```math
\frac{1-2xy/(1+x)}{(1-xy)^2}\ge
 \frac{1-2(.81)/(1.9)}{(1-.81)^2}>4,
```
since the expression is increasing in $`x`$ and in $`xy`$ for $`0\le xy\le x`$. Also $`(1-y)f(x)\ge(1-x)f(y)`$ by monotonicity of $`f(x)/(1-x)`$. Boundary cases follow by continuity. Taking expectations gives $`\mathbb E(1-g)f(m)\ge2(1-q)\sqrt{271/(100\log2)}S`$. Hence (3) implies
```math
L+\kappa R\ge 2Aqe-[A(S+z_0)^2-\eta S^2],\qquad
 \eta=\frac{271(1-q)}{100(1+q)\log2}.
```

Define $`r_0`$ by $`q h(r_0)/(1-r_0)=e`$. Then $`0<r_0<1/1500`$ by $`h(r)\ge r(\log(1/r)+1-r)`$ and strict increase of $`h(r)/(1-r)`$. The slope of $`\sqrt{2(\log2)r}/(1-r)`$ as a function of $`h(r)/(1-r)`$ is
```math
c(r)=\frac{\sqrt{2\log2}(1+r)}{2\sqrt r\log(1/r)}.
```
It decreases up to $`.05`$ since $`\log(1/r)>2(1+r)/(1-r)`$ there. On $`[.05,.1]`$ the slope is at most its larger endpoint value, below $`1`$, since its derivative changes sign at most once from negative to positive. As $`c=c(r_0)>3`$, the tangent at $`r_0`$ majorizes the function on $`[0,.1]`$ and has nonnegative intercept. Applying this after multiplication by $`x=1-r`$ and using $`D_0(x)\le2(\log2)(1-x)`$ gives
```math
S\le B-c z_0,\qquad B=\frac{q\sqrt{2(\log2)r_0}}{1-r_0}.
```
Now $`.97<\eta<.98`$ and $`(A-\eta)c>A`$. The expression $`A(S+z_0)^2-\eta S^2`$ increases with $`S`$, and after replacing $`S`$ by $`B-c z_0`$ decreases with $`z_0`$ on $`[0,B/c]`$. It is at most $`(A-\eta)B^2<.065e`$ since
```math
B^2/e\le\frac{2q\log2}{(1-r_0)(\log(1/r_0)+1-r_0)}<.101.
```
This proves (1) on the very low range. The elementary estimates $`.693<\log2<.694`$, $`2.302<\log10<2.303`$, $`2.99<\log20<3.00`$ and $`7.31<\log1500<7.32`$ follow by the standard logarithm series after range reduction.

## The remaining low range

Suppose $`.003\le e\le.16`$. The checker specifies grid nodes in $`[0,1]`$ and values there of a piecewise linear function $`\sigma`$. The values may be arbitrary subject to the checked inequalities
```math
0\le\sigma(x)\le.9h(x)+.1x.
```
It suffices to test these at the nodes by concavity. Thus $`s=\mathbb E\sigma(x)\in[0,.21]`$. Pick a plane whose listed interval contains $`s`$.

Use the plane's nonnegative number $`\lambda`$ and bound the square in (3) from below by $`\mathbb E(1-g)[\lambda f(t)-\lambda^2]`$. In each grid cell choose a constant trial vector $`\widetilde\tau=(t,(1-t)y_0,(1-t)(1-y_0))`$ in the interior of the simplex and select label $`1`$. Cells are indexed by the intervals containing $`x,y`$. Swap the two forecasts and labels when the first interval has the smaller index, using a fixed convention at grid nodes. The label choice is made separately within each pair. Expanding (3) now gives $`L+\kappa R\ge\mathbb E J(x,y)`$ with
```math
\begin{gathered}
J(x,y)=\tfrac{17}{10}\Bigl(h(x)+h(y)+\\
 x(1-y)\log\widetilde\tau_1+(1-x)y\log\widetilde\tau_2\\
 +(1-x)(1-y)\log\widetilde\tau_3\Bigr)
 -\tfrac1{10}h(xy)+(1-xy)[\lambda f(t)-\lambda^2].
\end{gathered}
```

Each plane gives a symmetric target
```math
\begin{aligned}
 B(x,y)={}&c_0+c_1(x+y)+c_2xy+c_3(h(x)+h(y))
 +c_4(xh(y)+yh(x))+c_5h(x)h(y)\\
 &+V(x)(y-q)+V(y)(x-q)
 +d_0(\sigma(x)+\sigma(y))+d_1(\sigma(x)y+\sigma(y)x)\\
 &+d_2(\sigma(x)h(y)+\sigma(y)h(x))+d_3\sigma(x)\sigma(y),
 \end{aligned}
```
where $`V(x)=\sum_j b_j(\min(x,k_j)-xk_j)`$ and the listed knots $`k_j`$ are grid nodes. The coefficients in the checker are ordered $`c_0,\ldots,c_5`$, then the $`b_j`$, then $`d_0,\ldots,d_3`$.

The checker tests $`c_5,d_3\le0`$ and
```math
c_3+c_4 y+c_5h(y)+d_2\sigma(y)\le8/5
```
at every node $`y`$. The left side is convex between consecutive nodes, so this holds throughout. The function $`J-B`$ is separately concave on each cell. Indeed $`-h''(xy)y^2\le-h''(x)`$ and the coefficient of $`h(x)`$ in $`J-B`$ is at least $`1/10`$. The same argument applies to $`y`$, with boundary cases by continuity. The checker verifies $`J\ge B`$ at all four corners, hence throughout each cell.

Taking the expectation of $`B`$ is equivalent to replacing each occurrence of $`x,y`$ by $`q`$, $`h(x),h(y)`$ by $`e`$, and $`\sigma(x),\sigma(y)`$ by $`s`$, and dropping the two $`V`$ terms. This follows from independence. The resulting expression minus $`37e/20`$ is separately concave in $`e,s`$. Its value exceeds $`10^{-5}`$ at the four corners of each rectangle specified by the entropy range and a plane's moment interval, as checked by the program. This proves (1).

## Exact computation

The data in `verify_psd.cpp` have denominator $`10^8`$. The program uses outward-rounded intervals with scale $`2^{45}`$ and signed 128-bit intermediates. Multiplicands in fixed-point operations are bounded in magnitude by $`2^{60}`$. Logarithms use the expansion of $`2\mathrm{arctanh}((x-1)/(x+1))`$ after reducing to $`[1,2]`$. The omitted terms after degree $`31`$ are bounded by $`2(1/3)^{33}/(33(1-1/9))<2^{-45}`$. Square roots in lower bounds use an integer floor. Floating point proposes interior values $`t,y_0`$ only, and exact inequalities check those proposed witnesses. Thus the proof uses no correctness assumption on a numerical optimizer.

See the [reproduction instructions](../code/README.md) for the two checks.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

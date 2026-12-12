# Average size and the maximum frequency

[Back to the collection overview](../README.md)


Let $`F`$ be a finite union-closed family with nonempty ground $`\bigcup F`$.
Use entropy and logarithms in bits. For a uniform row $`X`$, put
$`L=\log |F|`$, $`a=\max_i\Pr(i\in X)`$ and $`W=\mathbb E|X|`$. We prove
```math
\boxed{\displaystyle W\ge B(a)L,\qquad
 B(a)=\frac{58-75a}{76-70a}\qquad(a\le1/2).}                \tag{1}
```
Thus a counterexample to Frankl's union-closed sets conjecture
would exceed the [Reimer bound](../references.md) by at least
$`20(1-2a)L/(76-70a)`$. This does not decide whether counterexamples
exist.

There is also a stability estimate for **any** law $`\nu`$ on $`F`$.
For every $`2/5\le a\le1/2`$ let
```math
W_\nu=\mathbb E_\nu |X|,\quad
 R_\nu=\sum_i(\Pr_\nu(i\in X)-a)_+,\quad D=L-H(\nu).
```
Then
```math
W_\nu+2R_\nu+6\sqrt{DL}\ge B(a)L .                         \tag{2}
```
The error is independent of the ground size. Thus (1) follows from
(2) by the [two-fifths bound](pair-frequency.md). Moreover every
sequence of laws of entropy $`L-o(L)`$ with maximum marginal at most
$`c+o(1)`$, for the [abundance infimum](nonattainment.md) $`c`$, satisfies
$`W_\nu\ge B(c)L-o(L)`$. Indeed we can take $`a=c`$, since
$`R_\nu\le o(1)W_\nu/c`$.

## A charge for every upward subfamily

We start with a positive law $`\mu`$ on $`F`$ satisfying
```math
\mu(x)\le 2^{\theta |x\triangle y|}\mu(y)\qquad(x,y\in F),
 \qquad 0\le\theta\le1/10.                                  \tag{3}
```
Write $`p_i=\Pr_\mu(i\in X)`$, $`W=\sum_i p_i`$ and $`d=L-H(\mu)`$.
In particular uniform counting uses $`\theta=d=0`$.
For a row $`y`$ call $`y\setminus b`$ a gap if $`b`$ is a maximal proper
subrow of $`y`$ in $`F`$. Gaps at $`y`$ are pairwise disjoint since distinct
such $`b`$ have union $`y`$. Define
```math
s_i=\Pr_\mu(i\in X,\ X-i\notin F),\qquad
 g_i=\Pr_\mu(i\in X,\ i\text{ belongs to no gap at }X).
```
Here $`X-i`$ and $`X+i`$ denote removal and insertion.
Thus $`0\le g_i\le s_i\le p_i`$. Set
```math
\eta=1-\tfrac12\log(4/3),\qquad r_i=\eta s_i+(1-\eta)g_i.
```

Let $`Q`$ be a product law with inclusion probabilities
$`1/2\le z_i\le2/3`$ and $`\ell(t)=-\log(1-t)`$. Write $`\uparrow F`$
for the family of sets containing some row of $`F`$. We claim
```math
\begin{aligned}
 H(\mu)-\log Q(\uparrow F)
 &\le \sum_i\left[p_i\log(1/z_i)+(p_i-s_i)\ell(z_i)
                 +\tfrac12(s_i-g_i)\ell(z_i^2)\right]
                 +2.2\theta W .
 \end{aligned}
\tag{4}
```
For fair bits the right side can be taken as
$`\sum_i(2p_i-r_i)+1.1\theta W`$.

Indeed the event that a sample contains $`b\in F`$ and no immediate
successor of $`b`$ has probability at least
```math
\prod_{i\in b}z_i\prod_{y:\ b\prec y}
      \left(1-\prod_{i\in y\setminus b}z_i\right).
```
This follows by positive association of the decreasing conditions
on the remaining independent bits. The events are disjoint by union
closure and included in $`\uparrow F`$. Apply the log-sum inequality
with weights $`\mu(b)`$. The resulting upper bound on the left side
of (4) is
```math
\sum_i p_i\log(1/z_i)+
 \sum_{b\prec y}\mu(b)\ell\left(\prod_{i\in y\setminus b}z_i\right).
```
Replace $`\mu(b)`$ by $`\mu(y)`$ in the second term. For a gap of size
$`k`$, the possible extra charge per unit $`\mu(y)`$ is at most
```math
(2^{\theta k}-1)\ell(z^k)
 \le k\theta\frac{(2^\theta z)^k}{1-z^k}
 \le k\theta\frac{1.1z}{1-z},
```
where $`z=2/3`$, or $`z=1/2`$ in the fair case. The first inequality uses
$`2^{\theta k}-1\le \theta k(\ln 2)2^{\theta k}`$ and
$`\ell(t)\le t/[(1-t)\ln 2]`$. Also $`2^{1/10}<1.1`$
and $`2^\theta-1\le\theta`$ on our range. Summing uses disjointness
of gaps at $`y`$. A singleton gap at $`i`$ costs $`\ell(z_i)`$, and for
a gap $`S`$ of size $`k\ge2`$ the arithmetic-geometric mean inequality
and convexity give
```math
\ell\left(\prod_{i\in S}z_i\right)
 \le k^{-1}\sum_{i\in S}\ell(z_i^k)
 \le \tfrac12\sum_{i\in S}\ell(z_i^2).
```
This proves (4).

If $`A\subseteq F`$ is nonempty and upward on its union $`U`$, then
```math
\log |A|\le\sum_{i\in U}(2p_i-r_i)+1.1\theta W+d.           \tag{5}
```
To see this, fix any realized trace $`z`$ outside $`U`$ and let
$`B=\{x\subseteq U:x\cup z\in F\}`$. This is union-closed, and
$`A\cap\uparrow B\subseteq B`$, since a row of $`A`$ containing $`x\in B`$
can be joined to $`x\cup z`$. Thus positive association for fair bits
on $`2^U`$ implies $`|A|Q(\uparrow B)\le|B|`$. Apply the fair case of
(4) on $`B`$ with the conditional law, which still satisfies (3).
This includes $`B=\{\varnothing\}`$. Average with the trace probabilities
under $`\mu`$. The mean difference between $`\log|B|`$ and the conditional
entropy is at most $`d`$, by the relative entropy chain rule against
the uniform law on $`F`$. The gaps at a row in $`B`$ are exactly the
original gaps contained in $`U`$, since the whole interval between two
rows at a fixed trace has that trace. Thus $`p_i`$ and $`s_i`$ average
to their original values on $`U`$, while the average gapless probability
is at least $`g_i`$. This gives (5).

## Insertions

Let
```math
D(x)=\{i:x+i\in F\},\qquad A_U=\{x\in F:x\subseteq U\subseteq D(x)\}.
```
For $`U=D(x)`$ this is a nonempty family upward on $`U`$, as insertions
can be combined by union. Write $`u_i=\Pr_\mu(i\in D(X))`$. Pairing
each allowed insertion with its deletion and using (3) gives
```math
|u_i-(2p_i-s_i)|\le\theta(p_i-s_i).
```

We claim
```math
\mathbb E_\mu\log |A_{D(X)}|
 \ge\sum_i[u_i-\min(p_i,s_i+g_i)]-2\theta W .               \tag{6}
```
For a fixed realized $`U`$, let $`B_U=\{x:D(x)=U\}`$. Under $`\mu`$
conditioned on $`B_U`$, and in any fixed coordinate order on $`U`$,
write $`v_i`$ for the conditional probability of a one given earlier
bits. By [the one-input case of (4)](upward-pressure.md#a-fixed-list),
```math
\log|A_U|\ge\sum_{i\in U}\mathbb E h_2(\max(1/2,v_i)),
```
where $`h_2`$ is binary entropy. By concavity,
$`1-h_2(\max(1/2,v_i))\le(2v_i-1)_+`$.
At each prefix a matched one, whose deletion stays in $`B_U`$, has a
distinct zero partner with the same prefix. The mass of the one
exceeds its partner's by at most $`\theta`$ times its own mass by
(3). Thus the last positive part is bounded by the conditional
probability of an unmatched one plus $`\theta v_i`$.

On averaging, the unmatched probability at $`i`$ is at most $`p_i`$.
It consists of the mass $`s_i`$ and the probability that an insertion
$`x\to x+i`$ changes $`D`$, counted by its upper endpoint. The latter is
at most $`(1+\theta)g_i`$. Indeed $`D(x)\subseteq D(x+i)`$ by union
closure. For an insertion with strict inclusion take any
$`j\in D(x+i)\setminus D(x)`$ and charge the incidence $`(y,i)`$ with
$`y=x+i+j`$. Here $`y-j\in F`$ and $`y-i\notin F`$. Any maximal proper
subrow of $`y`$ missing $`i`$ must contain $`j`$, since otherwise it would
be strictly contained in $`y-j`$. But then its union with $`x`$ would
give $`y-i`$. Thus $`i`$ belongs to no gap at $`y`$. Two different choices
of $`j`$ for the same $`(y,i)`$ would put both $`y-i-j`$ and $`y-i-j'`$ in
$`F`$, again giving $`y-i`$ by union. This proves injectivity, and
$`\mu(y-j)\le(1+\theta)\mu(y)`$ gives the mass bound and (6).

Apply (5) with $`U=D(X)`$ and use (6). Since $`|1-2p_i+r_i|\le1`$,
replacing $`u_i`$ by $`2p_i-s_i`$ costs at most $`\theta W`$. This gives
```math
\sum_i[(2p_i-s_i)(1-2p_i+r_i)-\min(p_i,s_i+g_i)]
 \le d+4.1\theta W .                                        \tag{7}
```

## Choosing the product probabilities

Fix $`2/5\le a\le1/2`$ and set $`K=2.9-3.75a`$. At site $`i`$ put
```math
x=s_i/p_i,\quad y=g_i/p_i,\quad r=\eta x+(1-\eta)y,\qquad
 z=z_i=\frac1{2-\min(x,1/2)} .
```
The term of the sum in (4) is $`p_i(2-f_i)`$, where
```math
f_i=f(x,y)=2-\log(1/z)-(1-x)\ell(z)-\tfrac12(x-y)\ell(z^2).
```
For $`0\le y\le x\le1`$ the required scalar inequality is
```math
K f(x,y)+(2-x)(1-2a+ar)-\min(1,x+y)\ge2-4a .               \tag{8}
```
For fixed $`x`$ the left side is minimized at $`y=\min(x,1-x)`$.
Indeed the terms other than the minimum have combined slope in
$`y`$ between zero and $`K/2+1/4<1`$, since $`\ell(z^2)<1`$ and
$`\eta>3/4`$.

On $`y=1-x`$ for $`1/2\le x\le1`$, $`z=2/3`$ and the left side is
concave in $`x`$. At $`(1,0)`$ we need $`Kf\ge 2-(2+\eta)a`$, which
holds since $`K\ge1`$, $`f>0.9`$ and the right side is at most $`0.9`$.
Here $`\log(3/2)<0.6`$ by taking fifth powers. It remains to check
$`y=x`$ for $`0\le x\le1/2`$, which includes the other endpoint.
On this segment
```math
f=2-(2-x)h_2(1/(2-x))\ge x+0.36x^2+0.18x^3 .
```
Indeed the derivative is $`\log((2-x)/(1-x))`$, so this follows by
the positive series for $`\ln(1-x/2)-\ln(1-x)`$ and $`\ln2<25/36`$
(the first five terms of the exponential series at $`25/36`$ sum
to more than two). Inequality (8) becomes
```math
K f\ge (3-4a)x+a x^2 .
```
Both sides are affine in $`a`$. At $`a=2/5`$ the lower bound on $`f`$
suffices since $`K=1.4`$. At $`a=1/2`$, $`K=1.025`$ and the margin is
at least $`x(0.025-0.131x+0.1845x^2)`$, nonnegative by the negative
discriminant. This proves (8).

The summand in (7) is $`p_i`$ times the two terms after $`K f`$
in (8), with $`a`$ replaced by $`p_i`$. The replacement loses at most
$`4(p_i-a)_+`$ in the summand. Also (4) gives
$`\sum p_i f_i\le 2W-L+d+2.2\theta W`$. Hence
```math
(2K-2+4a)W\ge KL-(K+1)d-(2.2K+4.1)\theta W-4R_\mu.
```
Since $`2K-2+4a\ge2.05`$ and $`K\le1.4`$ this gives
```math
W\ge B(a)L-1.2d-3.6\theta W-2R_\mu .                       \tag{9}
```
Uniform counting gives (1).

## Passing to an arbitrary law

Suppose $`0<D<L/100`$ and $`W_\nu<B(a)L`$, since otherwise (2)
already holds by (9) at $`D=0`$ or by $`B(a)\le0.6`$. Put
$`\theta=\sqrt{D/L}`$. Among couplings of $`X\sim\nu`$ and a row $`Y`$
of $`F`$ with arbitrary law, maximize
```math
H(Y)-\theta\,\mathbb E|X\triangle Y|.
```
A maximum exists by compactness. Its second marginal $`\mu`$ has
full support, since moving an infinitesimal mass to any missing
row has infinite right derivative in entropy and bounded cost.
Moving mass from $`Y=y`$ to $`Y=z`$ at any fixed $`X`$ with positive
joint mass at $`y`$ increases cost per unit by at most
$`\theta |y\triangle z|`$. The corresponding derivative of entropy
is $`\log(\mu(y)/\mu(z))`$, proving (3).

Comparison with $`Y=X`$ gives $`d\le D`$ and
$`\mathbb E|X\triangle Y|\le D/\theta=\sqrt{DL}`$. Thus
$`|W-W_\nu|\le\sqrt{DL}`$, $`R_\mu\le R_\nu+\sqrt{DL}`$ and
$`W\le0.7L`$. In (9) the total error besides $`2R_\nu`$ is at most
$`(3+0.12+3.6\cdot0.7)\sqrt{DL}\le6\sqrt{DL}`$. This proves (2).

## A pair bound with an error from the average size

Consider the [random-family pair question](random-families.md).
Let $`F`$ now be a random nonempty union-closed family on a fixed
ground and let $`X`$ be uniform conditional on $`F`$. Put
```math
L_1=\mathbb E\log|F|,\qquad L_2=\mathbb E\log|F\vee F'|,\qquad
 W=\mathbb E|X|,\qquad a=\max_i\Pr(i\in X),
```
with $`F'`$ an independent copy. Then
```math
L_2\ge2(1-a)L_1-C(a)(W-L_1/2),                              \tag{10}
```
where
```math
C(a)=
 \begin{cases}
 4-4a&0\le a\le2/5,\\
 3.8-3.5a&2/5\le a\le1/2,\\
 2.1-0.1a&1/2\le a\le1.
 \end{cases}
```
Thus any deficit in the proposed sharp pair inequality is at most
four times the mean excess in Reimer's bound. The same inequality
holds with $`L_1,L_2`$ replaced by $`S,M_2`$ of
[the prescribed-law argument](lift-pressure.md) for increasing
conditional laws, using $`W,a`$ of those laws. Indeed apply (10) to
[the finite powers](lift-pressure.md#finite-powers), divide by the
number of copies and pass to the limit there.

To prove (10), use $`p_i,s_i,g_i,u_i`$ averaged over the random
family as well as its uniform row. Omit sites of zero probability.
We have $`u_i=2p_i-s_i`$, and (6) holds with these averaged quantities
and $`\theta=0`$ by concavity of the minimum. The global bound (4)
also averages directly with common choices of $`z_i`$.

To upper bound (6), fix one realization and any $`A\subseteq F`$
upward on its union $`U`$. In the proof of (5) take the independent
$`F'`$ for the trace fibres $`B`$ outside $`U`$. Now
$`A\cap\uparrow B`$ lies in the same trace fibre of $`F\vee F'`$,
by joining the corresponding rows. Hence the proof there still
applies, adding the mean log ratio of the new fibre size to the
old one. At fixed $`F,F',U`$ the trace probabilities are proportional
to the old fibre sizes, so Jensen bounds this error by
$`\log |F\vee F'|-\log|F'|`$. The site costs in (5) are computed from
$`F'`$, independently of the choice of $`U`$ from $`F`$.
Thus (7) holds with the averaged quantities and right side
$`L_2-L_1`$.

Put $`K=(C(a)+2-4a)/2`$. For $`2/5\le a\le1/2`$ use (8),
noting $`K/C(a)=B(a)`$.
For $`a\ge1/2`$ use the same product probabilities and interpolate
(8) linearly from $`a=1/2`$ to $`a=1`$, where $`K=0`$ and the required
inequality reduces to $`x+(2-x)r\ge\min(1,x+y)`$, true since
$`r\ge y`$. For $`0\le a\le2/5`$ interpolate from $`a=0`$ to $`a=2/5`$,
using fair bits at zero. At zero $`K=3`$ and $`f=r`$, so the required
bound is $`3r\ge x+\min(1,x+y)`$, true since $`\eta>2/3`$ and
$`y\le x`$. In this last interpolation apply the same convex
combination to the two bounds from (4) multiplied by their respective
values of $`K`$. Thus in every case the combination of (4) and (7)
yields
```math
L_2-L_1\ge(2-4a)W-K(2W-L_1),
```
which is (10).

For example in a fixed family with uniform row and $`a\le1/2`$,
let $`T`$ be any set of labels, $`H_T=H(X_T)`$ and
$`G_T=X_T\cup X'_T`$ for an independent copy. Use as random inputs
the fibres of the trace on $`T`$, restricted to the remaining labels
and sampled with their trace probabilities. Their $`L_1`$ is
$`L-H_T`$. Their unions lie in the fibre of $`G_T`$, so
$`L_2\le L-H(G_T)`$ by relative entropy. The proof of (10) allows
$`a`$ to be any upper bound on the marginal probabilities. This gives
```math
\mathbb E|X\setminus T|\ge B(a)(L-H_T)+\frac{H(G_T)-H_T}{C(a)}.
```
Here $`H(G_T)\ge\phi(1-a)H_T`$ for $`\phi=(1+\sqrt5)/2`$ by
[CL22](../references.md), Corollary 3.2, conditioning on both
input prefixes at each step of the chain rule.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

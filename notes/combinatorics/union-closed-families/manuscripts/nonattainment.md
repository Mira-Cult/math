# When can the frequency infimum be attained?

[Back to the collection overview](../README.md)


Write $`c`$ for the infimum of [abundance](../README.md#the-conjecture)
over all finite union-closed families in the model. The following
alternative concerns actual finite families, with every distinct row
counted once.

**Theorem.** For each $`0<p<1/2`$ there is a constant $`\gamma(p)>0`$
such that every family of $`m`$ rows with abundance $`a\le p`$ satisfies
```math
a-c\ge \frac{\gamma(p)}{\log m}.
```
In particular $`c`$ is attained if and only if
Frankl's union-closed sets conjecture holds. If the conjecture is true,
the one-point power set attains $`1/2`$. If it fails, every family below
$`1/2`$ can be replaced by another with strictly smaller abundance.

Together with [exact rational realization](regular-frequencies.md), this
describes the common frequencies of finite separating regular families.
They are precisely the rationals in $`(c,1]`$, with the additional value
$`c`$ exactly when $`c=1/2`$. Neither argument decides which alternative
holds. In particular the displayed decrease need not stay bounded away
from zero along a sequence of growing families.

## A construction with union-closed subfamilies

Fix a union-closed family $`\mathcal F`$ on its nonempty union $`U`$, and
let $`m=|\mathcal F|`$. For a nonempty union-closed subfamily
$`\mathcal A\subseteq\mathcal F`$ define
```math
\uparrow\mathcal A=\{Y\in\mathcal F:\exists X\in\mathcal A,\ X\subseteq Y\},
 \quad I(\mathcal A)=\log\frac{m}{|\mathcal A|},\qquad
 J(\mathcal A)=\log\frac{m}{|\uparrow\mathcal A|}.
```
Write $`p_i(\mathcal A)`$ for the proportion of its rows containing
$`i\in U`$, allowing zero.

**Lemma.** Let $`\mathcal A`$ be a random such subfamily and set
$`\bar I=\mathbb E I(\mathcal A)`$ and $`\bar J=\mathbb E J(\mathcal A)`$.
If $`0<\theta<1`$ and $`(2-\theta)\bar J>\bar I`$, then
```math
c\le\max_{i\in U}\left[(1-\theta)p_i(\mathcal F)
                        +\theta\mathbb E p_i(\mathcal A)\right]. \tag{1}
```

*Proof.* By finite approximation and strictness it suffices to use
rational probabilities and $`\theta`$. Give a new symbol $`*`$ mass
$`1-\theta`$ and each possible $`\mathcal A`$ mass
$`\theta\Pr(\mathcal A)`$. Put $`\mathcal F_*=\mathcal F`$ and
$`\mathcal F_{\mathcal A}=\mathcal A`$. Choose $`L\ge2`$ with all symbol
counts integral at these proportions. Let $`W`$ be all words with
these counts and index $`r=M|W|`$ disjoint copies of $`U`$ by
$`(w,h)\in W\times[M]`$. For each $`1\le s\le L`$ form
```math
\mathcal B_s=\prod_{(w,h)}\mathcal F_{w_s},
```
combining the chosen rows on disjoint copies by union. Each product
is union-closed and $`\log|\mathcal B_s|=r(\log m-\theta\bar I)`$.
Close their union under unions. Every resulting row belongs to some
```math
\mathcal B_T=\left\{\bigcup_{s\in T}X_s:X_s\in\mathcal B_s\right\}
 \qquad(\varnothing\ne T\subseteq[L]),
```
since repeated occurrences of one product can be combined.

For $`|T|\ge2`$ fix distinct $`s,t\in T`$. In each copy the possible
outputs belong to both $`\uparrow\mathcal F_{w_s}`$ and
$`\uparrow\mathcal F_{w_t}`$. Use the first restriction when $`w_s\ne *`$
and the second otherwise. In a uniform word the two symbols are draws
without replacement. Thus the mean logarithmic deficit from $`\log m`$
per copy is at least
```math
\theta\bar J+(1-\theta)\frac{L}{L-1}\theta\bar J
 \ \ge\ \theta(2-\theta)\bar J.
```
For fixed $`L`$ each such $`\mathcal B_T`$ is therefore exponentially
smaller than a single product as $`M\to\infty`$. The overlaps of distinct
products are negligible as well, since
$`\mathcal B_s\cap\mathcal B_t\subseteq\mathcal B_{\{s,t\}}`$.
There are only finitely many $`T`$ independently of $`M`$. Hence uniform
counting on the resulting family differs by $`o(1)`$ in total variation
from choosing $`s`$ uniformly and then taking a uniform row of
$`\mathcal B_s`$. In this mixture every copy of point $`i`$ has the
probability in brackets in (1), since each word has the prescribed
counts. Each word also has an unrestricted position, giving nonempty
union. This proves (1).

## Lowering the maximum frequency

For $`0<x\le p`$ put
```math
R(x)=\frac{(1-x)\log(1/(1-x))}{x\log(1/x)},\qquad R(0)=0 .
```
This is continuous at zero and $`R(x)<1`$ on $`[0,p]`$. Indeed
$`x\log(1/x)-(1-x)\log(1/(1-x))`$ is strictly concave between its
two zeros $`0,1/2`$. Choose $`0<t,\theta<1`$ so small that
```math
(1-\theta)(1-t)>(1+t)\max_{0\le x\le p}R(x).
```

First assume $`\varnothing\in\mathcal F`$. Choose a point $`i`$ of maximum
frequency $`a`$, and condition a uniform row on its membership bit there.
Use the containing subfamily with probability $`a`$ and the avoiding
subfamily with probability $`1-a`$. This random subfamily preserves
**every** frequency in expectation by the law of total probability.
Its two possible upper closures are the containing subfamily and the
whole family. Consequently
```math
g(a):=(2-\theta)\bar J-\bar I
 =(1-\theta)a\log(1/a)-(1-a)\log(1/(1-a))>0.
```
There is a uniform lower bound $`g(a)\ge g_*>0`$ in the range under
consideration. In fact $`a>1/100`$ by [Saw22](../references.md), so
we may minimize the positive continuous function on $`[1/100,p]`$.
For $`p\le 1/100`$ the statement is vacuous.

Now replace the random subfamily by $`\{\varnothing\}`$ with independent
probability $`\eta=g_*/(2(g_*+\log m))`$. This subfamily has $`I=\log m`$
and $`J=0`$, so the strict hypothesis of (1) still holds, with margin
at least $`g_*/2`$. The right-hand side of (1) becomes
$`(1-\theta\eta)a`$. This proves a gap of at least
```math
\theta\eta a\ge
 \frac{\theta g_*}{200(1+g_*/\log 2)\log m}.
```
If the empty set was missing, adjoining it decreases frequencies and
gives the same bound with $`m+1`$ in place of $`m`$. Since $`m\ge2`$ and
$`\log(m+1)\le2\log m`$, halving the constant works in both cases.

## A concentration condition

A variant of the argument controls row weights in families approaching
$`c`$. Suppose $`\varnothing\in\mathcal F`$ and let $`X`$ be a uniform row
with membership indicators $`X_i`$ and $`p_i=\mathbb E X_i`$.
Given any probability vector $`w`$ on $`U`$, choose $`i`$ with law $`w`$
and take $`\mathcal A`$ to consist of the rows containing $`i`$ with
probability
```math
z_i=p_i-tp_i(1-p_i).
```
Otherwise take the rows missing $`i`$. Both choices give nonempty
union-closed subfamilies. The upper closures are respectively the
containing subfamily and all of $`\mathcal F`$. By the choice of
$`t,\theta`$, for each $`i`$ we have
```math
(1-\theta) z_i\log(1/p_i)>
 (1-z_i)\log(1/(1-p_i)).
```
This is precisely the strict inequality in the lemma before averaging
over $`i`$.

Put $`Y=\sum_i w_i X_i`$. By conditioning on $`X_i`$, the frequency in
brackets in (1) is
```math
p_j-\theta t\operatorname{Cov}(Y,X_j)
```
for each point $`j`$. To lower all these frequencies simultaneously,
choose $`w`$ minimizing
```math
\sum_i w_i(a-p_i)+\tfrac12\theta t\operatorname{Var}(Y)
```
on the compact probability simplex. Differentiating along the segment
from a minimizer to its $`j`$-th vertex gives
```math
a-p_j+\theta t\operatorname{Cov}(Y,X_j)
 \ \ge\ a-\mathbb E Y+\theta t\operatorname{Var}(Y)
 \ \ge\ \theta t\operatorname{Var}(Y).
```
Thus $`a-c\ge a-\mathbb E Y+\theta t\operatorname{Var}(Y)`$ by (1).

If $`c<1/2`$ and a
sequence of families containing the empty row has abundances converging
to $`c`$, fix any $`p`$ strictly between $`c`$ and $`1/2`$. For all sufficiently
late terms use the minimizing $`w`$ above. The stronger estimate
$`a-c\ge a-\mathbb E Y+\theta t\operatorname{Var}(Y)`$ forces $`Y`$ to
converge to $`c`$ in mean square.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

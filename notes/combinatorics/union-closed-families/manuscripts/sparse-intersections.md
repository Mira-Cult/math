# A frequency gain from small weighted intersections

[Back to the collection overview](../README.md)


Let $`A_1,\ldots,A_n`$ be a nonempty list of nonempty finite generators.
Consider any increasing law on the distinct unions of these sets,
including the empty union, as in the [incidence argument](three-generators.md).
For a point $`p`$ write $`E_p=\{i:p\in A_i\}`$ and $`s_p=|E_p|`$.

**Theorem.** For each integer $`r\ge2`$ there is $`\epsilon_r>0`$ with the
following property. Assign nonnegative weights $`w_p`$ to points, supported
on those with $`2\le s_p\le r`$. Write
```math
d_i=\sum_{p\in A_i}w_p,\qquad b_{ij}=\sum_{p\in A_i\cap A_j}w_p .
```
Suppose
```math
\sum_i|d_i-1|\le\epsilon_r n,\qquad
 \sum_{i\lt j}b_{ij}^2\le\epsilon_r n .
```
For a random union $`Y`$ with the given law we have
```math
\sum_p w_p(s_p-3/4)(2\Pr(p\in Y)-1)
 \ \ge\ \tfrac1{128}\sum_p w_p .
```
In particular some point has probability at least $`1/2+1/(256r)`$.
Points of zero weight may occur in arbitrarily many generators.

For example, fix $`r`$ and suppose all generators have size $`k`$ and
each point belongs to between two and $`r`$ generators. If pairwise
intersections are $`o(k)`$ uniformly as $`k\to\infty`$, the conclusion holds
eventually. Use weights $`1/k`$ and note $`\sum_{i<j} b_{ij}\le (r-1)n/2`$.
This gives a strict gain over the threshold of
Frankl's union-closed sets conjecture for any fixed occurrence bound
under a small-intersection condition.

## Translation and reduction of the weights

Use the [bijection on the generator set](three-generators.md#counting-on-the-generator-set).
Its vertices are $`1,\ldots,n`$ and the distinct edges $`e`$ are the
sets $`E_p`$. Give each edge weight $`w_e`$ by combining identical lists
and write $`s_e=|e|`$. A set is admissible if it is a union of edges,
allowing all edges regardless of weight. Absence of a point corresponds
to its edge being contained in the random admissible set $`S`$, whose
law is antitone. By splitting an antitone law into its level sets it
suffices to prove
```math
\sum_e w_e(s_e-3/4)(2\Pr(e\subseteq S)-1)
 \ \le\ -\tfrac1{128}\sum_e w_e\qquad\text{(1)}
```
for $`S`$ uniform on any nonempty downset $`\mathcal D`$ of admissible sets.

Write $`\epsilon`$ for an upper bound on the two normalized errors of the
theorem. We consider fixed $`r`$ with $`\epsilon\to0`$, and all little-oh
terms are uniform with the auxiliary constants fixed. First reduce
the incident weights at each vertex with $`d_i>1`$ to give it total one.
Processing the vertices in any order costs at most $`\epsilon n`$ in
total weight. Then discard the weight of every edge containing some
pair with $`b_{ij}>\sqrt\epsilon`$. This costs at most $`\sqrt\epsilon n`$
by the sum of squares. Below $`w_e,d_i,b_{ij}`$ refer to the reduced
weights. Thus
```math
0\le d_i\le1,\quad \sum_i(1-d_i)=o(n),\qquad
 b_{ij}\le\sqrt\epsilon\quad(i\ne j).
```
Indeed each lost unit reduces the total degree by at most $`r`$. At the
end we can restore the original weights at cost $`o(n)`$ in (1).
The admissible sets and their order never change.

## Conditioning on a small random set of vertices

All entropies in this proof are in bits. Fix $`0<\delta<1`$. Choose a
random subset $`B`$ of vertices independently at rate
$`\theta\in[\delta/2,\delta]`$, independently of $`S`$. Record
$`W=(B,S\cap B)`$ and write $`X_i=1_{i\in S}`$,
$`q_i=\Pr(X_i=1\mid W)`$.

For a uniform vertex $`i`$ draw two edges $`e,f`$ through $`i`$
independently with respective masses $`w_e,w_f`$. Give a null outcome
probability $`1-d_i`$ on either draw. For two actual edges let
$`\Delta_W(e,f)`$ be the total variation distance between the conditional
law of $`X_{e\cup f}`$ and the product of its conditional marginals.
Set the distance to zero on null outcomes. For some $`\theta`$ we have
```math
\mathbb E_{W,i,e,f}\Delta_W(e,f)=o(1).\qquad\text{(2)}
```

Indeed $`g_i(\theta)=\mathbb E_B H(X_i\mid X_B)`$ satisfies
```math
-g_i'(\theta)
 =\sum_j \mathbb E_B I(X_i;X_j\mid X_{B\setminus\{j\}})
 \ \ge\ \sum_j I(X_i;X_j\mid W).
```
Differentiate the inclusion probabilities one at a time. On the
right, terms with $`j\in B`$ vanish. Integrating and summing gives a
choice with $`\sum_{i,j} I(X_i;X_j\mid W)\le2n/\delta`$.
For any fixed $`C`$ of at most $`2r`$ indices,
```math
I(X_i;X_j\mid W,X_C)\le\theta^{-|C|} I(X_i;X_j\mid W).
```
Adding $`C`$ to $`B`$ has the same law as conditioning $`B`$ to contain
$`C`$, and each fixed conditioning set contributes a nonnegative
conditional mutual information.

For each pair of edges, order their union. By the chain rule the
mean relative entropy from the product in (2) is a sum over distinct
vertex pairs in that union of terms $`I(X_x;X_y\mid W,X_C)`$ for
subsets $`C`$ of the union. Each pair contributes once. The probability
of including given distinct $`x,y`$, multiplied by $`n`$, is at most
```math
2\sum_{e\ni x,y}s_e w_e+2\sum_i b_{ix}b_{iy}
 \le (4r+2)\sqrt\epsilon .
```
Indeed $`b_{xx}=d_x\le1`$, $`\sum_i b_{ix}\le r`$, and off the diagonal
$`b_{ix}\le\sqrt\epsilon`$. Thus the mean relative entropy is
$`O_{r,\delta}(\sqrt\epsilon)`$. Pinsker's inequality and Cauchy–Schwarz
give (2). The same estimate applies to a single edge drawn through
$`i`$ by the same rule, since its inclusion bound is just the first
sum without the factor two.

## Independent thinning and removing isolated vertices

Given $`W`$, keep each vertex of $`S`$ independently with probability
$`p_i=\min(1,1/(2q_i))`$, taking $`p_i=1`$ for $`q_i=0`$. Write $`X'`$ for
the retained set. Let $`T`$ be the union of all edges contained in
$`X'`$. Since $`T\subseteq S`$, we have $`T\in\mathcal D`$ and
$`H(T)\le H(S)`$.

For a fixed small $`\eta>0`$ define the following functions of $`W`$,
```math
P_e=\prod_{i\in e}q_i,\quad
 a_i=\sum_{e\ni i}w_e P_e,\quad
 A=\{i:a_i\ge\eta\},\qquad L=[n]\setminus A .
```
We claim
```math
\frac1n\mathbb E |(X'\setminus T)\cap A|=o(1).\qquad\text{(3)}
```
Put $`Z_i=\sum_{e\ni i}w_e1_{e\subseteq X'}`$ and $`q_i'=p_iq_i`$.
In the independent product model on $`X'`$ with means $`q_i'`$,
conditional on $`W`$ and $`i\in X'`$, the mean of $`Z_i`$ for $`i\in A`$ is
```math
m_i=\frac{\sum_{e\ni i}w_e\prod_{j\in e}q'_j}{q_i'}
       \ge 2^{-r}\eta .
```
Here $`q_i'>0`$ since $`i\in A`$. Its conditional variance in that model
is at most $`\sum_{x\ne i} b_{ix}^2\le r\sqrt\epsilon`$, since two edge
indicators are independent unless they share another vertex.

Passing to the actual law changes the average over $`i,W`$ of
$`1_{i\in A}\mathbb E[1_{i\in X'}(Z_i-m_i)^2\mid W]`$ by $`o(1)`$.
Expand the square. The second moment uses two independently drawn
incident edges, the first moment one, and the constant term only
the vertex marginal. The summands are bounded functions of the bits
after independent thinning, and the distances in (2) and its
one-edge version bound the errors. This proves (3), as $`Z_i=0`$
on $`i\in X'\setminus T`$. The one-edge estimate also gives
```math
\sum_e w_e s_e\left|\mathbb E P_e-\Pr(e\subseteq S)\right|=o(n).
\qquad\text{(4)}
```

For fixed $`W`$ the increase in entropy of the bits on $`A`$ under thinning
is at least the sum of their marginal increases. The difference between
the sum of the marginal entropies and the joint entropy is relative
entropy from the product of the marginals and cannot increase under
independent channels. Write $`h`$ for binary entropy and put
```math
g(q)=h(\min(q,1/2))-h(q).
```
By (3), the entropy of the disagreement vector on $`A`$, averaged over
$`W`$, is $`o(n)`$ by subadditivity and concavity of $`h`$, extending the
vector by zeros outside $`A`$. Thus
```math
\begin{aligned}
 H(S)\ge H(T)&\ge H(T\mid W)\\
 &\ge H(S\mid W)+
 \mathbb E\left[\sum_{i\in A}g(q_i)-\sum_{i\in L}h(q_i)\right]-o(n).
 \end{aligned}
```
The loss from omitting the coordinates in $`L`$ is at most the sum of
their conditional marginal entropies. Also $`H(S\mid W)\ge H(S)-\delta n`$,
so the expected bracket is at most $`\delta n+o(n)`$.

## Comparing the gain to edge probabilities

For $`2\le s\le r`$ and $`c_s=1-3/(4s)`$ we have
```math
g(q)\ge c_s(2q^s-1)+\frac1{64s}\qquad (0\le q\le1).\qquad\text{(5)}
```
For $`s\ge3`$ and $`x=1-q\ge1/s`$, this follows from $`g\ge0`$ and
$`q^s\le e^{-1}`$. For $`0\le x\le1/s`$ use
$`1-(1-x)^s\ge1-\exp(-sx)\ge(5/8)sx`$ to obtain
```math
g(q)-c_s(2q^s-1)\ge
 \frac{3}{4s}-\log_2(1+2^{-5(s-3/4)/4}),
```
by $`\max_x(h(x)-t x)=\log_2(1+2^{-t})`$. This exceeds $`1/(64s)`$
since $`s 2^{-5(s-3/4)/4}/\ln2`$ decreases for $`s\ge3`$ and is less
than $`2/3`$ at three. For $`s=2`$ and $`q\le7/10`$ the right side
of (5) is negative. For $`7/10\le q\le3/4`$ use
$`g(q)\ge1-h(7/10)>1/10`$ by Pinsker and
$`c_2(2q^2-1)\le5/64`$. For $`q\ge3/4`$ use
$`1-(1-x)^2\ge7x/4`$ when $`x\le1/4`$. The same entropy maximum
gives a gap at least $`3/8-\log_2(1+2^{-35/16})>1/128`$.
These numerical comparisons follow from $`.69<\ln2<.70`$,
$`\ln(1+t)\le t`$ and $`e^t\ge 1+t`$ for $`t\ge0`$.

Define $`G_i=g(q_i)`$ on $`A`$ and $`G_i=-h(q_i)`$ on $`L`$. For
$`e\subseteq A`$ of size $`2\le s_e\le r`$, (5) and AM–GM give
```math
\sum_{i\in e}G_i\ge(s_e-3/4)(2P_e-1)+1/64.\qquad\text{(6)}
```
Fix $`0<\tau<1/2`$ so small that $`h(\tau)+2r\tau<1/8`$. An edge of
positive weight meeting $`L`$ with $`P_e\le\tau^r`$ has a vertex
with $`q_i\le\tau`$. Its gain is at least $`-h(\tau)`$, and all others
are at least $`-1`$, so (6) holds here too. The remaining edges of
positive weight meeting $`L`$ have total weight at most $`n\eta/\tau^r`$
by summing $`a_i`$ over $`L`$. Each violates (6) by at most $`2r+1`$.

Multiply (6) by $`w_e`$, sum and take expectations. Its left side
uses $`\sum_i d_iG_i`$, differing from $`\sum_i G_i`$ by $`o(n)`$
since $`|G_i|\le1`$. Thus (4) and the expected bracket bound give
```math
\sum_e w_e(s_e-3/4)(2\Pr(e\subseteq S)-1)
 \le -\tfrac1{64}\sum_e w_e+\delta n+
       (2r+1)n\eta/\tau^r+o(n).
```
Restoring the original weights only changes the $`o(n)`$ term.
Choose $`\delta,\eta`$ so that
$`\delta+(2r+1)\eta/\tau^r<1/(512r)`$, then $`\epsilon>0`$ small enough
that the absolute error is at most $`n/(512r)`$ and $`\epsilon<1/2`$.
Since the original total weight is at least $`(1-\epsilon)n/r`$,
this proves (1).


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

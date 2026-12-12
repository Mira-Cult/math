# Minimal spectral points and joint substitutions

We recover the minimal points of the graph spectrum by varying
an additional graph. Either a ratio of strong-product capacities
or an increment for disjoint unions suffices. A finite-delay code
from the literature then implies that every minimal spectral point
is multiplicative on lexicographic products.

The minimal points give a common family of norms for the
[slot-filling construction](stationary-transfer.md). We prove
a selection theorem for entire families of weighted graphs and
use it to characterize what happens when local lists of arbitrary
length are permitted. We also recover derivatives of the capacity
of a disjoint union from strong products, with a sharp convergence
rate. The seven-cycle application determines this derivative in a
particular weighted union. The single-graph capacity remains open.

## Profiles of additional factors

Call two vertices separated when they are distinct and nonadjacent.
In the strong product $`\boxtimes`$ a pair separates if it does
so in at least one coordinate. We use $`X^n`$ for a strong power
and $`\alpha`$ for independence number.

A spectral point is a function $`f`$ on finite simple graphs with
nonnegative real values, normalized by $`f(K_1)=1`$, additive
on disjoint unions and multiplicative on strong products, and
monotone under maps that preserve separation. Write $`\Delta`$
for the space of spectral points. Zuiddam's [Theorem 1.1(ii)](https://arxiv.org/pdf/1807.00169v2)
gives $`\Theta(X)=\min_{f\in\Delta} f(X)`$.
Pointwise convergence makes $`\Delta`$ compact, since all the
requirements are closed and $`\alpha(X)\le f(X)\le |V(X)|`$
by maps from and to edgeless graphs. This topology is metrizable
since there are countably many graphs up to isomorphism. Call $`f`$
minimal if the only $`g\in\Delta`$ with $`g\le f`$ pointwise is
$`f`$ itself. Every point dominates some minimal point, by minimizing
successively on an enumeration of graphs among its dominated
points, using compactness.

For nonempty $`K`$, form the functions
```math
 r_K(X)=\frac{\Theta(X\boxtimes K)}{\Theta(K)},\qquad
 a_K(X)=\Theta(X\sqcup K)-\Theta(K).
```
**Theorem.** The closure of the set $`\Delta_m`$ of minimal
spectral points consists precisely of those pointwise limits of
the functions $`r_K`$ that are additive on disjoint unions. The
same characterization holds with $`a_K`$, and the same sequence
of graphs can approximate any point in this closure in both ways.

To prove this, enumerate the nonempty graphs $`X_1,X_2,\dots`$.
For minimal $`f`$, choose $`D_n\ge 2\max_{i\le n}f(X_i)^n`$
and form
```math
 K_n=\bigsqcup_{i\le n}
   \left\lfloor D_n f(X_i)^{-n}\right\rfloor X_i^{\boxtimes n}
```
where a coefficient counts identical disjoint copies. For every
$`g\in\Delta`$ we have
```math
 g(K_n)\ge \tfrac12 D_n
 \max_{i\le n}(g(X_i)/f(X_i))^n,\qquad
 f(K_n)\le nD_n .
```
Hence any sequence $`g_n`$ with $`g_n(K_n)\le C f(K_n)`$
for a fixed $`C`$ converges pointwise to $`f`$. Indeed every
limit point is at most $`f`$, so minimality and compactness
force convergence. For each fixed nonempty $`X`$, choose
$`g_n,h_n`$ minimizing on $`X\boxtimes K_n,K_n`$ respectively.
Both satisfy this condition with $`C=f(X)`$, since $`g_n(X)\ge1`$.
Then
```math
  g_n(X)\le r_{K_n}(X)\le h_n(X),
```
so $`r_{K_n}\to f`$ pointwise.

Conversely suppose $`r_{K_n}\to f`$ with $`f`$ additive. For any finite list
of $`X_i`$, including the single-vertex graph, let
$`T=\bigsqcup_i X_i`$ and choose a minimal $`g_n`$ minimizing on
$`T\boxtimes K_n`$. Each gap
```math
    g_n(X_i)g_n(K_n)/\Theta(K_n)-r_{K_n}(X_i)
```
is nonnegative. Their sum is $`r_{K_n}(T)-\sum_i r_{K_n}(X_i)`$,
which tends to zero by additivity of $`f`$. The single-vertex
term forces $`g_n(K_n)/\Theta(K_n)\to1`$. Thus the minimal points
$`g_n`$ approximate $`f`$ arbitrarily well on the given finite
list, as claimed.

For the $`a_K`$ statement take the same $`K_n`$ constructed for
each minimal point $`f`$. Minimizers $`g_n,h_n`$ on $`X\sqcup K_n,K_n`$ satisfy
```math
    g_n(X)\le a_{K_n}(X)\le h_n(X),
    \qquad g_n(K_n)\le f(K_n)+f(X),
```
so both converge to $`f`$ as before. Use a diagonal sequence
for points in the closure.

Conversely let $`a_{K_n}\to f`$ pointwise with $`f`$ additive.
For a finite list $`X_1,\ldots,X_s`$, put $`T=\bigsqcup_i X_i`$
and let $`g_n`$ be a minimal point minimizing on $`T\sqcup K_n`$.
Then the nonnegative excess $`d_n=g_n(K_n)-\Theta(K_n)`$
satisfies
```math
   a_{K_n}(T\sqcup T)\le 2a_{K_n}(T)-d_n,
```
so $`d_n\to0`$. Each gap
$`g_n(X_i)+d_n-a_{K_n}(X_i)`$ is nonnegative and their sum
```math
      a_{K_n}(T)-\sum_i a_{K_n}(X_i)+(s-1)d_n
```
vanishes in the limit. Thus the minimal points approximate
$`f`$ on every finite list.

In particular, for nonempty $`Y`$,
```math
 \begin{aligned}
 R(X,Y)&:=\sup_{K\ne\varnothing}
           \frac{\Theta(X\boxtimes K)}{\Theta(Y\boxtimes K)}
          =\sup_{f\in\Delta_m}\frac{f(X)}{f(Y)},\\
 \sup_{K\ne\varnothing}
  \big(\Theta(X\sqcup K)-\Theta(Y\sqcup K)\big)
          &=\sup_{f\in\Delta_m}(f(X)-f(Y)).
 \end{aligned}                                                   \tag{1}
```
For the upper bounds choose minimal points minimizing on the
expressions with $`Y`$. For the reverse bounds approximate any
minimal point as above. Thus comparison in **every** strong-product
context is equivalent to comparison in **every** disjoint-union
context.

## Lexicographic products

In the lexicographic product $`G\circ H`$, vertices $`(x,y),(x',y')`$
are separated if $`x,x'`$ are separated or if $`x=x'`$ and $`y,y'`$
are separated. Roberson's question, recorded as [Fritz, Problem
6.10](https://arxiv.org/pdf/1901.01090v3), asks whether
$`f(G\circ H)=f(G)f(H)`$ for every spectral point. Fritz uses the
complementary graph convention. His Proposition 4.13 credits Cox
for this conclusion for a family of fractional invariants. See
also [Vrana, §4.4, Proposition 4.4 and the following paragraph](https://arxiv.org/pdf/1903.01857v1)
on the equivalent chain rule for probabilistic refinements.

For comparison, Sason's 2026 paper studies the Shannon capacity
itself and proves supermultiplicativity under lexicographic products,
with strict examples and arbitrarily large gaps between the relevant
product quantities ([§5, Theorem 6, Proposition 3 and Theorem 7](https://doi.org/10.3390/e28090994)). This concerns $`\Theta`$; it does not assert multiplicativity of each minimal spectral point. Our statement below is about those minimal points, not multiplicativity of Shannon capacity on lexicographic products.

**Corollary.** For every minimal spectral point $`f`$,
$`f(G\circ H)=f(G)f(H)`$. This leaves the question for arbitrary
spectral points open.

By (1) it suffices to compare
$`X=G\boxtimes H`$ and $`Y=G\circ H`$ after adjoining every
strong-product factor $`K`$. The corresponding capacities agree by
Kripner, Rozhoň, Šámal, Šindelář and Zámečník,
[*A finite-delay code for lexicographic graph products*, v1](https://hexagonmath.org/2610.00268v1),
[Proposition 4.1 and Theorem 4.2](https://hub.valency.io/works/W_ej6ja5wf_v1).

We include the two-factor argument.
Assume nonempty factors. One inequality is by the identity map.
For the other, send $`B`$ independent choices of codeword
$`(x_j,y_j,k_j)`$ of a code in $`(X\boxtimes K)^{\boxtimes m}`$
through $`B+1`$ blocks of $`(Y\boxtimes K)^{\boxtimes m}`$, sending
$`(x_{j-1},y_j,k_j)`$ in block $`j`$, with fixed padding at the ends.
For the first differing input block $`j`$, a separating letter
in $`H`$ still separates as the preceding $`G`$ words coincide.
A separating letter in $`K`$ also still separates. A separating
letter in $`G`$ separates at the next block regardless of the
$`H`$ word there. Thus $`\Theta(Y\boxtimes K)`$ is at least the
original size raised to $`B/(m(B+1))`$. Let $`B`$ tend to infinity
and take the supremum over codes and $`m`$.

The lexicographic conclusion for minimal points also implies
the minimal-point case of [Fritz, Problem 6.8](https://arxiv.org/pdf/1901.01090v3),
as he explains immediately after Problem 6.10. In the confusability
convention, if a map preserving separation exists from
$`X\circ\overline K_d`$ to $`Y\circ\overline K_d`$ for some
$`d\ge1`$, then $`df(X)\le df(Y)`$ for every minimal point $`f`$,
hence $`\Theta(X\boxtimes K)\le\Theta(Y\boxtimes K)`$ for every
$`K`$.

For comparison, replacing $`\Theta`$ by $`\alpha`$ in the left
side of the ratio formula (1) gives the relative fractional independence
number $`\alpha^*(X\mid Y)`$ of [Alipour, Gohari and Taziki,
equation (12)](https://arxiv.org/pdf/2307.06155v5). This is
at least the capacity ratio supremum, by replacing $`X`$ by $`Y`$
successively in each strong power and taking roots. The gap can
be arbitrarily large even when the two contextual capacities
coincide identically. Take
$`X=C_5^{\boxtimes 2m}`$, $`Y=C_5^{\circ 2m}`$.
All minimal points agree on $`X,Y`$, so their contextual capacities
coincide for every $`K`$. But $`\alpha(Y)=4^m`$ by the elementary
multiplicativity of independence for the lexicographic product,
and $`\alpha(X)\ge5^m`$ by repeating the pentagon code
$`\{(i,2i):i\in\mathbb Z/5\mathbb Z\}`$. Thus
$`\alpha^*(X\mid Y)\ge(5/4)^m`$.

## Spectral norms and vertex weights

Here $`f`$ can be any spectral point satisfying the lexicographic
product identity. For nonnegative integral vertex weights $`a`$
write $`f(X,a)=f(X[a])`$, where $`X[a]`$ replaces each vertex
$`x`$ by an independent set of size $`a_x`$ and each edge by the
complete bipartite graph between its sets. This is homogeneous
since $`X[ma]=X[a]\circ\overline K_m`$. It is nondecreasing and
subadditive in $`a`$, by a map preserving separation
from $`X[a+b]`$ to the disjoint union of $`X[a]`$ and $`X[b]`$.
Also $`\max_x a_x\le f(X,a)\le\sum_x a_x`$. It extends uniquely
to nonnegative real weights by homogeneity and continuity, with
Lipschitz constant one for the sum norm. Thus $`f(X,|a|)`$ is an
absolute monotone norm. Additivity on disjoint unions persists.
Any separation-preserving map that does not decrease individual
weights can only increase the value of the graph, by lifting the
map injectively on each independent fiber. In particular weighted
independence is at most this value.

Two useful exact identities follow from Vrana's [Theorem 1.1
and Proposition 4.4](https://arxiv.org/pdf/1903.01857v1).
Here $`P`$ runs over probability distributions on $`V(X)`$ and
$`F(X,P)`$ denotes the logarithmic probabilistic refinement in
bits, the rate of $`\log_2 f`$ on strong powers restricted to
empirical distributions in shrinking neighborhoods of $`P`$.
For nonempty $`X`$ and positive $`a`$,
```math
 f(X,a)=\max_P 2^{F(X,P)}\prod_x a_x^{P(x)} .
```
Indeed, for positive integral weights, maximize the chain rule
for $`X\circ(\overline K_{a_x})_x`$ over each inner conditional
distribution first. The maximum of $`F(Y,\cdot)`$ is $`\log_2 f(Y)`$.
This gives the formula, then homogeneity and uniform approximation
extend it to positive real weights. Thus
```math
\begin{aligned}
 f(X\boxtimes Y,a\otimes b)&=f(X,a)f(Y,b),\\
 f\big(X\circ(Y_x),a\big)&=f\big(X,(f(Y_x,a_x))_x\big),
\end{aligned}
```
where $`X\circ(Y_x)`$ replaces the vertex $`x`$ by $`Y_x`$ with
the same rule for separation as in the lexicographic product,
and $`a_x`$ in the second line denotes the weights on that fiber.
In the first identity use Vrana's (P2) upper bound
by the sum of the marginal refinements, attained for independent
marginals. In the second maximize the chain rule over the inner
distributions as before. Both identities extend to nonnegative
weights by continuity, omitting empty fibers.

**Simultaneous selection.** For any family of weighted graphs
$`(X_i,a_i)`$, including infinite families, the following are
equivalent.

1. Every finite strong product of these graphs, repetitions
   allowed, has weighted independence number at most one with
   product weights.
2. There is a single minimal spectral point $`f`$ with
   $`f(X_i,a_i)\le1`$ for all $`i`$.

Multiplicativity gives one direction. Conversely impose on
$`g\in\Delta`$ all the constraints $`g(X_i[b])\le D`$ for
nonnegative integral vectors $`b`$ and positive integers $`D`$
such that $`b/D\le a_i`$. Every finite product of these blowups
has independence number at most the product of the corresponding
denominators. Indeed a code in such a product may be intersected
with independent random transversals, one uniformly chosen copy
per base vertex of positive multiplicity in each factor. The
projection is a code in the base graphs. Its expected weight with
product weights from the $`b`$'s equals the original code size.

Here is the compactness step for the resulting family of ordinary
inequalities $`g(U_\ell)\le d_\ell`$, omitting empty graphs.
If inconsistent, a finite subsystem of size $`r`$ satisfies
```math
       \min_{g\in\Delta}\max_{\ell\le r}
                    g(U_\ell)/d_\ell=1+\delta>1.
```
For $`n\ge1`$ choose $`D\ge2\max_\ell d_\ell^n`$. Let $`A_n`$
be the disjoint union of $`\lfloor D/d_\ell^n\rfloor`$ copies
of $`U_\ell^n`$ over this finite list. Expand all strong powers of
$`A_n`$ into disjoint unions. The mixed independence bounds yield
$`\Theta(A_n)\le\sum_\ell\lfloor D/d_\ell^n\rfloor d_\ell^n
\le rD`$. But all $`g\in\Delta`$ have
$`g(A_n)\ge D(1+\delta)^n/2`$, contradicting Zuiddam's theorem
for large $`n`$. Thus a common $`g`$ exists.

Take a minimal $`f\le g`$ and approximate each given weight from
below by rational weights. This proves the assertion. In particular
```math
                \Theta_a(X)=\min_{f\in\Delta_m}f(X,a)           \tag{2}
```
by applying the criterion to the single graph with its weights
divided by its capacity when positive. Here $`\Theta_a`$ is the
supremum over $`n`$ of the $`n`$-th root of the maximum total
product weight of an independent set in $`X^n`$. The zero case
is immediate.

## Spectral bounds on joint substitutions

We use the models, terms, layouts and recursions from the
[stationary transfer theorem](stationary-transfer.md#positions-and-slots)
and its [norm formula](stationary-transfer.md#one-norm-per-kind).
In particular $`G`$ is the physical graph, $`\omega`$ its positive
letter weights and $`t>0`$ the proposed lower bound. The weights
of partial words $`x`$ are
$`w_t(x)=\prod_{\ell:x_\ell\ne *}(\omega_{x_\ell}/t)`$.
For left kind $`j`$, use width $`k_j`$, role map $`e_j`$ and
slot graph $`F_j`$, the confusability graph on the admissible
partial words of that width.

Give $`\widetilde G`$, obtained by joining $`G`$ to the one-letter
graph on $`*`$, weights $`b(v)=\omega_v/t`$ and $`b(*)=1`$.
For any minimal spectral point $`f`$, the join identity
[Vrana, Proposition 4.3](https://arxiv.org/pdf/1903.01857v1)
applied to blowups gives
```math
 f(\widetilde G,b)=\max(1,f(G,\omega)/t)=:R.
```
For a kind $`j`$ of width $`k_j`$ and role map $`e_j`$, take
```math
 \|v\|_j=f\left(F_j,
      (w_t(x)|v_{e_j(x)}|)_x\right).
```
This is an absolute monotone norm since every role occurs.
The resulting balls satisfy the local inequalities for arbitrary
lists, by weighted independence and multiplicativity.

**Proposition.** For every class, deterministic policy and independent
companion vectors from these balls, the norm recursion satisfies
$`G^\pi_{i,\varnothing}\le R^{n_i}`$.

Take exact weights, since decreasing any term preserves the bound.
For each companion entry $`c`$, with prescribed kind $`j(c)`$, choose
a nonnegative vector $`v_c`$ on the unit sphere, increasing it
coordinatewise if needed. Write $`A_c`$ for the weighted graph in
the norm definition with this vector, so $`f(A_c)=1`$. The target
weighted graph is
```math
 Y=(\widetilde G,b)^{\boxtimes n_i}\boxtimes\boxtimes_c A_c ,
 \qquad f(Y)=R^{n_i}.
```

Recursively form a weighted graph of records at each left prefix
$`P`$. Its terminal summands are indexed by a layout ending at
$`P`$, a residual word and an actual word of each used right list
with the prescribed roles, subject to the retained terms.
Each summand is the product of $`A_c`$ over unused entries, with
weights multiplied by the residual word weight, all used list
word weights, and $`v_{c,e}`$ for each used companion of role $`e`$.
An empty product is a unit-weight vertex. Their disjoint union
has value $`M^\pi_{i,P}(v)`$.

Add by disjoint union one summand for each possible next kind $`j`$.
It is the lexicographic product of its slot graph with the
records at $`P\|(j,e_j(x))`$ as fiber over word $`x`$, multiplying
all weights in that fiber by $`w_t(x)`$. The substitution identity
gives exactly the norm of the vector of child values. Consequently
the value of the graph of records at the root is
$`G^\pi_{i,\varnothing}(v)`$.

Map every record into $`Y`$ by physically filling the position
and displaying each companion word, used or unused, in its own
additional factor. This preserves weight. To check separation,
consider two separated records. Until the first difference they
have the same left kinds and actual words. A first difference before
termination must be in whether to terminate, the next kind, or
a separated pair of words of the same next kind, by the disjoint
union and lexicographic rules.

If the layouts coincide, differing separated left words separate
in their actual aligned slot. With identical left words, distinct
terminal summands give distinct residual or used list words.
These separate in the physical position or an aligned companion
factor. Within one terminal summand separation occurs in an
unused companion. If the layouts differ, unconditional physical
separation suffices. A right witness gives different words of
the same right list. Their separating coordinate lies either in
the aligned physical slot or in one common companion factor.
For a left witness, all preceding tags must agree, and then
the witness requires aligned slots of the same kind but differing
roles. This cannot occur within the common sequence of actual
left words. A first difference in termination or kind rules it
out, while a first difference in same-kind words must itself be
at aligned slots for a left witness to be possible. In that case
the separated words already separate in the physical position.
Thus the map preserves separation, proving the proposition.

By the upper-bound part of the norm formula and (2),
```math
 R_*\le\min_{f\in\Delta_m}\max(1,f(G,\omega)/t)
         =\max(1,\Theta_\omega(G)/t).                           \tag{3}
```
This proves the rate bound independently of the stationary
counting argument, at the cost of spectral duality. No restriction
on the number of copies, routing of requests or policy law is
needed beyond those of the norm formula.

### Fractional right lists

There is an extension which no longer requires literal codes as
inputs on the right. Fix a minimal $`f`$ minimizing on
$`(G,\omega)`$. For each right list take any nonempty set of
partial words on its concatenated entries, with confusability
graph $`F`$. In each role pattern count a word $`x`$ with
weight $`\beta_x w_t(x)`$, where
```math
            \beta\ge0,\qquad f(\overline F,\beta)\le1 .
```
The original choice of an independent set with unit coefficients
is included. The same inequality (3) holds for the resulting
formal norm optimization. Thus a strict test with these data
can be used to prove $`\Theta_\omega(G)>t`$ if it succeeds for
every such minimizing point. Only the inequality is asserted
here for the fractional lists.

Indeed enlarge the coefficients to attain equality and append
one auxiliary weighted factor $`(\overline F,\beta)`$ to the target
$`Y`$ for each right key, even if its list data repeat. Whenever
unused, include
this graph also as a factor in that terminal summand of the
record graph. Whenever used with word $`x`$, display vertex
$`x`$ in the auxiliary factor. This contributes the prescribed
weight. Distinct used words of a common aligned list either already
separate at its actual entries or are adjacent in $`F`$ and hence
separate in the auxiliary factor. Everything else in the argument
is unchanged.

The coefficient condition is sharp for this form of auxiliary
separation. Let $`Y'`$ be an auxiliary weighted graph with
$`f(Y')=1`$, and allocate to each word $`x`$ an induced subgraph
$`Y'_x`$, requiring every vertex of $`Y'_x`$ separated from every
vertex of $`Y'_y`$ for edges $`xy`$ of $`F`$. Then
$`\beta_x=f(Y'_x)`$ satisfies the displayed bound by the
separation-preserving map from the lexicographic substitution of
the $`Y'_x`$ in $`\overline F`$ into $`Y'`$. Conversely the
one-vertex fibers in $`(\overline F,\beta)`$ realize every
coefficient vector meeting equality.

### Arbitrary local lists

Now keep fixed the original physical data, including finite
policy menus, sources and right lists. For the local lists
allow **all** codes on finite tuples of left kinds of common
depth, with repetitions allowed, product weights and all choices
of copies. Optimize over finite subsets of these lists. The norm
formula still gives this supremum, with its minimum attained.
The local constraints can be replaced by one common minimal
spectral point $`f_d`$ per depth $`d`$, satisfying
```math
       f_d\big(F_j,(w_t(x) z_{e_j(x)})_x\big)\le1
         \quad\text{for all kinds $`j`$ at depth $`d`$ and all
                        $`z\in K_j`$}.                           \tag{4}
```
Indeed the constraints say exactly that weighted independence
is at most one for every finite product of the indicated
weighted graphs, with a separate $`z`$ at each entry. Apply
simultaneous selection. The replacement holds for a given
family of balls with **all** list constraints, after taking
the limit below.

To justify the unrestricted minimum, truncate the available
lists to lengths at most $`m`$ and apply the finite norm theorem.
Their optimal rates increase to the desired supremum, since
every finite choice uses a bounded length. There is a common
finite upper bound on the rates. Choose every ball to be the
same sufficiently small nonnegative cube. For example choose
its side length at most $`1/\max_j\sum_{x\in V(F_j)} w_t(x)`$, so even the
sum over every word of a list is at most one. Singleton constraints
bound every coordinate of every feasible ball by a common $`M`$.

The minimizing gauges are also bounded above on every unit
coordinate vector. For each left type take a fixed
source path through it. The source score before taking the
length root is at least the weight of the path's positive
term times the product of the gauges of the corresponding
unit coordinate vectors along that path, by monotonicity.
Every such factor is at least $`1/M`$, and scores are uniformly
bounded. This proves the required upper bounds. All gauges thus
have a common Lipschitz bound by the triangle inequality.
A subsequence converges uniformly on each unit sphere to
absolute monotone norms, by taking limits first on a countable
dense set and using the Lipschitz bound. The balls converge as
well, since the gauges on the spheres are bounded away from zero.
All finite local inequalities pass to the limit, as does the
objective by continuity of the finite recursion on compact sets.
This proves the unrestricted norm minimum and attainment.

Any kind never used as a companion may be assigned the entire
nonnegative unit ball in (4). This preserves feasibility and
only decreases its gauge in the recursion. In particular, if
there are no companions one may replace every norm in the
formula by its spectral norm in (4), leaving an optimization over
just the common minimal point or points.

## What a disjoint union reveals about its minimizing points

Let $`X_1,\ldots,X_s`$ be nonempty graphs and put
$`\Lambda(w)=\Theta_w(A)`$, where $`A=\bigsqcup_i X_i`$ gives
weight $`w_i>0`$ to every vertex in the $`i`$-th summand.
More generally each $`X_i`$ can already carry positive weights
and $`w_i`$ scales them all. In the unweighted case with integral
$`w_i`$, the same capacity results from taking $`w_i`$ disjoint
copies of each $`X_i`$, by the spectral formula or by expanding
strong powers. Throughout, $`\Theta`$ and $`f`$ applied to weighted
graphs include their weights.

**Theorem.** The function $`\Lambda`$ is continuously differentiable.
Every point attaining the minimum in
```math
         \Lambda(w)=\min_{f\ {\rm minimal}}\sum_i w_i f(X_i)
```
has the same values $`c_i=f(X_i)=\partial_{w_i}\Lambda(w)`$
on all summands. For $`p_i=w_i c_i/\Lambda(w)`$ and every $`u>0`$,
```math
 \prod_i (u_i/w_i)^{p_i}
 \ \le\ \frac{\Lambda(u)}{\Lambda(w)}
 \ \le\ \sum_i p_i u_i/w_i .
```
Moreover, for $`n\ge1`$ with $`(n+1)p_i\ge1`$,
```math
 c_i\exp\!\left(-\frac{1-p_i}{np_i}\right)
 \ \le\ \frac{\Theta(X_i\boxtimes A^{\boxtimes n})}
                   {\Theta(A)^n}
 \ \le\ c_i ,
```
where $`A`$ here has the weights $`w`$. For ordinary graphs and
integral $`w`$, the ratio can again use the ordinary graph of
disjoint copies instead.

**Proof.** The function $`s\mapsto\log\Lambda(e^s)`$ is convex,
since for each nonempty code the log of its total weight is the
logarithm of a sum of exponentials of affine functions of $`s`$.
Divide by the length and take the supremum. For any minimizer
at $`w`$ the upper bound is immediate from its linear form.
Along $`u_i=w_i e^{th_i}`$, the log of this upper bound has
derivative $`p\cdot h`$ at $`t=0`$ and agrees there with the
convex log ratio. Hence the convex function has the same
derivative there, giving the lower bound. The two smooth bounds
have matching first derivatives, which proves differentiability
and identifies every minimizing vector. Continuity of the
derivative follows since on compact subsets the two bounds give
uniform quadratic error. Each partial derivative is the local
uniform limit of continuous difference quotients.

In particular every minimal point $`g`$ satisfies
```math
               \prod_i (g(X_i)/c_i)^{p_i}\ge1 ,
```
by taking $`u_i=w_ic_i/g(X_i)`$ and bounding $`\Lambda(u)`$
above by $`g`$. This also gives the exact product formula
$`\Theta(\boxtimes_i X_i^{\boxtimes m_i})=\prod_i c_i^{m_i}`$
whenever the $`m_i`$'s are integral and proportional to $`p`$.

For a quantitative converse let $`l_i\ge0`$ be integers,
$`L=\sum_i l_i`$ and $`n\ge1`$. Suppose
$`q_i=((n+L)p_i-l_i)/n\ge0`$ for all $`i`$.
Writing $`z_i=g(X_i)/c_i`$, the weighted arithmetic-geometric
mean inequality gives
```math
 \left(\prod_i z_i^{l_i}\right)
 \left(\sum_i p_i z_i\right)^n
 \ \ge\ e^{-nD(q\|p)}\prod_i z_i^{(n+L)p_i}
 \ \ge\ e^{-nD(q\|p)}.
```
Here $`D(q\|p)=\sum_{i:q_i>0}q_i\log(q_i/p_i)`$. For the first
inequality use only the terms with $`q_i>0`$, with averaging
weights $`q_i`$. Taking the minimum over minimal $`g`$ gives
```math
 e^{-nD(q\|p)}\le
 \frac{\Theta(A^{\boxtimes n}\boxtimes
            \boxtimes_i X_i^{\boxtimes l_i})}
 {\Lambda(w)^n\prod_i c_i^{l_i}}\le1 .
```
The upper bound is from the original minimizer. Taking $`l_i=1`$
at a single index and zero elsewhere, and using
$`D(q\|p)\le\sum_j(q_j-p_j)^2/p_j=(1-p_i)/(n^2 p_i)`$,
proves the stated estimate. With fixed $`p`$, every additional
product of $`o(\sqrt n)`$ summands is therefore recovered up
to vanishing relative error, uniformly in its composition.

Finally, every finite code in $`A^{\boxtimes n}`$ has mass
in component type $`k`$, divided by $`\Lambda(w)^n`$, at most
```math
        \binom n{k_1,\ldots,k_s} \prod_i p_i^{k_i}.
```
For each fixed component sequence, apply $`f`$ to the product
of the indicated summands. Thus in any code sequence of optimal
exponential rate, a word sampled proportionally to its weight
has component frequencies approaching $`p`$ in probability, by
the multinomial exponential concentration bound.

### A seven-cycle calculation

In fact let $`X=C_q`$, $`Y=\overline{C_q}`$ for any odd
$`q\ge5`$. Set
```math
 a=\frac1{2\cos(\pi/q)},\qquad b=1+2a,\qquad
 \lambda=q/b,\qquad A=X\sqcup(\lambda/b)Y .
```
The coefficient scales vertex weights. Then
```math
  \Theta(A)=2\lambda,\qquad
  \lambda e^{-1/n}\le \frac{\Theta(X\boxtimes A^n)}{(2\lambda)^n}
                       \le \lambda .                            \tag{5}
```
Indeed all spectral points satisfy $`f(X)f(Y)\ge q`$ by
the diagonal independent set. A common minimal point with
values $`\lambda,b`$ exists by simultaneous selection. To
check this directly use two real symmetric matrices
```math
 B=I+a A(X),\qquad
 C_{ij}=\frac{1+2a\cos(\pi(q-1)(i-j)/q)}b ,
```
where $`A(X)`$ is the adjacency matrix. Both have diagonal one
and vanish on separated pairs in the respective graph. The
Fourier eigenvalues $`1+2a\cos(2\pi j/q)`$ of $`B`$ give
$`B\succeq J/\lambda`$, and the cosine in $`C`$ is the Gram
matrix of unit vectors on a circle, so $`C\succeq J/b`$.
Any tensor product of these matrices restricts to an identity
on a code and dominates the corresponding tensor product of
the two constant lower bounds. Testing on the all-ones vector
gives the required mixed independence inequalities.
The arithmetic-geometric mean now gives the minimum
$`2\lambda`$ on $`A`$, with $`p=(1/2,1/2)`$. This proves (5).

In particular the derivative with respect to the first coefficient
is exactly the Lovász bound when $`q=7`$. The auxiliary copies of
$`A`$ in (5) are essential to this conclusion. We obtain no
corresponding lower bound $`\lambda`$ on $`\Theta(C_7)`$.

### Sharpness

Use the [binary complementary pair](algebraic-values.md#the-binary-pair)
of dimension ten. Its polynomial formula gives
```math
       \Theta(P(X,Y))=\min_{10\le t\le32}P(t,512/t).
```
Set $`A=2X+Y`$, where addition denotes disjoint union.
Then $`\Theta(A)=64`$, with minimizer $`t=16`$.
Indeed by simultaneous selection and the mixed independence formula in that
manuscript there is a common minimal point with values
$`16,32`$. The diagonal forces every minimizing pair to have
these values, so $`p=(1/2,1/2)`$ again for the two summands
with coefficients $`2,1`$.
For $`n\ge3`$, $`t(2t+512/t)^n`$ is minimized on the interval
at $`16\sqrt{(n-1)/(n+1)}`$. Consequently
```math
 \frac{\Theta(X\boxtimes A^n)}{16\cdot64^n}
  =\left(\frac{n-1}{n+1}\right)^{1/2}
    (1-n^{-2})^{-n/2}
  =1-\frac1{2n}+O(n^{-2}).
```
This attains the divergence lower bound exactly and proves
sharpness of the order $`1/n`$.

## Minimal points via a regularized complementary bound

Let $`f`$ be **any** spectral point, without assuming lexicographic
multiplicativity. For a nonempty finite graph $`X`$ and
nonnegative vertex weights $`w`$, put
```math
 L_f(X,w)=\sup_{K\ne\varnothing}
       \frac{\alpha_{w\otimes\mathbf1}(X\boxtimes K)}{f(K)}.
```
With the previous independent blowup convention,
```math
 L_f(X,w)=\sup_{0\ne a\in\mathbb Z_{\ge0}^{V(X)}}
                     \frac{\sum_x w_xa_x}{f(\overline X[a])}.     \tag{6}
```
Indeed in any independent set $`C`$ of $`X\boxtimes K`$ each
fiber $`C_x`$ is independent in $`K`$, and all vertices of $`C_x`$
are separated from all vertices of $`C_y`$ whenever $`x,y`$ are adjacent in $`X`$. Thus putting
$`a_x=|C_x|`$ gives a separation-preserving map
$`\overline X[a]\to K`$. Conversely take $`K=\overline X[a]`$
and use all pairs of a vertex and one of its copies.

**Theorem.** With product weights,
```math
 \lim_{n\to\infty}L_f(X^{\boxtimes n},w^{\otimes n})^{1/n}
  =\sup_{n\ge1} L_f(X^{\boxtimes n},w^{\otimes n})^{1/n}
  =\min_{\substack{g\le f\text{ pointwise}\\g\text{ minimal}}}
                                        g(X,w).                 \tag{7}
```
Thus $`f`$ is minimal exactly when the left side at unit
weights equals $`f(X)`$ on every nonempty graph $`X`$.

**Proof.** Product codes and multiplicativity of $`f`$ give
supermultiplicativity of $`L_f`$, so the limit exists and
equals the supremum. If $`g\le f`$ is minimal, weighted
multiplicativity gives
```math
 \alpha_{w\otimes\mathbf1}(X\boxtimes K)
 \le g(X,w)g(K)\le g(X,w)f(K).
```
Applying this also to all powers gives one inequality.

Let $`s`$ denote the supremum on the left, positive unless
$`w=0`$, in which case the theorem is immediate. Apply simultaneous
selection to the weighted graph $`(X,w/s)`$ together with
$`(Y,\mathbf1/f(Y))`$ for every nonempty finite $`Y`$.
For a product containing $`n`$ copies of the former and with
all other factors forming $`K`$, the weighted independence number
is at most one by
```math
 \alpha_{w^{\otimes n}\otimes\mathbf1}(X^{\boxtimes n}
                             \boxtimes K)
 \le L_f(X^{\boxtimes n},w^{\otimes n})f(K)\le s^n f(K).
```
For $`n=0`$ use $`\alpha(K)\le f(K)`$.
Thus there is one minimal spectral point $`g`$ satisfying
$`g\le f`$ and $`g(X,w)\le s`$, as claimed. The characterization
follows because any strict domination is strict on some graph.

For lexicographically multiplicative $`f`$, formula (6) becomes
```math
 L_f(X,w)=\max_{a\ge0:\ f(\overline X,a)\le1}w\cdot a
```
by homogeneity and rational approximation. For unit weights this
is Vrana's complementary function from [Definition 4.6](https://arxiv.org/pdf/1903.01857v1).
Indeed for a positive vector $`a`$, weighted evaluation gives
$`\log_2 f(\overline X,a)=\max_P[F(\overline X,P)+
\sum_x P_x\log_2 a_x]`$, with $`F`$ the logarithmic probabilistic
refinement. The entropy identity for $`\log_2\sum_x a_x`$
therefore gives
```math
 \log_2 L_f(X,\mathbf1)
 =\sup_P\big(H_2(P)-F(\overline X,P)\big).
```
To justify the last equality, take the supremum over both $`P`$
and $`a>0`$ in either order. The infimum over real vectors
$`z=\log_2 a`$ of $`\log_2 f(\overline X,2^z)-P\cdot z`$
recovers $`F(\overline X,P)`$ by separating its closed concave
hypograph. Here $`H_2`$ is entropy in bits. The same argument
adds $`\sum_x P_x\log_2 w_x`$ for positive weights.

## Strong and disjunctive powers become dual on types

Use base-two logarithms in this section. Let $`T_P`$ denote the
type with counts $`nP_x`$, $`X_{n,P}=X^{\boxtimes n}[T_P]`$ the
induced subgraph on the type
and $`F_g`$ the logarithmic probabilistic refinement of the
spectral point $`g`$. Then for any spectral point $`f`$,
uniformly in the length-$`n`$ types,
```math
 \frac1n\log L_f(X_{n,P},\mathbf1)=
       \min_{g\le f,\ g\text{ minimal}} F_g(X,P)+o(1).           \tag{8a}
```
In particular, for every **minimal** $`f`$,
```math
 \frac1n\log f((\overline X)^{\vee n}[T_P])
                         =H(P)-F_f(X,P)+o(1),                 \tag{8b}
```
where $`\vee`$ denotes the disjunctive product (adjacency in at
least one factor). Consequently
```math
 \lim_{n\to\infty} f(Y^{\vee n},w^{\otimes n})^{1/n}
                       =L_f(Y,w)                              \tag{8c}
```
for every minimal $`f`$ and every fixed weight vector. Thus the
complementary function regularizes back to a minimal point on
strong powers, and a minimal point regularizes to its complementary
function on disjunctive powers.

### Proof

Let $`d=|V(X)|`$ and $`A(a)=L_f(X_{n,a/n},\mathbf1)`$ for
integer counts of total $`n`$, setting $`A(0)=1`$.
This is a monotone, subadditive
quantity on vertex partitions, by its definition as a supremum
of normalized independence numbers with arbitrary auxiliary
graphs. It is supermultiplicative under concatenating counts,
since concatenation embeds the strong product of the two type
graphs as an induced subgraph of the larger one. Thus for
rational $`P`$ the logarithms divided by length have a limit
along admissible multiples.

If $`c_x=\min(a_x,b_x)`$ and $`h=n-|c|`$, project away the
excess positions of each word of type $`a`$ to obtain type
$`c`$. Partition by deleted indices and letters. Each part is
isomorphic to an induced subgraph on type $`c`$. Conversely
one may append a fixed suffix. Hence
```math
 A(c)\le A(a)\le\binom nh d^h A(c).
```
This also holds for any spectral point in place of $`L_f`$.
For counts of equal total, comparison in both directions gives
uniform continuity of the rational limiting function with
modulus $`h_2(\delta)+\delta\log d`$ for total variation
distance $`\delta`$, where $`h_2`$ is binary entropy.
For an arbitrary length $`n`$ and a fixed rational probability
vector, pad a composition of the largest admissible length
at most $`n`$ by a fixed suffix of bounded length. The same
inequality shows that padding changes the logarithm by
$`O(\log(n+1))`$. Finite rational nets then give uniform
convergence to a continuous function $`D(P)`$ on the simplex.
Concavity follows by concatenating rational types and using
continuity. For $`g`$ spectral this limit is $`F_g(X,P)`$,
by the definition with shrinking type neighborhoods and the
polynomial number of types.

At weights $`w=2^z`$, partition by type and use the polynomial
number of types to obtain
```math
 \lim_n\frac1n\log L_f(X^{\boxtimes n},w^{\otimes n})
             =\max_P (D(P)+P\cdot z).
```
The same identity for a minimal point $`g`$ reads
$`\log g(X,2^z)=\max_P(F_g(X,P)+P\cdot z)`$.
By (7) and separation of closed concave hypographs,
```math
 D(P)=\inf_z\left(\min_{g\le f,\ g\text{ minimal}}\log g(X,2^z)
                           -P\cdot z\right)
     =\inf_{g\le f,\ g\text{ minimal}}F_g(X,P).
```
This infimum is attained. For rational $`P`$, $`F_g(X,P)`$
is lower semicontinuous in $`g`$ as a supremum of continuous
normalized evaluations on exact type graphs. The modulus above
is independent of $`g`$, giving lower semicontinuity for real
$`P`$ by uniform approximation. Minimize over the compact set
of all spectral points dominated by $`f`$, then take a minimal
point dominated by a minimizer. This proves (8a).

For lexicographically multiplicative $`f`$, the dual norm
formula and averaging over automorphisms give
$`L_f(A,\mathbf1)=|V(A)|/f(\overline A)`$ for every
vertex-transitive graph $`A`$. Apply this to $`X_{n,P}`$,
which is transitive by coordinate permutations. Its complement
is $`(\overline X)^{\vee n}[T_P]`$. Hence (8a) and the
multinomial estimate prove (8b) for minimal $`f`$.
Partitioning the disjunctive power into types and using (8b)
with $`X=\overline Y`$ gives the logarithm of (8c) as
```math
      \max_P\left(H(P)-F_f(\overline Y,P)+P\cdot\log w\right).
```
This is exactly the formula for $`\log L_f(Y,w)`$ above.
When some weights vanish, restrict first to the positive support.
For identically zero weights (8c) holds directly.

## A canonical sequence of auxiliary graphs

Return to the ratio in (1). The following gives a capacity
analogue of [Alipour, Gohari and Taziki, Theorem 5](https://arxiv.org/pdf/2307.06155v5).
Here square brackets with a set of vertices denote restriction,
and those with a vector of multiplicities an independent blowup.

For finite nonempty graphs $`X,Y`$, with $`q=|V(X)|`$, consider
```math
 R(X,Y)=\sup_K\frac{\Theta(X\boxtimes K)}{\Theta(Y\boxtimes K)},
 \qquad
 D_n=\sup_K\frac{\alpha(X^{\boxtimes n}\boxtimes K)}
                     {\Theta(Y^{\boxtimes n}\boxtimes K)} .
```
All auxiliary graphs are finite and nonempty. Then
```math
 R(X,Y)=\lim_n D_n^{1/n}=\sup_n D_n^{1/n}.
```
Indeed replacing one factor of $`X`$ at a time bounds $`D_n`$
above by $`R(X,Y)^n`$. Conversely test $`D_n`$ on
$`K^{\boxtimes n}`$ for any fixed $`K`$, take roots and pass
to the limit.

For vertex-transitive $`X`$, the exact finite
formula is
```math
 D_n=\frac{q^n}{\Theta\big(Y^{\boxtimes n}\boxtimes
                                (\overline X)^{\vee n}\big)} .
```
There is also a canonical limit formula without transitivity.
Let $`T`$ run over the type classes of $`V(X)^n`$, and set
```math
 M_n=\max_T\frac{|T|}{\Theta\big(Y^{\boxtimes n}\boxtimes
                                  (\overline X)^{\vee n}[T]\big)}.
```
Then $`M_n\le D_n\le(n+1)^q M_n`$, so
$`R(X,Y)=\lim_n M_n^{1/n}=\sup_n M_n^{1/n}`$.

**Proof.** By the independent-fiber argument of (6),
```math
 D_n=\sup_{a\ne0}
  \frac{\sum_x a_x}{\Theta\big(Y^{\boxtimes n}\boxtimes
                           (\overline X)^{\vee n}[a]\big)},
```
where $`[a]`$ denotes independent blowup by nonnegative integral
multiplicities. This follows since $`\Theta`$ is monotone under
maps preserving separation.

If $`Z`$ is vertex-transitive, then for all $`W`$
```math
 \Theta(W\boxtimes Z[a])\ge
    \frac{\sum_x a_x}{|V(Z)|}\Theta(W\boxtimes Z).
```
Indeed take an independent set in a strong power of
$`W\boxtimes Z`$, apply independent uniform automorphisms in
every $`Z`$ coordinate, and lift each word to all its copies.
The expected size is multiplied by the stated factor raised
to the length of the power. This proves the inequality and
thus the transitive formula by taking all multiplicities one.

For arbitrary $`X`$, restrict to each type $`T`$ separately.
Coordinate permutations act transitively there. Consequently
the denominator for $`a`$ is at least
```math
    \frac{\sum_{x\in T}a_x}{|T|}\,
    \Theta\big(Y^{\boxtimes n}\boxtimes
                        (\overline X)^{\vee n}[T]\big).
```
Sum the resulting upper bounds for the contributions to the
ratio over at most $`(n+1)^q`$ types. Choosing one copy of the
vertices of a single type gives the reverse bound.

### Attainment away from the trivial factor

The question at the end of [Alipour, Gohari and Taziki,
§4.1](https://arxiv.org/pdf/2307.06155v5#page=13) asks about
nontrivial maximizers of $`R`$. Here is a sufficient condition.
If $`X`$ is vertex-transitive and
$`\Theta(Y\boxtimes\overline X)=\alpha(Y\boxtimes\overline X)`$,
then
```math
       R(X,Y)=\frac{q}{\alpha(Y\boxtimes\overline X)}
```
and $`K=\overline X`$ attains the maximum. The diagonal code
gives the lower bound at that $`K`$, while the relative fractional
independence number gives the upper bound by their Theorem 5.
Alternatively, repeat the proof for $`D_1`$ with independence
in the denominator. The averaging step then uses just one copy.

Take $`X`$ and $`Y=\overline X`$ from the
[binary pair](algebraic-values.md#the-binary-pair) in dimension
six. We obtain $`R(X,Y)=32/4^2=2`$ at $`K=Y`$, strictly greater
than $`\Theta(X)/\Theta(Y)=6/4`$. Thus even the maximizing
**value** can require a nontrivial factor.

### A one-step formula for vertex-transitive graphs

When $`X`$ is vertex-transitive we also have
```math
 R(X,Y)=q\sup_K
          \frac{\Theta(K)}{\Theta(Y\boxtimes(\overline X\vee K))}
       =q\sup_{n\ge1}\frac{Q_{n-1}}{Q_n},
 \qquad Q_n=\Theta(Y^n\boxtimes(\overline X)^{\vee n}),\
 Q_0=1.                                                         \tag{9}
```
Indeed, for any $`X`$ on $`q`$ vertices, the coding inequality
```math
         \Theta(X\boxtimes(\overline X\vee K))\ge q\Theta(K)
```
holds. Pair every word $`x\in V(X)^n`$ with each codeword $`y`$
in $`K^n`$, and send $`(x,(x,y))`$. If the first words fail
to separate, their letters are equal or separated in
$`\overline X`$ at every position. Different codewords $`y,y'`$
then guarantee separation in the disjunctive product. If those
codewords agree but $`x\ne x'`$, use any position of disagreement.

This bounds the first supremum in (9), after multiplication by
$`q`$, by $`R(X,Y)`$. In this supremum now take
$`K=Y^{n-1}\boxtimes(\overline X)^{\vee(n-1)}`$ with
zeroth powers $`K_1`$. Its denominator is at most $`Q_n`$
since $`\overline X\vee K`$ contains
$`Y^{n-1}\boxtimes(\overline X)^{\vee n}`$ as a spanning
subgraph. Finally the geometric mean of the first $`n`$
successive ratios $`Q_{j-1}/Q_j`$ is $`Q_n^{-1/n}`$.
Its limit is $`R(X,Y)/q`$ by the transitive formula for $`D_n`$.
This proves (9).

### A strict pentagon example

Let $`X=C_5`$, $`Y=K_1`$, $`Z=(\overline X)^{\vee3}`$.
Then
```math
   \Theta(X\boxtimes Z)=25>11\sqrt5
   \ge\Theta(X)\Theta(Z),\qquad R(X,K_1)\ge25/11 > \sqrt5 .
```
In particular there are minimal spectral points with value
strictly **above** the Lovász number on $`C_5`$.

First $`\Theta(X)=\sqrt5`$ by the pentagon code and the two
matrix bounds used in (5). Also
$`\Theta((\overline X)^{\vee2})=5`$. For the lower bound, send
any word $`u_1,\dots,u_{n-1}`$ over $`\mathbb Z/5`$, padded by
$`u_0=u_n=0`$, as $`(u_i,2u_{i-1})_{i=1}^n`$.
To avoid separation at the first difference that difference
must be $`\pm2`$. Every following difference must again be
$`\pm2`$, impossible at the padding. Thus there are $`5^{n-1}`$
messages. The upper bound follows since disjunctive powers contain
strong powers as spanning subgraphs. The coding inequality in
(9) now gives the lower bound 25, and the same spanning-subgraph
comparison gives its matching upper bound since the pentagon
is self-complementary.

Finally $`\Theta(Z)\le11`$ by
[Mergen, 6 December 2026, eleven-frequency construction](https://www.gokhanmergen.com/agentic-information-theory/papers/graph-entropy-subadditivity-disproof.html).
Here is a direct verification with a translated determinant
support. In characteristic two use a primitive fifth root of unity
$`\zeta`$ and put $`z_i=\zeta^{x_i-y_i}`$ for vertices $`x,y`$.
Take the matrix with entries
```math
         \sum_{a=0}^4(z_1z_2z_3)^a+
         c\det[z_i^{j-1}]_{1\le i,j\le3}.
```
Its rank is at most eleven by expansion into characters. Choose
$`c`$ to make the determinant term one on permutations of
$`(1,\zeta,\zeta^{-1})`$, possible by the Vandermonde formula
and characteristic two. For separated pairs in $`Z`$ all
differences are $`0,\pm1`$, with at least one nonzero. The
first term is one precisely when the differences sum to zero,
here requiring one of each. The second term agrees. The
diagonal entries are one, so tensor powers restrict to identities
on codes, proving the bound.

# Local product tests via projection onto edge unions

[Back to the collection overview](../README.md)


We prove Frankl's union-closed sets conjecture under a local
hypothesis on the generators. There is no fixed upper bound on the
number of generators through a point. For example, when each point
occurs at most $`r`$ times, it suffices under ordinary counting that
each generator have $`1+\lceil 2^r\ln(2r-2)\rceil`$ points whose lists
of other generators are pairwise disjoint, for $`r\ge2`$.

The representation by all generators contained in the sampled union
also occurs in [Davis26](../references.md), which uses independent
sampling and conditional probability bounds for linear uniform
generators of size at least fifteen with three occurrences per point.
That result gives a lower bound at each point. Here we compare the
uniform or weighted law directly with the largest union of edges in
an independent sample, and bound the number of obstructed deletions.

Let $`A_1,\ldots,A_n`$ be a finite nonempty list of nonempty finite sets,
let $`\mathcal F`$ consist of their distinct unions including the empty
union, and put $`C(Y)=\{i:A_i\subseteq Y\}`$. Let $`Y`$ have probability
law $`\nu`$ on $`\mathcal F`$ satisfying
```math
\rho^{|C(Y')\setminus C(Y)|}\nu(Y')\le\nu(Y)\le\nu(Y')
 \qquad(Y\subseteq Y',\quad Y,Y'\in\mathcal F)                \tag{1}
```
for some $`0<\rho\le 1`$. Set $`\theta=\rho/(1+\rho)`$. The ordinary
uniform case has $`\rho=1`$, $`\theta=1/2`$.

Write $`V=[n]`$ and for each point $`p`$ in the union of the generators put
```math
E_p=\{i:p\in A_i\},\qquad J_{ip}=E_p\setminus\{i\}\quad(i\in E_p).
```
At each $`i`$ choose a probability distribution $`a_{ip}`$ on the points of
$`A_i`$, and set
```math
c_i=\max_{j\ne i}\sum_{p\in A_i\cap A_j}a_{ip},
 \qquad t_i=\max_{p\in A_i}|J_{ip}|.
```
A maximum over no indices is zero. For $`B\subseteq V\setminus\{i\}`$
call $`p\in A_i`$ available at $`i`$ if $`J_{ip}\subseteq B`$. Write
```math
K_i(B)=
 \begin{cases}
  \big|\bigcap_{p\text{ available at }i}J_{ip}\big|,
        &\text{if at least one point is available},\\
  t_i, &\text{otherwise}.
 \end{cases}
```
For each $`j\ne i`$, let $`B_{ij}`$ consist of independent bits with mean
$`\theta`$ on $`V\setminus\{i,j\}`$ with $`j`$ kept absent, and put
$`\kappa_i=\max_{j\ne i}\mathbb E K_i(B_{ij})`$. For the theorem below one may instead take this
maximum over $`j`$ meeting $`i`$ at a point of positive $`a_{ip}`$.

**Theorem.** Suppose $`c_i<1`$ and $`\kappa_i\le2(1-c_i)`$ at every $`i`$.
Then some point belongs to $`Y`$ with probability at least $`1/2`$.
More precisely, with
```math
b_i=\sum_{p\in A_i}a_{ip}\Pr(i\notin C(Y),\ J_{ip}\cap C(Y)\ne\varnothing)
```
one has
```math
\sum_{i=1}^n\sum_{p\in A_i}a_{ip}\big(\Pr(p\in Y)-1/2\big)
 \ge\sum_{i=1}^n\left(1-\frac{\kappa_i}{2(1-c_i)}\right)b_i.    \tag{2}
```

## A comparison on edge unions

Consider any finite hypergraph on $`V`$, allowing isolated vertices and
empty edges. Call the unions of edges admissible. Let $`w`$ be a probability
law on the admissible sets with
```math
w(T)\ge\rho^{|T\setminus S|}w(S)
 \quad\text{for admissible }S\subseteq T.                      \tag{3}
```
If $`B`$ is an independent $`\theta`$-sample of $`V`$, its largest admissible
subset is
```math
P(B)=\bigcup_{E\subseteq B,\ E\text{ an edge}}E.
```
We claim that $`w`$ stochastically dominates the law $`\mu`$ of $`P(B)`$.

Indeed
```math
\mu(S)=(1-\theta)^{|V|}\rho^{|S|}a(S),\qquad
 a(S)=\sum_{L\subseteq V\setminus S:\ P(S\cup L)=S}\rho^{|L|}.
```
Here $`a(S)\ge1`$ and $`a`$ is decreasing on admissible sets. If admissible
$`S\subseteq T`$ and $`L`$ contributes to $`a(T)`$, then no edge contained
in $`S\cup L`$ can meet $`L`$, since it would be contained in $`T\cup L`$.
Thus $`L`$ also contributes to $`a(S)`$. It follows from (3) that $`w/\mu`$
is increasing. The map $`P`$ is increasing, so increasing functions of
$`P(B)`$ have nonnegative covariance by the product correlation inequality
(obtained by conditioning on one bit and inducting). Apply this to
$`w/\mu`$ and any increasing test function, proving the claim.

Take now the hypergraph with edges $`E_p`$. As in the [three-occurrence
argument](three-generators.md#counting-on-the-generator-set), $`Y\mapsto S=V\setminus C(Y)`$ is an order-reversing bijection
onto the admissible sets, with $`p\notin Y`$ iff $`E_p\subseteq S`$.
The law $`w`$ of $`S`$ is antitone and satisfies (3) by (1).

For distinct $`i,j`$ and any $`L\subseteq V\setminus\{i,j\}`$ we have
```math
\mathbb E[K_i(S\setminus\{i\})\mid i\in S,\ j\notin S,\ L\subseteq S]
 \le \mathbb E K_i(B_{ij})                                     \tag{4}
```
whenever the conditioning has positive probability. To see this, work
on $`V\setminus\{i,j\}`$ with the edges $`E_p\setminus\{i\}`$ for
$`j\notin E_p`$. Among the admissible sets $`T`$ of this new hypergraph,
the possible values of $`S\setminus\{i\}`$ under the conditioning are
those with $`L\subseteq T`$ and at least one available point at $`i`$.
Indeed these conditions are necessary, and lifting the edges covering
$`T`$ back to original edges and using an available point covers
$`T\cup\{i\}`$. This support condition is increasing. Hence the
conditioned weights, proportional there to $`w(T\cup\{i\})`$ and zero
elsewhere, satisfy (3) on the new hypergraph. The comparison applies
to the decreasing function $`K_i`$. Every set $`J_{ip}`$ avoiding $`j`$ is
itself an edge of the new hypergraph, so its containment in $`P(B_{ij})`$
is equivalent to containment in $`B_{ij}`$. This proves (4).

## Counting deletions

In this section write $`K_i=K_i(S\setminus\{i\})`$.
For each $`p`$ with $`a_{ip}>0`$ partition the event
$`\{i\in S,\ J_{ip}\nsubseteq S\}`$ by the first missing member $`j`$ in a
fixed ordering of $`J_{ip}`$. Each positive-probability part has the
form in (4). Therefore
```math
\mathbb E\bigg[1_{i\in S}K_i
       \sum_{p\in A_i}a_{ip}1_{J_{ip}\nsubseteq S}\bigg]
 \le\kappa_i b_i .
```
If $`i\in S`$ and $`K_i>0`$, all available points at $`i`$ lie in $`A_j`$ for
some $`j\ne i`$, so their total $`a_{ip}`$ mass is at most $`c_i`$. Thus
```math
(1-c_i)\mathbb E[1_{i\in S}K_i]\le\kappa_i b_i.                \tag{5}
```

Put $`\delta_j=\Pr(j\in S)-1/2`$ and call $`j\in S`$ blocked if
$`S\setminus\{j\}`$ is inadmissible. Deleting an unblocked $`j`$ injects
its states into those missing $`j`$, with weights nondecreasing by
antitonicity. Thus $`2\delta_j`$ is at most the probability that $`j`$ is
blocked. Any blocked deletion leaves some $`i\ne j`$ in $`S`$ such that
every available point at $`i`$ belongs to $`A_j`$. For fixed $`i\in S`$
there are exactly $`K_i`$ vertices $`j\ne i`$ with this property. Hence
```math
2\sum_j\delta_j\le\sum_i\mathbb E[1_{i\in S}K_i].
```
Since $`\Pr(p\in Y)-1/2=-\delta_i+\Pr(i\in S,J_{ip}\nsubseteq S)`$
for $`p\in A_i`$, averaging at each $`i`$, summing and using (5) proves (2).

## Two sufficient conditions

At a vertex with a private point choose it with probability one, giving
$`c_i=\kappa_i=0`$. At other vertices either of the following tests will
suffice. They may be used at different vertices in the same instance.

**Disjoint sets of other generators.** Suppose $`|E_p|\le r`$ for all
points with $`r\ge2`$, and write $`t=r-1`$. Suppose $`i`$ has $`M\ge2`$
points whose sets $`J_{ip}`$ are pairwise disjoint. Choose the uniform
distribution on them, so $`c_i\le1/M`$. For any $`j`$ at least $`M-1`$ of
the sets avoid $`j`$. Their availabilities are independent with
probabilities at least $`\theta^t`$, and two available ones force $`K_i=0`$.
Thus
```math
\kappa_i\le t\Pr(\operatorname{Bin}(M-1,\theta^t)\le1).
```
It suffices for this upper bound to be at most $`2(1-1/M)`$. In
particular one may take
```math
M=1+\big\lceil 2\theta^{-t}\ln(2t)\big\rceil .
```
Indeed for $`X\sim\operatorname{Bin}(M-1,\theta^t)`$ we have
$`\Pr(X\le1)\le2\mathbb E 2^{-X}=2(1-\theta^t/2)^{M-1}\le1/t`$.

To ensure these $`M`$ points it suffices to have some distribution on
$`A_i`$ placing mass at most $`1/(t M)`$ on any $`A_i\cap A_j`$ for $`j\ne i`$.
Each successive choice excludes mass at most $`t/(t M)`$ from further
choices.

**Coverage probability.** For $`0<q<\theta`$, write $`u_{ij}(q)`$ for the
probability that no point at $`i`$ is available under the independent
$`q`$-sample with $`j`$ fixed absent. Then
```math
\kappa_i\le
 \left(t_i+\frac1{\ln(\theta/q)}\right)\max_{j\ne i}u_{ij}(q).   \tag{6}
```
In fact for a sample of rate $`s`$ under this fixing, the expectation
of $`K_i`$ is $`t_i u_{ij}(s)-s u'_{ij}(s)`$. If some point is available,
$`K_i`$ counts exactly the present bits whose deletion removes the last
available point. The expected number of such bits is $`-s u'_{ij}(s)`$,
by differentiating the product probability one coordinate at a time.
This expectation of $`K_i`$ is decreasing in $`s`$ by coupling. Averaging
with probability density $`1/(s\ln(\theta/q))`$ over $`q\le s\le\theta`$
yields (6).

For example, suppose $`t_i\ge1`$, take $`q=\theta\exp(-1/t_i)`$, and
assume the probability of no available point with no fixing at rate $`q`$
is at most $`(1-q)/(2t_i)`$. By conditioning on any one absent bit,
$`u_{ij}(q)\le1/(2t_i)`$, so $`\kappa_i\le1`$. The probability of no
available point at rate $`1/2`$ is strictly below $`1/2`$. With positive
probability a random half-selection and its complement each contain a
set $`J_{ip}`$. Choose the corresponding two points with probability
$`1/2`$ each, giving $`c_i\le1/2`$ as required.

## Each point in a linear family

Suppose the generators have size $`k\ge3`$, every point belongs to exactly
$`r\ge2`$ generators, and two distinct generators intersect in at most
one point. Use any law satisfying (1) of the local product argument,
including ordinary counting with the empty union. Let $`\theta`$ be as
there. Put
```math
q=1-\theta^{r-1},\quad D=k(r-1),\quad c=q^{k-1},
 \qquad m=[1+(1-c)^D]^{-1}.
```
Every point has frequency at least $`1-m^r`$. Two stronger bounds follow
below. Under ordinary counting, for $`r=3`$ these imply

* frequency above $`0.502`$ for every point when $`k\ge9`$,
* frequency at least $`0.508`$ for every point when $`k\ge10`$,
* frequency at least $`0.818`$ for every point when $`k\ge15`$.

For comparison, the linear-family result in [Davis26](../references.md), “Counting by
canonical generator selections for large generators”, gives $`0.657`$ at
each point for $`r=3`$ and $`k\ge15`$ under ordinary counting. Its separate
girth result treats smaller sizes with additional hypotheses.
In this overlapping regime the present local-product bound is $`0.818`$.
Indeed, linearity ensures that each of the $`k`$ points of a generator has a list
of two other generators disjoint from the lists at its other points. Thus the
local-product result improves Davis's pointwise bound for linear
$`k`$-uniform, three-occurrence systems when $`k\ge15`$.

### Conditioning on present vertices

We work in the dual hypergraph on generator vertices, writing $`S`$ for
the random admissible set. Each vertex has degree $`k`$ and has $`D`$
neighbors, partitioned into $`k`$ disjoint groups of size $`r-1`$ by
the incident edges.

We use this consequence of the local product comparison. Impose a
union-closed restriction on the admissible states, containing the
empty set, then require arbitrarily many vertices $`A`$ to be present.
Suppose this conditioning has positive probability. Regard **all**
states allowed by the first restriction as edges, and project those
edges by removing $`A`$. As in the proof of (4) of the local product
argument, the conditioned weights on projected admissible sets
satisfy (3). Indeed lifting to a state containing $`A`$ requires that
the vertices of $`A`$ can be covered there, an increasing condition.
Thus one can generate the conditioned state by taking an independent
$`\theta`$-sample $`B`$ of the remaining vertices, tilted by the increasing
density $`w(P(B))/\mu(P(B))`$ in that comparison, and returning
$`S=A\cup P(B)`$.

In particular, for an edge $`g`$ allowed by the restriction and a vertex
$`j\in g`$, consider the sufficient test $`g\setminus(A\cup\{j\})\subseteq B`$.
Whenever this holds and $`j\in S`$, one has $`g\subseteq S`$ because its
projection is contained in $`B`$. At one $`j`$, any $`l`$ original allowed
edges through $`j`$ have disjoint sets of other vertices. In the unweighted
product law the probability of at least one successful test among them
is at least $`1-q^l`$. These events at any number of vertices have joint
probability at least the product of these lower bounds, by the product
correlation inequality. Tilting can only increase this probability.

Fix $`i\notin A`$ and require $`A\cup\{i\}`$ present with no prior
restriction. Each neighbor of $`i`$ has $`k-1`$ edges avoiding $`i`$.
If every neighbor passes the preceding test for those edges, deleting
$`i`$ keeps the set admissible. Hence this deletion succeeds with
probability at least $`(1-c)^D`$. The deletion injects these states
into those containing $`A`$ and missing $`i`$, with nondecreasing weight
by antitonicity. Therefore
```math
\Pr(i\in S\mid A\subseteq S)\le m.                          \tag{7}
```
The bound $`1-m^r`$ follows by the chain rule along any edge.

### Bounds using the other vertices of an edge

Fix an edge $`E`$ and $`i\in E`$, and take $`A\subseteq E\setminus\{i\}`$.
Condition first on $`A\cup\{i\}\subseteq S`$. For each $`f\ni i`$ let
$`G_f`$ mean that every present vertex of $`f\setminus\{i\}`$ has an
active edge avoiding $`i`$, where active means contained in $`S`$.
If all $`G_f`$ hold, then $`i`$ can be deleted.

For $`f\ne E`$ the conditional probability of $`G_f^c`$ is at most
$`u m^{r-1}`$ with $`u=1-(1-c)^{r-1}`$. Indeed failure requires $`f`$ active,
of probability at most $`m^{r-1}`$ by (7) and linearity. Given also
$`f`$ active, test the $`k-1`$ alternatives at each of the $`r-1`$ other
vertices of $`f`$ as above. For $`f=E`$ simply use $`u`$.
By a union bound and the same injection, every point has frequency
at least
```math
1-\left[1+\max\left(0,\ 1-u(1+(k-1)m^{r-1})\right)\right]^{-r}.
                                                               \tag{8}
```

We may also impose the $`G_f`$ successively, ending with $`G_E`$.
After earlier successes the allowed states before forcing $`A\cup\{i\}`$
still form a union-closed family containing the empty set. All edges
avoiding $`i`$ and all unprocessed edges through $`i`$ are allowed, the
latter by linearity. Hence the conditional probability of failure at
a step for $`f`$ is at most $`u`$ times the conditional probability that
$`f`$ is active, by testing after forcing $`f`$ active.

For $`f\ne E`$ we bound this last probability. Suppose $`h`$ other
unprocessed edges through $`i`$ remain besides $`f`$, including $`E`$.
Put
```math
a=(1-q^{k-2})^{D-1},\qquad m_h=[1+a(1-q^h)]^{-1}.
```
We claim that $`f`$ is active with conditional probability at most
$`m_h^{r-1}`$. Require any initial segment of $`f\setminus\{i\}`$
present, and let $`z`$ be the next vertex there. It is not in the set
of forced vertices since $`f\cap E=\{i\}`$. Upon forcing $`z`$ present
as well, test the $`h`$ other unprocessed edges at $`i`$. At each of the
$`D-1`$ neighbors of $`z`$ other than $`i`$, test the at least $`k-2`$ edges
avoiding both $`i`$ and $`z`$. All these edges are allowed by the earlier
successes. With probability at least $`a(1-q^h)`$ the tests succeed
jointly. Then deleting $`z`$ preserves admissibility and all the earlier
$`G`$ conditions. Indeed $`i`$ retains support, and any other present
vertex that might lose an active support has one avoiding both
$`i`$ and $`z`$. The injection bounds the conditional presence probability
of $`z`$ by $`m_h`$. This proves the claim by multiplication.

Thus the conditional probability of deleting $`i`$ successfully is at least
```math
R=(1-u)\prod_{h=1}^{k-1}(1-u m_h^{r-1}).
```
Applying the injection at $`i`$ and the chain rule along $`E`$ proves a
frequency bound of $`1-(1+R)^{-r}`$ for every point.

For ordinary counting at $`r=3`$, direct substitution at $`k=10`$ gives
$`1-(1+R)^{-3}>0.508`$, since $`q=3/4`$. For $`k\ge11`$ use
$`1-m^3>0.522`$. Indeed $`(1-q^{k-1})^{2k}`$ increases in this range
because $`k\log(1/(1-q^{k-1}))=\sum_{j\ge1} kq^{j(k-1)}/j`$
decreases termwise. For $`k\ge15`$, (8) exceeds $`0.818`$ by direct
substitution at fifteen, since $`m`$, $`u`$ and $`(k-1)u`$ decrease there.
For the last monotonicity use $`u=c(2-c)`$ and
$`u(k+1)/u(k)\le(3/4)\cdot 2/(2-c)\le 4/5`$ for $`k\ge15`$.
All three substitutions use only rationals.

### An improvement at nine for three occurrences

Assume $`k=9`$, $`r=3`$ and ordinary counting. We obtain a frequency above
$`0.502`$ at every point. Keep the notation and order of the successive
tests above, with $`G_E`$ last. Here $`q=3/4`$, $`c=q^8`$, $`D=18`$,
$`a=(1-q^7)^{17}`$ and $`m_h=1/(1+a(1-q^h))`$.

Fix a step $`f=\{i,z,b\}\ne E`$ with $`h`$ further steps. Write $`Q`$ for
the conditional law at this step, given $`A\cup\{i\}\subseteq S`$ and
the earlier successes. Write $`F`$ for the event that $`f`$ is active and
$`p=Q(F)`$. Let
```math
\ell=Q(f\text{ is the only active edge through }i),\qquad
 c\alpha_z=Q(\text{no active edge through }z\text{ avoiding }i\mid F),
```
and define $`\alpha_b`$ similarly. We have $`\alpha_z,\alpha_b\le1`$
by the product comparison.

#### Controlling two possible obstructions

Under $`Q`$ given $`F`$, let $`L_z`$ be the event that deleting $`z`$ would
cause some $`x\notin f`$ to lose all support or to violate an earlier
$`G`$ condition. We claim
```math
Q(L_z\mid F)\le3(1-\alpha_z).                               \tag{9}
```

Call the union-closed family obtained by imposing the earlier successes
$`\mathcal V`$, before requiring any vertices to be present. As above
project all members of $`\mathcal V`$ away from the forced vertices
$`A\cup f`$. Take fair independent bits $`B`$ on the remaining vertices
and write $`P(B)`$ for the largest projected member in $`B`$. If $`d(B)`$
is the increasing density of the tilted product sample, then
$`S=P(B)\cup A\cup f`$ under this tilt has law $`Q(\cdot\mid F)`$.
For a $`B`$ of positive density,
```math
d(B)\propto 1/N(P(B)),\qquad
 N(T)=|\{U\subseteq V\setminus(A\cup f\cup T): P(T\cup U)=T\}|.
```
Here $`N(T)`$ denotes the fibre count from the comparison. This uses uniform counting in the conditioned law.

The eight other edges through $`z`$ all avoid $`i`$, hence are in
$`\mathcal V`$. Their activations under $`F`$ are exactly the tests for the
corresponding disjoint pairs of other vertices in $`B`$, with forced
vertices treated as present. If one of these pairs meets $`A\cup f`$,
the probability that all eight tests fail is at most
$`(1/2)q^7=2c/3`$ under the fair product, hence also under the tilt.
Then (9) is automatic.

Otherwise obtain $`B'`$ from $`B`$ by replacing each fully present pair
independently with one of its three proper subsets, uniformly at
random. Under the fair product $`B'`$ has exactly the law conditioned
on all eight tests failing. Therefore
```math
\mathbb E d(B')=\alpha_z,\qquad \mathbb E d(B)=1,
```
with expectations over the untilted sample and replacements.

Suppose $`d(B)>0`$ and $`L_z`$ holds. Fix a witnessing $`x`$. In $`S`$ every
active support through $`x`$ contains $`z`$, or $`x`$ was subject to an
earlier $`G`$ condition and every active support through $`x`$ avoiding
$`i`$ contains $`z`$. In either case the required support is a single
edge $`\{z,x,y\}`$ by linearity. The pair $`\{x,y\}`$ is one of the
eight fully present pairs. Every member of $`\mathcal V`$ contained in
$`S`$ that contains $`x`$ must also contain $`y`$.

With probability $`2/3`$ the replacement removes $`y`$. In this case
$`T'=P(B')\subseteq T=P(B)`$ omits $`x`$ as well. Every $`U`$ counted by
$`N(T)`$ contributes both $`U`$ and $`U\cup\{x\}`$ to $`N(T')`$. Indeed no
projected edge contained in $`T\cup U`$ can meet $`U`$, and no projected
edge contained in $`T'\cup\{x\}`$ can contain $`x`$ because $`y`$ is
missing. These contributions are distinct since $`x\in T`$.
Thus $`N(T')\ge2N(T)`$ and $`d(B')\le d(B)/2`$, also true if $`d(B')=0`$.
Always $`d(B')\le d(B)`$ by monotonicity. Taking expectations gives
$`1-\alpha_z\ge Q(L_z\mid F)/3`$, proving (9).

#### Counting successful deletions within a step

Among states of $`F`$, delete $`z`$ when doing so preserves membership in
the conditioning of $`Q`$. Besides $`L_z`$, the possible failures are loss
of support at $`i`$ or $`b`$. Their $`Q`$-masses within $`F`$ are $`\ell`$ and
$`pc\alpha_b`$. The corresponding deletion of $`b`$ has disjoint images,
as the missing vertex identifies the deletion. These images are
outside $`F`$. Thus by (9),
```math
1-p\ge (3-c)p(\alpha_z+\alpha_b)-4p-2\ell .
```
Since $`Q(G_f^c)\le pc(\alpha_z+\alpha_b)`$ and $`p\le m_h^2`$ by the
earlier argument, we have
```math
Q(G_f)\ge d_h-\frac{2c}{3-c}\ell,
 \qquad d_h=1-\frac{c}{3-c}(1+3m_h^2).
```

Multiply the step estimate by the probability of the preceding
successes given $`A\cup\{i\}\subseteq S`$. In the subtracted term this
restores the original conditional probability of the sole-edge event
together with the preceding successes. Those events are disjoint
across the eight steps $`f\ne E`$. Their probabilities sum to at most
```math
X=q^9+9(1-q)q^8,
```
since, given $`A\cup\{i\}\subseteq S`$, the number of active edges
through $`i`$ stochastically dominates $`\operatorname{Bin}(9,1/4)`$ by
the disjoint pair tests. If $`A=E\setminus\{i\}`$ all eight sole-edge
events are impossible, so use zero instead of $`X`$.

Iterating, discarding subsequent factors $`d_h\le1`$ on the subtracted
terms, then using the original bound $`(1-c)^2`$ for success on $`E`$,
the probability of success at all steps is at least
```math
R(x)=(1-c)^2\left(\prod_{h=1}^8 d_h-\frac{2c}{3-c}x\right),
```
with $`x=X`$ or $`x=0`$ as above. Direct rational substitution gives
$`R(X)>0.25605`$ and $`R(0)>0.27285`$. By the deletion injection and
the chain rule the frequency is therefore at least
```math
1-\frac1{(1+R(X))^2(1+R(0))}>0.502 .
```

## Simultaneous deletion of parts of an edge

Use (1) and fix an edge $`E`$ in the incidence hypergraph, with no
linearity or uniformity assumptions. For each nonempty $`C\subseteq E`$
let $`N(C)`$ be the union of all edges meeting $`C`$. Take independent
$`\theta`$-bits $`B`$ on the vertices outside $`E`$ and let $`q_C`$ be the
probability that every $`u\in N(C)\setminus C`$ passes the test
```math
\text{there exists an edge }f\ni u\text{ disjoint from }C
 \text{ with }f\setminus(E\cup\{u\})\subseteq B.
```
Then the point with edge $`E`$ has frequency at least
```math
1-\frac1{1+\sum_{\varnothing\ne C\subseteq E}q_C}.
```
One may lower-bound $`q_C`$ by the product of the separate test
probabilities by the product correlation inequality.

Indeed condition on $`E\subseteq S`$. By the conditional product
comparison with $`E`$ forced, the probability of all tests passing
in the tilted sample is at least $`q_C`$. If $`u`$ is present, its
successful test gives an active edge avoiding $`C`$. Thus $`S\setminus C`$
is admissible whenever all tests pass. Such deletions inject into
states missing exactly $`C`$ on $`E`$, with nondecreasing weight.
The images for different $`C`$ are disjoint, proving the bound.

In particular suppose generators are distinct, $`C\subseteq E`$ has
at least two vertices and edge sizes are at most $`r`$. Then
```math
q_C\ge\frac1{1+\theta^{r-1}}
```
suffices for the frequency bound of one half. Indeed some point
distinguishes two generators in $`C`$, giving an edge $`f`$ meeting
$`C`$ in a nonempty proper subset. For $`C'=C\setminus f`$, success
for $`C`$ together with $`f\setminus E\subseteq B`$ implies success
for $`C'`$. The old tests still work off $`C`$, and $`f`$ gives the tests
on $`C\setminus C'`$. Thus $`q_{C'}\ge q_C\theta^{|f\setminus E|}`$.

For example assume each $`u\in N(C)\setminus C`$ has $`M`$ edges avoiding
$`C`$ through $`u`$ whose remaining vertices off $`E\cup\{u\}`$ form
pairwise disjoint sets. It suffices that
```math
|N(C)\setminus C|(1-\theta^{r-1})^M
 \le \frac{\theta^{r-1}}{1+\theta^{r-1}},
```
by a union bound. This test permits arbitrarily large intersections
between the generators in $`C`$, including strict containments.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

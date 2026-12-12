# A four-cycle comparison for random unions of Latin-square colors

For $`H=H_0`$ use rows and columns indexed modulo five,
with differences $`0,1,-1`$ giving the edges.
For each $`n`$, fix an arbitrary Latin square $`L`$ of order $`n`$.
Its entries are $`n`$ colors, each appearing exactly once in each row
and in each column. Independently of any vertex labels, select a
uniform $`d`$-subset $`A`$ of the colors, $`1\le d\le n`$. Use the
uniform row and column laws and write

```math
p=d/n,\quad W(i,j)=p^{-1}1_{\{L(i,j)\in A\}},\quad
 z=\frac1{np^2},\quad Z=nz^5=n^{-4}p^{-10}.
```

Both degrees of $`W`$ are one. This model includes the multiplication
tables of arbitrary finite groups.

**Theorem.** As $`n\to\infty`$, uniformly over the Latin squares,

* If $`np^3\to0`$, then with probability tending to one,

```math
t(H,W)\ge t(C_4,W)^5+(2-d^{-4}-o(1))Z .
\qquad\text{(1)}
```

  For example this applies to $`p=n^{-\alpha+o(1)}`$ at every
  fixed $`1/3<\alpha<2/5`$.
* For any fixed $`p_0<1`$, if $`p\le p_0`$, then with probability
  tending to one,

```math
t(H,W)\ge1+(5-o(1))(t(C_4,W)-1),\qquad
    t(H,W)\ge1+(10-o(1))(1-p)^2 z .
\qquad\text{(2)}
```

All asymptotic probability statements refer to the random color
set. In particular (1) does not assert the comparison for every
color set.

For the proof let $`\tau n^3`$ be the number of ordered pairs of
distinct rows and ordered pairs of distinct columns whose four
entries form a two-color square, with equal colors on opposite
corners. The first row index and its two colors determine such a
square, so $`0\le\tau\le1`$. We will show for $`d\ge\sqrt n`$
that, with $`a=(2+\tau)(1-p)^2`$,

```math
\begin{aligned}
 t(C_4,W)&=1+az+O_{\mathbb P}(z/\sqrt d),\\
 t(H,W)&\ge1+5az+(2-d^{-4})Z-O_{\mathbb P}(z/\sqrt d).
 \end{aligned}
\qquad\text{(3)}
```

Here $`O_{\mathbb P}(b)`$ denotes a random error bounded in
probability after division by $`b`$. For a lower bound this
convention controls the positive part of the shortfall.

## Colors of random vertex assignments

Let $`F=H`$ or $`C_4`$, let $`e=|E(F)|`$, and assign to each
vertex an independent uniform label from the appropriate side.
An edge takes the Latin square color of its two labels.
On any forest the edge colors are independent and uniform.
Indeed, choose one vertex label per tree, after which prescribed
edge colors determine all remaining labels uniquely, working away
from the root. In a graph of rank $`r`$, meaning the number of edges
in a spanning forest, prescribing all edge colors thus has probability
at most $`n^{-r}`$. The same bound holds with one vertex label fixed,
by rooting its tree there.

We record two elementary rank bounds for sets of $`j`$ edges.
For $`F`$, if $`j\ge2`$, their rank is at least $`j/2+1`$.
This is immediate for a forest. In a connected component on
$`v\ge8`$ vertices it follows from $`3v/2\le2v-4`$.
On at most seven vertices a cyclic component satisfies the same
edge bound $`2v-4`$. Indeed for $`v=4,5`$ use bipartiteness.
For $`v=6`$ a nine-edge component would be $`K_{3,3}`$, which
does not occur since any two rows or two columns of $`F`$
have at most two common neighbors. For $`v=7`$ there are at most
nine edges by the smaller side. These bounds add over components.

A second rank bound applies to a simple graph with a distinguished
vertex of degree at most four, all other degrees at most three.
Assume that deleting the distinguished vertex leaves a bipartite
graph and that its neighbors do not contain a four-cycle.
Then any $`j\ge1`$ edges have rank at least $`(j+1)/2`$.
Indeed a nontrivial component on $`v\ge6`$ vertices has at most
$`(3v+1)/2<2(v-1)`$ edges. For $`v=2,3`$ the strict inequality
follows from simplicity. For $`v=4,5`$ bipartite components
satisfy it directly. Otherwise the distinguished vertex belongs
to the component, with at most two edges among the other vertices
when $`v=4`$. At $`v=5`$ the only way to have eight edges would
be a four-cycle joined at all four vertices to the distinguished
vertex, which is excluded.

Classify assignments using the equality pattern of the $`e`$ colors.

* Class 0 has all colors distinct.
* Class 1 has just one equal pair.
* Class 2 has exactly two disjoint equal pairs, the four edges of
  these pairs forming a four-cycle.

Write $`P_j`$ for the probability of class $`j`$. The discarded
probability is $`O(n^{-2})`$. Indeed three edges of the same
color have this probability by the forest observation. The same
is true of two disjoint equality constraints on four edges
forming a forest. If there are at least three disjoint equal pairs
and every two pairs form a four-cycle, two different four-cycles
share two edges. This is impossible in $`F`$, whose distinct
four-cycles share at most one edge. There are five four-cycles
in $`H`$, one for each consecutive pair of rows. Write $`s`$
for the number of four-cycles in $`F`$.

On a given four-cycle, two equal pairs occur by identifying
the two row labels, by identifying the two column labels, or
through a two-color square with both pairs of labels distinct.
These give probabilities $`1/n,1/n,\tau/n`$, respectively,
up to $`O(n^{-2})`$ for additional equalities or overlaps.
Thus, by also counting the expected number of equal edge pairs,

```math
P_2=s(2+\tau)/n+O(n^{-2}),\quad
 P_1+2P_2=\binom e2/n+O(n^{-2}),\quad
 P_0+P_1+P_2=1+O(n^{-2}).
\qquad\text{(4)}
```

## The three contributions

For $`d\ge\sqrt n`$, let $`X_j`$ be the contribution to $`t(F,W)`$
from class $`j`$, as a random variable of $`A`$.
For fixed $`k\le 30`$ let

```math
a_k=\frac{(d)_k}{(n)_k}
   =p^k\left(1-\binom k2(1/d-1/n)+O(d^{-2})\right),
\qquad\text{(5)}
```

with falling factorials. This is the probability that $`k`$
specified distinct colors are all selected. By (4) and (5),

```math
\mathbb E_A\sum_{j=0}^2 X_j
 =p^{-e}\sum_{j=0}^2 P_j a_{e-j}
 =1+saz+O(z/d).
\qquad\text{(6)}
```

In detail, $`P_0+p^{-1}P_1+p^{-2}P_2`$ equals
$`1+\binom e2(p^{-1}-1)/n+P_2(p^{-1}-1)^2+O(d^{-2})`$.
The term with $`\binom e2`$ cancels the leading correction for
class 0. For the other classes the correction is $`O(z/d)`$.

**Class 0.** We show
$`\mathrm{Var}_A X_0=O(z^2/n)`$.
For two independent assignments conditioned to be in class 0,
let $`J`$ be the size of the overlap between their sets of
$`e`$ colors. Let $`J_*`$ denote the overlap for two independent
uniform $`e`$-subsets. Conditioning on $`A`$ in the latter case
gives $`\mathbb E a_{2e-J_*}=a_e^2`$, so

```math
\mathrm{Var}_A X_0
 =P_0^2 p^{-2e}
   \big(\mathbb E a_{2e-J}-\mathbb E a_{2e-J_*}\big).
```

For the class 0 color set, each one-color inclusion probability
is $`e/n+O(n^{-2})`$. Indeed, when one edge color is fixed, any
two-edge equality has probability $`1/n`$ by independence on
up to three edges. The inclusion probabilities sum to $`e`$,
so their sum of squares differs from $`e^2/n`$ by $`O(n^{-3})`$.
This proves $`\mathbb E J-\mathbb E J_*=O(n^{-3})`$.
Likewise each inclusion probability for a prescribed unordered
color pair is at most

```math
\frac{e(e-1)}{n^2P_0}
 =\frac{\binom e2}{\binom n2}(1+O(1/n))
```

by the two-edge observation. Their sum is $`\binom e2`$, so
their sum of squares lies between the uniform value and
$`1+O(1/n)`$ times that value, by Cauchy–Schwarz and the maximum
bound. Hence the expectations of $`\binom J2,\binom{J_*}2`$
also differ by $`O(n^{-3})`$.

For $`j\ge3`$, condition on the first set and specify $`j`$
edges of the second assignment and their colors from this set.
There are boundedly many choices. The forest and rank bounds,
and $`P_0=1-O(1/n)`$, give

```math
\Pr(J\ge3)=O(n^{-3}),\qquad
 \Pr(J\ge j)=O(n^{-1-j/2})\quad (j\ge4).
```

They hold for $`J_*`$ as well. The two moment comparisons and
the tail at 3 imply that each of the probabilities at $`0,1,2`$
differs by $`O(n^{-3})`$. Using $`a_k\le p^k`$,
the variance is thus

```math
O\left(n^{-3}p^{-3}
   +\sum_{j=4}^{e}n^{-1-j/2}p^{-j}\right)
 =O(z^2/n)
```

since $`z\le1`$.

**Classes 1 and 2.** For either class the covariance of the
selection indicators of two assignments is nonpositive if their
color sets are disjoint, by sampling without replacement.
For overlap of size $`j\ge1`$ in class $`i`$ the covariance
is at most $`p^{2(e-i)-j}`$.
The first assignment is in its class with probability $`O(1/n)`$.
For the second assignment fix which of its color classes
hit which $`j`$ colors of the first set. We give unconditional
probability bounds that also impose the required equality pattern
within this second assignment. Choices of positions cost only
a constant.

For class 1, with $`j=1`$, this probability is $`O(n^{-2})`$
by the forest observation. For $`j\ge2`$ it is
$`O(n^{-1-j/2})`$. If the repeated color is specified, this
follows by prescribing colors on $`j+1`$ edges and using the first
rank bound. Otherwise sum over its $`n`$ possible values, applying
the same rank bound to $`j+2`$ edges. After the normalization
$`p^{-2e}`$, this gives

```math
\mathrm{Var}_A X_1
 \lesssim n^{-2}p^{-2}
 \left((np)^{-1}+\sum_{j=2}^{e-1} z^{j/2}\right)
 \lesssim z^2/n .
```

For class 2 the corresponding probability bound is
$`O(n^{-1-(j+1)/2})`$.
When two rows or two columns of the four-cycle are identified,
pay $`1/n`$ for the identification. The resulting simple graph,
after removing duplicated edges, has maximum degree three
except possibly at the merged vertex of degree at most four.
The second rank bound applies.

In the remaining case, fixing $`k`$ of the two internal colors
leaves at most $`O(n^{3-k})`$ possibilities for the four vertex
labels of the two-color square. This costs $`O(n^{-1-k})`$.
Conditional on these labels, contract its vertices to a single
root to compute a spanning-forest bound on the $`j-k`$ outside
edges. The graph is simple because no two vertices on the same
side have three common neighbors. For $`H`$, taking the square
on indices $`0,1`$ on each side, the root neighbors have indices
$`2,4`$ on each side, inducing only a matching. This excludes
the exceptional four-cycle joined to the root from the rank
discussion above. The root has degree four and all other
degrees are at most three. Although the root represents different
fixed labels on different incident edges, each forest can still
be solved from the root, as each such edge has a known label
at that end. Thus if $`j>k`$ the outside constraints cost at most
$`n^{-(j-k+1)/2}`$. This proves the claimed bound also when
$`j=k\ge1`$ by the internal count alone. Consequently

```math
\mathrm{Var}_A X_2
 \lesssim n^{-2}p^{-4}
     \sum_{j=1}^{e-2} n^{-(j+1)/2}p^{-j}
 \lesssim z^2/d .
```

## Finishing the estimates

Chebyshev's inequality and (6) control the sum of the three
classes up to $`O_{\mathbb P}(z/\sqrt d)`$.
For $`C_4`$ the only remaining assignments have a single color
on all four edges, forcing both rows and both columns to coincide.
Their expected contribution is $`n^{-2}p^{-3}=z/d`$.
For $`H`$, the assignments identifying all five row labels use
at most five colors, so they are separate from all three classes.
They contribute $`n^{-4}p^{-10}=Z`$ exactly, by the common row
degree. The same holds with columns identified, and the overlap
where both identifications hold contributes
$`n^{-8}p^{-14}=d^{-4}Z`$. This proves (3).

For $`d\ge\sqrt n`$, (2) now follows directly from (3) since
$`a\ge 2(1-p_0)^2`$. Under $`np^3\to0`$, use $`z\le1`$ and

```math
z^2/Z=(np^3)^2,\qquad
 (z/\sqrt d)/Z=(np^3)^{5/2}.
```

Raising the four-cycle estimate to the fifth power adds only
$`O_{\mathbb P}(z^2+z/\sqrt d)=o_{\mathbb P}(Z)`$
beyond $`1+5az`$, proving (1).

Finally, for $`d<\sqrt n`$ we have $`z>1`$ and
$`\mathbb E_A t(C_4,W)=O(1+z+z/d)=O(z)`$ by (4) and
$`a_k\le p^k`$, including the single-color case separately.
Thus $`t(C_4,W)^5=O_{\mathbb P}(z^5)=o_{\mathbb P}(Z)`$
by Markov's inequality. The same deterministic contribution
$`(2-d^{-4})Z`$ from coincident rows or columns proves both
conclusions.

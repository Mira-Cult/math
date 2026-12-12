# Sharp low-arity widths on abelian groups of larger exponent

We use the [elementary abelian construction](pointed-scalar.md).

**Theorem.** Let the finite abelian input group have exponent $`P=p^a`$,
with $`a\ge2`$. Take $`x_1+\cdots+x_{r-1}=x_r`$ and singletons, with any
further subgroup cosets of arity at most $`r`$. Suppose
$`3\le r\le2p`$ and put $`d=\lceil r/2\rceil`$. Let the coefficient
group $`M`$ have no nonzero element killed by $`p`$, and the prescribed
mass $`u`$ have finite $`p`$-height $`h`$. In particular we may take
integer coefficients and mass $`p^h`$. Then the exact pointed width
is $`r+t`$, with

```math
t=\min\{d(m-1)+b:m\ge1,\ b\ge0,
                    \quad m-(a-1)b+v_p((m+b)!)\ge h+1\}.\qquad\text{(1)}
```

Here $`m,b`$ are integers. The upper bound uses only local legality and the empty pin.
The lower bound works without any torsion hypothesis.

## Contradictions over the cyclic ring

For an inconsistent system of cosets $`g_i+H_i`$ on scopes $`C_i`$,
the vector of right sides has nonzero image modulo the sum of
the product of $`H_i`$ and the image of the simultaneous restriction
map to the product of scopes. This quotient is a finite abelian
group of exponent dividing $`P`$. Choose a character to
$`\mathbb Z/P\mathbb Z`$ detecting this nonzero class, by decomposing
the quotient into cyclic factors. On each row its component is a
sum of characters $`\chi_{ij}(x_j)`$ of individual variables, and
the character sums for a fixed variable vanish identically. Use
residuals

```math
Q_i(x)=\sum_{j\in C_i}\widehat{\chi_{ij}(x_j)}
                   -\widehat{\chi_i(g_i)}
```

with fixed representatives. They vanish modulo $`P`$ on their rows.
Add a unary residual per variable subtracting the corresponding
sum of its lifted terms. These additional residuals are everywhere
multiples of $`P`$. Now $`\sum_i Q_i=c`$ is a constant of valuation
$`e<a`$.

For $`l\ge1`$ on a row put $`B_{i,l}=\binom{Q_i/P}{l}`$. As in the [elementary estimate](pointed-scalar.md#shifted-factorial-estimate),
$`B_{i,1}`$ has an integral extension that is a sum of tests of
scope at most $`d`$, by splitting into halves using residues modulo
$`P`$. For $`l\ge2`$ there is an extension of scope at most $`r-1`$.
Indeed the row determines one of the character values from the
others, and its representative is then determined as well.
The additional unary residuals have this property directly.

## Falling factorial expansion

We may choose a minimizing pair in (1) with $`b\le m`$.
If $`(a-1)(p-1)\ge2`$ and $`b\ge m`$, the left side of the eligibility
test is less than $`m`$, by $`v_p((m+b)!)\le(m+b-1)/(p-1)`$,
so taking $`b=0`$ would improve the cost. For $`a=p=2`$ the test
quantity is $`2m-s_2(m+b)`$ with $`s_2`$ binary digit sum, maximized
by bringing $`m+b`$ to the first power of two at least $`m`$.

Write $`n=m+b`$ and $`Q^{[l]}=\prod_{j=0}^{l-1}(Q-Pj)`$.
For the pairing $`L`$ with the given tables at width $`r+t`$, expand

```math
c^{[n]}u=\sum_{\sum_i l_i=n}
             \frac{n!}{\prod_i l_i!} L\left(\prod_i Q_i^{[l_i]}\right).
```

This is the falling factorial addition identity, by dividing the
variables by $`P`$ and using Vandermonde's polynomial identity.
The expansion fits since $`n\le t+1`$.

In a fixed term process groups in decreasing order of positive
$`l_i`$, replacing $`Q_i^{[l_i]}`$ by $`P^{l_i}l_i! B_{i,l_i}`$ until
the number $`s`$ of processed copies first reaches or exceeds $`m`$.
This uses legality with at most $`ds+n-s-1\le t`$ other positions
before every step. The processed extensions have total scope at
most $`ds-S`$, term by term, where

```math
S=\sum_{i\ \mathrm{processed},\ l_i\ge2}
                                (d(l_i-2)+1)
```

since $`r-1\le2d-1`$.

Expand every remaining group by the same falling factorial identity
applied to its unary summands, including constants. Write $`e_{ij}`$
for the resulting multiplicities and $`\delta=\sum_{ij}v_p(e_{ij}!)`$.
The remaining scope is at most $`n-s-(p-1)\delta`$ since a positive
multiplicity $`l`$ costs at most one position and
$`(p-1)v_p(l!)\le l-1`$. The full scalar coefficient already has
valuation at least

```math
as+v_p(n!)-\delta .
```


If $`d=p`$, also $`S\ge\delta`$. Indeed if $`\delta>0`$, every
processed multiplicity is at least $`p`$. If they are all at least
three, then $`S\ge s\ge n-s\ge\delta`$, using $`b\le m`$. Otherwise
$`p=2`$, all remaining multiplicities are at most two, and
$`S\ge s/2\ge(n-s)/2\ge\delta`$.

Append $`D=\max(0,\delta-a(s-m))`$ factors of $`c`$, substituting
$`\sum_i P B_{i,1}`$ for them one at a time under the pairing.
When $`D>0`$, the largest external tester cost is at most

```math
\begin{aligned}
    ds-S+n-s-(p-1)\delta+d(D-1)
       &\le d(m-1)+n-s+(d-p+1)\delta-S\\
       &\le t.
 \end{aligned}
```

Thus every step uses a legal row. The resulting scalar coefficient
has valuation at least

```math
as+v_p(n!)-\delta+aD
    \ge (a-1)(n+D)+m-(a-1)b+v_p(n!)
    \ge e(n+D)+h+1.
```

Choose a common extra exponent by multiplying the different terms
by further factors of $`c`$ as constants. Since $`v_p(c^{[n]})=en`$,
this gives $`p^v u\in p^{v+h+1}M`$ for some $`v`$, using coprimality
of the remaining scalar. Injectivity of multiplication by $`p`$
contradicts the height.

## The source measure at precision $`a`$

Work over $`R=\mathbb Z/P\mathbb Z`$. We need a homogeneous polynomial
$`F`$ of degree $`P`$ in $`r`$ variables with $`F(\mathbf1)=1`$ and
$`F(X_S,\mathbf1_{S^c})=1`$ for every $`|S|<d`$, as a polynomial.
Start with $`X_1^P`$. Write

```math
F(\mathbf1+Y)=\sum_{j=0}^P F_j(Y)
```

by homogeneous degree. Homogeneity gives

```math
\sum_i\partial_i F_j=(P-j+1)F_{j-1},
```

for example by comparing degrees in Euler's identity at
$`\mathbf1+Y`$. For $`j=1`$ the right side is zero. Proceed by
increasing $`j\ge1`$, assuming that in all previously treated positive
degrees the terms of support below $`d`$ have been removed.
The right side therefore has no terms of support below $`d`$.

Use the same support elimination on $`F_j`$ as in the
[prime-field proof](pointed-scalar.md#a-homogeneous-polynomial), by increasing support $`s<d`$. The coefficient array for
$`l`$ linear slots has all lower sums zero as before, since
$`l\le s<p`$ and the required small-support coefficients of the
derivative sum vanish. The proof of spanning by choices of disjoint
pairs works over every ring, and the path of auxiliary positions
needs only $`r\ge2s+1`$. For every degree-$`j`$ correction $`G`$ in
differences of variables, subtract $`G(X)X_1^{P-j}`$ from $`F`$.
This changes $`F_j`$ by the desired $`-G(Y)`$ while preserving all
lower degrees. The final polynomial thus has the required property.

Read its coefficients as a signed measure on the exponent vectors,
lifting to integers of total one. Every vector used has nonnegative
integer coordinates below $`P`$ and total $`P`$, since setting all
but one variable to one forbids pure powers. Its marginals on fewer
than $`d`$ positions equal the point at the zero vector modulo $`P`$.
Use the same ordinary source tree with $`P-1`$ leaves per branch.
Exactly $`P`$ ports are occupied, and on fewer than $`d`$ positions
the ordinary core difference is divisible by $`P`$.

## One large component

Use the [graph construction](pointed-scalar.md#a-graph-carrying-a-correction)
at $`k=r+t-1`$ for $`h\ge1`$. In each copy of $`H`$ replace the single
designated source $`o`$ by one further core, with $`o`$ now its center.
All its ports are inputs. Increase the number of spare inputs so
that the network size still has the required congruence.

For the base graph of copies of $`H`$ take the same large-girth Cayley
graph as before and make its degree $`D_0`$ greater than $`8k`$ using
enough spare inputs. Deleting at most $`4k`$ vertices leaves it
connected. We include the elementary argument.

In any finite connected vertex-transitive graph of degree $`D_0`$,
let $`c`$ be the smallest size of a vertex cut disconnecting it,
if one exists. Write $`\partial X`$ for the exterior vertex boundary
of $`X`$. Take a nonempty $`X`$ with $`|\partial X|=c`$ and nonempty
exterior outside $`X\cup\partial X`$, of least possible size $`x`$.
The exterior is another such set, so the graph has at least
$`2x+c`$ vertices. Distinct translates of $`X`$ are disjoint.
Indeed the boundary size is submodular by taking closed
neighborhoods and subtracting the set sizes. If two distinct
translates overlap, their intersection has boundary greater
than $`c`$ by minimality of $`x`$. Their union has boundary at least
$`c`$, either by the cut condition or, if its closed neighborhood
is the whole graph, by the bound on the number of vertices.
This contradicts submodularity.

The translates therefore partition the graph. Every vertex has
the same positive number of neighbors outside its part. Counting
edges from $`X`$ to its boundary gives $`x\le c`$, since a boundary
vertex can have at most this number of neighbors in $`X`$.
Consequently $`D_0\le x-1+c\le2c-1`$, as desired.

Deleting at most $`2k`$ edges touches at most $`4k`$ copies of $`H`$.
All remaining copies therefore lie in a single component.
Every other component meets at most $`4k`$ copies, so is small.
We retain the size and girth requirements of the prime-field proof,
hence there is exactly one large component.

## Interpolation and pins

Take edge labels in $`\mathbb Z/P\mathbb Z`$, with total prescribed
net outflow $`p^{a-1}`$. All spanning-tree solvability and extension
arguments for the small-component supports hold over this group.
For any pin, solve everywhere except at one untouched source in
the large component. Its deficit is exactly $`p^{a-1}`$. Supply this
deficit by a deterministic tree core as above with that many
occupied ports, for instance using all of them in its first branch.
Use the other $`M_0`$ ordinary cores as the random activation sites.
The number of occupied inputs becomes

```math
L=p^{a-1}+PT.
```

The same [permutation and empty-layer proof](pointed-scalar.md#a-polynomial-family)
applies at
$`T=-1/p`$. In the [discount argument](pointed-scalar.md#the-discount-on-restricted-contexts),
when the component meets the deterministic core, its boundary
supplies at least $`r`$ deterministic observations for fixed permutations.
All rational support and conditional uniform fiber arguments apply
unchanged, as fibers of surjective homomorphisms on finite abelian
$`p`$-groups have equal sizes that are powers of $`p`$.

In the valuation estimate, a term using $`m`$ ordinary cores with
at least $`d`$ reads and $`b`$ with fewer now has valuation at least

```math
-m+(a-1)b-v_p((m+b)!).
```

If $`m=0`$ this is nonnegative. Otherwise $`dm+b\le d+t-1`$ implies
it is at least $`-h`$ by (1). [Clearing denominators](pointed-scalar.md#clearing-denominators)
as in the elementary proof supplies the integer tables of mass $`p^h`$.
The signed incidence encoding uses addition and singletons.
Embed the cyclic group using an element of order $`P`$ in the given
input group. Summing the net outflows is still a contradiction,
and all tables and pins transfer. The invisible-row example when
$`h=0`$ works as before. $`\square`$

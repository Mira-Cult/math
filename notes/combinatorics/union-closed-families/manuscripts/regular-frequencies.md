# Exact frequencies and pairs differing in one element

[Back to the collection overview](../README.md)


We work with Frankl's union-closed sets conjecture. All families have the
[stated model](../README.md#the-conjecture). A row is a member. Write
$`m`$ for the number of rows and $`n`$ for the ground size. A family is
*separating* if distinct elements have distinct incidence columns. It is
*regular* if all columns have the same frequency. Define
```math
c=\inf_{\mathcal F}a(\mathcal F),\qquad
 e_i=\#\{A\in\mathcal F:i\notin A,\ A\cup\{i\}\in\mathcal F\}.
```
Here the infimum runs over **all** families in the model.

**Theorem.** Every rational $`c<q<1`$ is the exact common frequency of
arbitrarily large separating regular families. One may prescribe whether
the empty set occurs. Moreover one may impose either of the following
requirements along the sequence.

1. The ratio $`m/n`$ tends to $`(1-c)/(q-c)`$.
2. We have $`n=\Theta(\log m)`$ and $`e_i`$ is the same for all $`i`$, with
   $`e_i\ge\delta m`$ for some fixed $`\delta>0`$.

In particular, for families excluding the empty set the possible common
frequencies are exactly the rationals in $`(c,1]`$. A one-row family on one
element realizes 1. Adjoining the empty set strictly reduces every
positive frequency, ruling out $`c`$ in this class. In the general class [attainment is equivalent
to the half threshold](nonattainment.md) and remains undecided.

## Consequence for the sharp endpoint

Call a regular family *balanced* when every frequency is exactly $`1/2`$.
The following assertions are equivalent.

- Frankl's union-closed sets conjecture holds.
- Every separating balanced family contains the empty set.
- There is no sequence of separating balanced families without the empty
  set for which $`m\to\infty`$ and $`m=O(n)`$.
- There is no such sequence without the empty set for which instead
  $`n=O(\log m)`$ and all $`e_i`$ are equal and at least $`\delta m`$ for a
  fixed $`\delta>0`$.

Indeed, adjoining the empty set to any balanced family lacking it
immediately gives a counterexample. Conversely, failure of the endpoint
gives $`c<1/2`$, so the theorem applies at $`q=1/2`$. This reduction leaves
the existence of such a balanced family undecided. It concerns every
column simultaneously. For comparison, [CM24](../references.md) §5
considers the different question of classifying families whose *maximum*
frequency is $`1/2`$.

## The starting family

We use [Peng26](../references.md), Theorem 1.2 and Appendix E. It gives
the closure $`[c,1]`$ of the common frequencies of separating regular
families. In particular, whenever $`q>c`$ we may start with a regular
family of frequency $`p<q`$, with $`p`$ arbitrarily close to $`c`$. No
numerical estimate on $`c`$ enters the proof.

Products below use disjoint grounds and take one row independently from
each factor, combining them by union. They preserve regularity and common
frequency for identical factors. Take a sufficiently large power, then
add or delete the empty row as needed. This preserves union closure and
changes the frequency arbitrarily little, since the starting family has
at least two rows. Denote the resulting family by $`\mathcal B`$, with
$`d`$ elements, $`M`$ rows and $`a`$ occurrences per element, so $`p=a/M<q`$.

For an integer $`t`$ tending to infinity, start with $`\mathcal B^t`$ and
replace each element by a block of new points, always taken as a whole.
The blocks are disjoint. This gives $`M^t`$ distinct rows with degree
$`aM^{t-1}`$ at each point. We adjoin complements of nonempty sets of
points, called masks. Write $`R`$ for their number and $`r`$ for the number
of masks through each point. If the added rows are new and distinct, the
frequency becomes $`q=A/B`$ in lowest terms precisely when
```math
DR-Br=T,\qquad D=B-A,\qquad T=(AM-Ba)M^{t-1}.\qquad\text{(1)}
```
In each construction the masks include every singleton, so the resulting
family is separating. Neither construction adds the empty row.

## Linear number of rows

At $`q=1/2`$ there is a short construction. Take
$`n=(M-2a)M^{t-1}+2`$ points partitioned into $`td`$ blocks of size at
least two. Use only singleton masks. The new rows are distinct from all
old ones, and their union with any member is either the same new row
or the full ground. Equation (1) holds with $`R=n`$ and $`r=1`$.

For general $`q`$, choose $`r`$ in $`[6,5+D]`$ making
$`R=(T+Br)/D`$ integral. This is possible since $`\gcd(B,D)=1`$.
Partition each block into at least two nonempty parts. A mask will lie
inside a single part. In each part the masks will be closed under
nonempty intersections. Thus unions of new rows are available, since
the full ground is an old row. A new row misses only a proper part of
one block, so it differs from every old row. Its union with an old row
is itself or the full ground.

We describe three choices for the collection within a part, each giving
degree $`r`$ there.

- On $`r`$ points take all singletons and pairs, giving $`J=r(r+1)/2`$ masks.
- To get $`J-1`$, start with that choice. Choose two disjoint triples and
  remove the three pairs of a perfect matching between them. Insert the
  two triples. Every affected point loses and gains one occurrence.
  Intersections cause no difficulty since all pairs inside the triples
  remain.
- Put $`L=t(D+5)!+1`$. On $`(\mathbb Z/L\mathbb Z)^2`$ take all singletons
  and all lines $`y=sx+b`$ with $`0\le s\le r-2`$ and arbitrary $`b`$. Each
  point lies on $`r-1`$ such lines. Different slopes have invertible
  difference modulo $`L`$, so distinct lines intersect in at most one
  point. This gives $`L^2+(r-1)L`$ masks on $`L^2`$ points.

Use as many parts of the last kind as possible subject to leaving at
least $`J^2`$ masks to place. Any integer at least $`J^2`$ is a nonnegative
combination of $`J`$ and $`J-1`$, by using fewer than $`J`$ copies of $`J-1`$
to prescribe its residue modulo $`J`$. The remainder is $`O_B(t^2)`$.
Since $`R`$ grows exponentially, there are enough parts for every block
and $`n/R\to1`$. It follows that
```math
\frac mn\longrightarrow \frac{1-p}{q-p}.
```
Choosing successive starting families with $`p\to c`$ and then a large
enough exponent for each gives assertion 1, including the specified
empty-row status.

## Logarithmic ground size and equal numbers of adjacent pairs

Fix one starting family. Choose
$`0<\eta<\min(1/40,D/(4B))`$ and a constant $`C>4d`$ so large that
$`2^{\eta C}>M`$. Take $`n=Ct+O_B(1)`$ with $`n\equiv1\pmod B`$.
Place the blocks consecutively around an $`n`$-cycle, using at least four
points per block.

Choose a rotation-invariant downset of independent sets of the cycle.
Use its nonempty sets as masks. An independent set contains no adjacent
points, including the pair across the end of the cyclic order. Since
every nonempty old complement contains a full block, there are no
collisions. The downset property accounts for all intersections with
a mask, so the family of complements is intersection-closed. Moreover,
removing one point from a nonempty old complement leaves both a partial
block and a consecutive pair. The result can be neither an old
complement nor a mask. Every deletion from a mask is possible, including
the deletion to the empty complement. It follows that $`e_i=r`$ for all
points $`i`$.

It remains to choose the downset to meet (1). Give each independent
$`j`$-set weight $`D-Bj/n`$. A union of orbits has integral total weight,
since equal point degrees give the left side of (1). A full orbit
(length $`n`$) has weight
```math
w_j=Dn-Bj.
```
Consecutive full-orbit weights are coprime since $`\gcd(Dn,B)=1`$.

Let $`S_j`$ be the total weight of all independent sets of sizes $`1`$
through $`j`$, and $`S_0=0`$. For $`1\le j\le 2\eta n`$, at least
$`\binom{\lfloor n/6\rfloor}{j}/n`$ full orbits exist. Indeed, choose
$`j`$ points from $`1,3,\dots,2\lfloor n/6\rfloor-1`$. Each choice has a
unique longest gap around the cycle, ruling out a nontrivial rotational
stabilizer. At $`j=\lfloor\eta n\rfloor`$ the binomial coefficient is
at least $`2^j`$ by the product formula, so this layer alone has weight
exceeding $`T`$ for large $`t`$.

Let $`\ell`$ be the first index with $`S_\ell\ge T`$. Then
$`\varepsilon n\le\ell\le\eta n`$ for all large $`t`$ and some fixed
$`\varepsilon>0`$. Indeed choose $`\varepsilon<\eta`$ with
$`C h_2(\varepsilon)<\log_2 M`$, where $`h_2`$ is binary entropy in bits.
There are at most $`2^{n h_2(\varepsilon)}`$ subsets of size at most
$`\varepsilon n`$, since under independent inclusion with probability
$`\varepsilon`$ each has probability at least $`2^{-n h_2(\varepsilon)}`$.
Their total weight is $`o(T)`$. Each of the layers $`\ell-1,\ell,\ell+1`$
therefore has exponentially many full orbits, of positive weight
$`\Theta(n)`$, by the same binomial estimate. Shorter orbits in layer
$`j`$ cost at most $`w_j`$.

Start with all layers up to $`\ell-1`$, including the empty set for
closure but counting only nonempty masks. Put $`P=T-S_{\ell-1}`$ and
$`u=w_\ell`$. Thus $`0<P\le S_\ell-S_{\ell-1}`$.

**Small remainder.** If $`P\le n^6`$, choose $`0\le x<u`$ with
$`xw_{\ell-1}\equiv-P\pmod u`$. Add $`(P+xw_{\ell-1})/u`$ full orbits
at level $`\ell`$. Remove $`x`$ full orbits at level $`\ell-1`$ containing
no subset of an added member. Only polynomially many orbits are used
or forbidden, so these choices are possible. The downset condition
persists and the nonempty sets have total weight $`T`$.

**Large remainder.** If $`P>n^6`$, put $`v=w_{\ell+1}`$ and $`K=4Bn`$.
Reserve $`K`$ full orbits at level $`\ell+1`$. Include now at level $`\ell`$
all their immediate subsets. These occupy at most $`K(\ell+1)`$ orbits,
of total weight $`O_B(n^3)`$. Reserve also $`K`$ full level-$`\ell`$ orbits
outside these subsets. Add unreserved, unused level-$`\ell`$ orbits in
any order until the next one would take the outstanding weight below
$`uv`$, or until none are left. The final outstanding weight $`P'`$ satisfies
```math
uv\le P'\le Ku.
```
The lower bound held after including the immediate subsets and was
preserved. A stop before exhaustion gives $`P'<uv+u\le Ku`$. At
exhaustion only the $`K`$ reserved level-$`\ell`$ orbits are unused in
that layer, and the initial $`P`$ did not exceed its total weight.
Choose $`0\le z<u`$ with $`zv\equiv P'\pmod u`$. Then
$`0\le(P'-zv)/u\le K`$ and $`z<K`$. Add $`z`$ reserved orbits at level
$`\ell+1`$ and $`(P'-zv)/u`$ reserved orbits at level $`\ell`$. All
necessary subsets are already present, and (1) holds.

Both cases retain the singleton masks for large $`t`$. All nonempty masks
have weight between $`D/2`$ and $`D`$, so $`R=\Theta(M^t)`$ and
$`n=\Theta(\log m)`$. Only $`o(R)`$ masks have size below $`\varepsilon n`$.
Counting incidences gives $`rn\ge\varepsilon n(R-o(R))`$. Hence
$`r=\Omega(m)`$, proving assertion 2.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

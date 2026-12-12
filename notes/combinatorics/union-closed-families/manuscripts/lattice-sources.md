# A reduction to weighted lattices on source components

[Back to the collection overview](../README.md)


Consider a finite lattice $`L`$ with at least two elements. Write $`J(L)`$
for its nonzero join-irreducibles. Call $`j\in J(L)`$ rare at level $`b`$
under a positive weight $`w`$ if
```math
\Pr_w(j\le x)=\frac{\sum_{x\ge j}w(x)}{\sum_{x\in L}w(x)}\le b.
```
A weight is antitone if $`x\le y`$ implies $`w(x)\ge w(y)`$.

The ordinary lattice formulation of Frankl's union-closed sets conjecture
asks for a rare join-irreducible at level $`1/2`$ under constant weights
in every such lattice, see [BS13](../references.md), Theorem 2.
Indeed, adjoin the empty set to a union-closed family if necessary
and complement the rows in their union. This intersection-closed
family contains its ground set, hence is a lattice under inclusion.
For $`j\in J(L)`$ choose a point in $`j`$ outside its unique lower cover.
By intersecting with $`j`$, a row contains that point if and only if it
contains $`j`$. Rarity gives abundance before complementation. Conversely
the family
```math
\mathcal F(L)=\{\,\{j\in J(L):j\nleq x\}:x\in L\,\}
```
is union-closed, since the map takes meets to unions. It reverses the
order and is injective since each element is the join of the
join-irreducibles below it. Antitone weights on $`L`$ become increasing
weights on $`\mathcal F(L)`$.

## The local equivalence

Draw an arc $`p\to q`$ on $`J(L)`$ when some $`z\in L`$ satisfies
```math
z\lt z\vee q\lt z\vee p.
```
For a nonempty $`D\subseteq J(L)`$ let $`K(D)`$ consist of all joins of
subsets of $`D`$, including zero. Its joins agree with those of $`L`$.
In its inherited order it is itself a lattice, with meet given by the
join of all common lower bounds in $`K(D)`$. Its join-irreducibles are precisely
$`D`$, which retain join-irreducibility and generate $`K(D)`$.

**Theorem.** For every finite lattice $`H`$ with at least two elements
and $`0<b<1`$, the following are equivalent.

1. For every positive antitone weight on $`H`$ some $`j\in J(H)`$ is
   rare at level $`b`$.
2. Every finite $`L`$ admitting a nonempty $`D\subseteq J(L)`$ with
   $`K(D)\cong H`$ and no arc from $`J(L)\setminus D`$ into $`D`$ has a
   rare join-irreducible at level $`b`$ under constant weights.

In fact in the second assertion the witness can be taken in $`D`$,
even under any positive antitone weight on $`L`$.

### Projecting weights

Let $`\pi(x)`$ be the join of $`d\in D`$ below $`x`$. This is the largest
member of $`K(D)`$ below $`x`$. For $`a\le c`$ in $`K(D)`$ we inject the
fibre at $`c`$ into the fibre at $`a`$, taking each point downward.

Take $`x`$ with $`\pi(x)=c`$. Write $`c=c_0<c_1<\cdots<c_t=x`$ by setting
$`c_i=c_{i-1}\vee p_i`$ for irreducibles $`p_i`$ outside $`D`$. To do this,
adjoin the join-irreducibles below $`x`$ and skip redundant steps.
Starting at $`a_0=a`$, set $`a_i=a_{i-1}\vee p_i`$ with the same choices.
Then $`a_i\le c_i`$. If $`q\in D`$ first appears below $`a_i`$ at step $`i`$,
then
```math
a_{i-1}\lt a_{i-1}\vee q\le a_{i-1}\vee p_i .
```
Strict inequality on the right is forbidden by the arc hypothesis.
Equality gives $`p_i\le c_{i-1}`$ since $`q\le x`$ implies $`q\le c`$.
This contradicts $`c_{i-1}<c_i`$. Thus $`\pi(a_t)=a`$.
The map $`x\mapsto a_t`$ is injective since $`c\vee a_t=x`$.

Consequently $`v(c)=\sum_{\pi(x)=c} w(x)`$ is antitone. It is positive
since $`\pi`$ fixes $`K(D)`$, and for $`d\in D`$ the events $`d\le\pi(x)`$ and
$`d\le x`$ agree. This proves the first implication and its strengthening.

### Lifting a weighted counterexample

Suppose all join-irreducibles of $`H`$ have probability at least
$`b+\delta`$ for some $`\delta>0`$ under a positive antitone weight $`w`$.
We need an ordinary counterexample in which the specified copy of $`H`$
survives with no incoming arc.

First obtain an auxiliary finite lattice $`A`$ with all join-irreducible
probabilities strictly above $`b`$ under uniform counting. Here we use
the type argument in [Peng26](../references.md), §9, proof of
Theorem 9.1, and include the details. Approximate and normalize $`w`$
by a positive rational antitone probability $`\nu`$ retaining strict
inequalities, for instance by rounding all weights up on the same
sufficiently fine grid. In $`H^s`$, for large $`s`$ divisible by the
common denominator, take the downset of the words of type $`s\nu`$.
Include the top word as well. This gives a lattice $`A`$ since it is
closed under meets. Its join-irreducibles are the copies of those of
$`H`$ supported in one coordinate. Indeed the downset contains every
single-coordinate word, as type words can have a top symbol anywhere.
Every member is the join of the indicated irreducibles below it,
including the top word. Their join-irreducibility follows from their
unchanged lower intervals.

Every word in the downset has product mass at least that of a type
word. Thus uniform probability of any event in the downset is at most
its $`\nu^{\otimes s}`$ probability divided by the product probability
of the type. The latter is at least $`(s+1)^{-|H|}`$, since the type is
a mode among at most $`(s+1)^{|H|}`$ types. Moving a count from an overfull
to an underfull symbol increases multinomial probability, proving the
mode assertion. For $`j\in J(H)`$ the empirical fraction of coordinates
above $`j`$ concentrates exponentially about its mean $`p_j`$ under the
product law. For example, the probability of falling below $`p_j-\epsilon`$
is at most
```math
\left[(1-p_j+p_j e^{-t})e^{t(p_j-\epsilon)}\right]^s
```
for $`t>0`$, with base strictly below one for small $`t`$ by differentiation
at zero. Thus its mean on the downset eventually exceeds $`b`$. By
symmetry this holds in each coordinate, and adding the top cannot
decrease it. This constructs $`A`$ simultaneously for every $`j`$.

Set $`N=|A|`$ and $`P=H^k`$ for a positive integer $`k`$ to be chosen.
For $`x\in P`$ put
```math
W(x)=\prod_{i=1}^k\frac{w(x_i)}{w(1)},\quad
 d(x)=\lfloor\log_N W(x)\rfloor,\quad M=d(0).
```
Let $`B(x)\in A^M`$ be zero on the first $`d(x)`$ coordinates and top on
the rest. Then $`B`$ is isotone and $`B(0)=0`$. Define
```math
L=\{(x,R)\in P\times A^M: R\ge B(x)\}.
```
This lattice has componentwise meets and join
```math
(x,R)\vee(y,S)=(x\vee y,R\vee S\vee B(x\vee y)).
```
Uniform counting projects to weights $`N^{d(x)}`$ on $`P`$. Their
normalized density relative to the product law proportional to $`W`$
is at most $`N`$, since $`W/N<N^d\le W`$. Under the product law the
empirical fraction above a fixed $`j\in J(H)`$ has mean at least
$`b+\delta`$ and variance at most $`1/(4k)`$. Under the rounded weights
the mean changes by at most $`N/(2\sqrt{k})`$, by bounding the expected
absolute deviation. Choose $`k`$ large enough to keep the mean above
$`b`$. Symmetry again gives this bound in each individual coordinate.

The join-irreducibles of $`L`$ are the lifts $`(j,B(j))`$ for $`j\in J(P)`$
and the elements $`(0,a)`$ for $`a\in J(A^M)`$. They generate $`L`$ by
the join formula. Each lift is irreducible since a join giving first
coordinate $`j`$ has an operand already with first coordinate $`j`$, and
$`B(j)`$ is minimal there. The others have unchanged lower intervals.
A lift lies below $`(x,R)`$ exactly when $`j\le x`$. For each $`(0,a)`$
the corresponding coordinate of $`R`$ in a fibre is either uniform in
$`A`$ or fixed at top. Thus every irreducible has probability above $`b`$.

Adjoining $`(0,a)`$ never changes the first coordinate, so cannot have
an arc into the lifts. Adjoining a lift gives
$`(x\vee j,R\vee B(x\vee j))`$. Hence strict comparisons between such
joins are exactly the strict comparisons of their first coordinates.
Lifts in different blocks have no arcs between them. The lifts from one
block of $`P`$ form the desired $`D`$, since $`x\mapsto(x,B(x))`$ preserves
joins. This contradicts assertion 2 and completes the proof.

## Consequences for the half threshold

For any $`m\ge1`$ the antitone assertion on all $`H`$ with at most $`m`$
join-irreducibles is equivalent to the ordinary assertion on all
lattices having a source strongly connected component of size at most
$`m`$. In one direction use that component for $`D`$. In the other, any
nonempty $`D`$ of size at most $`m`$ with no incoming arc contains such
a component. In particular a smallest antitone counterexample must
have a strongly connected graph.

More generally, if $`\mathcal F(K(D))`$ satisfies any of the
[conditions on occurrences in generators](three-generators.md), the
projection gives a rare point in $`D`$ for every positive antitone weight
on $`L`$. There is no size restriction on $`D`$ in this application.

**Small components.** A source component with at most eight vertices
always suffices at level $`1/2`$. To see this, let $`d=|J(H)|`$ and
$`\mathcal F=\mathcal F(H)`$. This is a separating family on $`d`$ points
since distinct join-irreducibles generate distinct filters. Define
```math
\Delta=\sum_{A\in\mathcal F,\;0<|A|\lt d/2}(d-2|A|).
```
If $`\Delta\le\lfloor(d-1)^2/4\rfloor`$, the average set size under
every increasing probability on $`\mathcal F`$ is at least $`d/2`$.
It suffices to check the sum of $`2|B|-d`$ in any nonempty upper ideal.
The full set offsets the empty set if present. If the ideal has a
member $`A`$ with $`0<|A|<d/2`$, for each point $`i`$ outside $`A`$ the
largest row avoiding $`i`$ contains $`A`$ and thus lies in the ideal.
These rows are distinct by separation. Order the outside points by
increasing frequency in $`\mathcal F`$, breaking ties arbitrarily.
For the point at position $`r`$, every later point occurs in a row
omitting it, so its largest avoiding row has size at least $`d-r`$.
The positions $`1\le r<d/2`$ therefore contribute surplus at least
$`\sum_{1\le r<d/2}(d-2r)=\lfloor(d-1)^2/4\rfloor`$, covering $`\Delta`$.

If the antitone assertion failed on $`H`$, the construction of $`L`$
would yield an ordinary counterexample $`\mathcal F(L)`$ containing
$`\mathcal F(H)`$ on a single block. Indeed set all other blocks and all
coordinates of $`R`$ to top. Such a counterexample contains no singleton
or pair by the injections adjoining that row. Nor can three triples
through one point occur, by [V04](../references.md), Theorem 2.21.
Hence $`\mathcal F(H)`$ has at most $`\lfloor2d/3\rfloor`$ triples.
For $`d\le6`$ we have $`\Delta=0`$, and for $`d=7,8`$ we obtain
$`\Delta\le4,10`$ respectively. In every case the preceding criterion
contradicts failure.

For example an upper semimodular lattice with at most eight nonatom
join-irreducibles satisfies the antitone assertion at level $`1/2`$.
Indeed adjoining an atom either fixes $`z`$ or gives an upper cover of
$`z`$, by upper semimodularity. No atom has an outgoing arc. Thus one
can take all nonatom irreducibles for $`D`$ if any exist, and otherwise
any singleton. Arbitrarily large strongly connected source components
remain outside the small-component argument.


---

[References](../references.md) · [Reproducible certificates](../code/README.md)

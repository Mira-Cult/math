# Four serial symmetric exchanges

**Theorem.** Given two bases of a finite matroid of rank at least four,
there are four distinct occurrences on each side that can be exchanged
serially, keeping both sets bases after each swap. When $`|A-B|\ge4`$,
one can choose the swaps entirely outside $`A\cap B`$ by first
contracting the common elements.

For the general length-four question see [Oki and Schwarcz,
§1.1, p. 3](../references.md#serial-prefixes). The choice of the
four rows matters, as shown by the [prescribed-four
counterexamples](prescribed-four.md).

Use the disjoint occurrence restriction on bases $`A,B`$ of rank $`n`$.
In rank four the [prescribed triple theorem](prescribed-three.md)
leaves just one swap, and rank five has a [direct proof](rank-five.md)
of the full ordering. Assume $`n\ge6`$ and suppose there is no four-step prefix. The rows are $`A`$ and
the columns are $`B`$. Use $`P,Q`$ for fundamental supports in $`M,M^*`$,
respectively. Thus $`P`$ contains the cell $`(x,y)`$ when $`A-x+y`$ is a
basis of $`M`$, and analogously for $`Q`$. A cell in both is *visible*.

## Initial supports and triples

Each column has at least $`n-2`$ entries in each support. Indeed, exchange
that column $`y`$ with a symmetric mate $`x`$. In the resulting pair, the
old row $`x`$, now a column, has the same support on $`A-x`$ as $`y`$ did in
each matroid. This follows from the common fundamental circuit before
and after the pivot. If the support in one matroid omitted three rows,
apply the [prescribed triple theorem](prescribed-three.md) to those
rows in the resulting pair.
The three partners cannot include $`x`$, since it is spanned in that
matroid by the rows outside the triple. Appending the three steps gives
four, a contradiction. Interchanging the bases and using duality proves
the same bound for rows.

## The six-element case

Let $`n=6`$ and fix any column triple $`V`$. Reach a serial exchange of
$`B-V`$ for a row triple $`A-U`$, using the prescribed triple theorem
with the bases interchanged. The two current bases are $`U\cup(B-V)`$
and $`V\cup(A-U)`$. Contract $`A-U`$ in $`M`$ and separately in $`M^*`$,
then restrict to $`U\cup V`$. In both rank-three projections, $`U,V`$
are bases.

For each $`v\in V`$ the possible replacements of $`v`$ by members of
$`U`$ in the two projections are nonempty and disjoint. A common
replacement would give a fourth step in the current bases.
Thus in at least one projection the only replacement is a single
$`u\in U`$. In this projection the pair $`\{u,v\}`$ is the fundamental
cocircuit of $`v`$ relative to $`V`$. It is also the fundamental
cocircuit of $`u`$ relative to $`U`$. Hence among the three columns
$`V`$ only $`v`$ can replace $`u`$ in that projection.

It follows that for each $`V`$ there are at least three choices of
a row and one of the two initial supports such that the row misses
exactly two columns of $`V`$ in that support. Indeed the projected
test on $`U`$ is the original test on $`A`$, and distinct $`v`$ give
distinct choices. Any one of the twelve choices of a row and support
can contribute to at most four triples since it misses at most two
columns in all. This gives $`3\binom63\le12\cdot4`$, a contradiction.

## Finding two rows for the same column triple

Now $`n\ge7`$. For a column triple $`V`$, call a row an *anchor* if at least two of its
three cells are visible and every cell belongs to at least one support.
Any feasible triple exchange using $`V`$ and an anchor is serially
reachable. Indeed contract the other rows in both matroids and restrict
to the two triples, which are now common bases. Dualizing these two
minors gives the same exchange problem with the support matrices
transposed and the same prefix tests. In a nonserial pair of rank three,
a column visible twice must have precisely those two positions as both
supports, ruling out the anchor.

For clarity, this last rank-three observation needs no orthogonality.
Let $`x,i,j`$ be the rows and let $`b`$ be visible at $`x,i`$. Contract $`b`$
in both matroids. Relative to the basis $`i,j`$, the other two columns
must have nonempty disjoint supports in the two contractions. Otherwise
we could start with $`x`$ for $`b`$, make one more exchange and finish at
the given triple. Thus the columns have the two opposite types
$`(i,j),(j,i)`$, indicating singleton supports. The element $`x`$ is not
spanned by $`j`$ in either contraction, by visibility at $`i`$. Starting
instead by exchanging $`i`$ for $`b`$, the column of type $`(i,j)`$ cannot
replace $`j`$ in both contractions. It does so in the second, hence $`x`$
is parallel to $`i`$ in the first. The opposite type proves the same in
the second. This gives the claimed support of $`b`$.

Some $`V`$ has at least two anchors. For each row put $`d`$ equal to the
number of visible cells and $`e`$ to the number belonging to exactly one
support. Then $`d\ge n-4`$ and $`2d+e\ge2n-4`$. The row anchors
```math
 \binom d3+e\binom d2\ \ge\ \binom{n-2}3
```
triples, by considering $`d=n-4,n-3`$ and $`d\ge n-2`$.
The average number of anchors is therefore at least
$`(n-3)(n-4)/(n-1)\ge2`$.

## Changes of the row triple

Fix such a $`V`$. By the prescribed triple theorem with the roles
interchanged, some row triple $`U`$ is serially exchangeable with $`V`$.
Consider any such reachable state with $`V`$ fixed. Put
$`X=A-U`$, $`Y=B-V`$. The current bases are $`X+V`$ and $`Y+U`$.

Use current fundamental supports for these bases. Write $`P_y,Q_y`$
for the two supports of $`y\in Y`$ restricted to $`X`$, and $`P(x),Q(x)`$
for the sets of $`u\in U`$ in whose respective supports $`x\in X`$ lies.
We have
```math
 P_y\cap Q_y=\varnothing,\qquad
 P(x)\cap Q(x)\ne\varnothing.
```
The first assertion is the absence of a fourth step. The second
follows by symmetric exchange at $`x`$. A label $`u\in P(x)\cap Q(x)`$
is a *mate* of $`x`$. Call this pivot *safe* if the changed triple
$`U-u+x,V`$ is serially reachable from the original pair. Safety is
about the new state, independently of the sequence reaching it.

Direct an arc $`x\to z`$ between fresh rows if some $`y\in Y`$ has
$`x\in P_y`$ and $`z\in Q_y`$. Every vertex has at least two successors.
Indeed after contracting $`V`$ and restricting to $`X+Y`$, the two sets
$`X,Y`$ are bases of each minor, so every $`x`$ belongs to some $`P_y`$.
Every $`Q_y`$ has size at least two. A singleton would make $`y`$ parallel
to its sole neighbor in the second minor. That neighbor would then
have singleton support relative to $`Y`$. But this reverse support is
the initial $`P`$-support of the row restricted to $`Y`$, of size at least
$`n-2-3\ge2`$.

If $`x\to z`$, we have the implications
```math
 \begin{aligned}
 x\leftrightarrow u\text{ safe}&\implies u\notin P(z),\\
 z\leftrightarrow v\text{ safe}&\implies v\notin Q(x).
 \end{aligned}
```
For the first, suppose $`u\in P(z)`$ and use a witnessing $`y`$.
On rows $`x,z`$ the first supports of $`u,y`$ are $`\{x,z\},\{x\}`$,
and the second supports are $`\{x\}`$ or $`\{x,z\}`$ for $`u`$ and
$`\{z\}`$ for $`y`$. These force independence in both rank-two
projections, giving a fourth exchange $`z\leftrightarrow y`$ after
reaching the changed triple. The other implication interchanges
the two matroids.

Consequently, if $`x,z`$ share a mate and at least one pivot with that
mate is safe, there is no arc between them in either direction. Hence
```math
 |P(x)\cap Q(z)|\ge2,\qquad |P(z)\cap Q(x)|\ge2.\qquad\text{(1)}
```
Indeed the fundamental cocircuit at $`x`$ in $`M`$ and that at $`z`$ in
$`M^*`$ relative to $`X+V`$ have no common element in $`Y`$ because there
is no arc. They meet in the shared mate in $`U`$, so orthogonality
forces at least a second element there.

**Claim.** If $`x`$ has a safe mate $`u`$ and every pivot with an element
of $`U-u`$ is safe, then $`u`$ mates only $`x`$ and all pivots are safe.

First, no vertex has two safe mates. Otherwise every successor has
first support in $`U`$ contained in the remaining singleton, by the arc
implications. This sole possible label must be a mate. If the label
is different from $`u`$, two successors contradict (1). If it is $`u`$,
a successor other than $`x`$ contradicts (1) with $`x`$. There are at
least two successors, proving the assertion.

Now consider the successors $`z`$ of $`x`$. Each has $`P(z)\subseteq U-u`$,
so all its mates are safe and avoid $`Q(x)`$. Two successors $`z,w`$ cannot
share a mate. Otherwise (1) forces $`P(z)=P(w)=U-u`$ and both $`Q(z),Q(w)`$
to contain $`U-u`$, giving two safe mates. Therefore $`U-Q(x)`$ contains
at least two distinct labels, so $`Q(x)=\{u\}`$. By (1) no other
vertex mates $`u`$. This proves the claim.

In particular it is impossible for all pivots to be safe. Applying
the claim to a mate of each vertex then requires $`|X|\le|U|=3`$.

Finally, insert one anchor into $`U`$ if necessary by pivoting with
any of its mates. The resulting state is reachable by the anchor
property. If both anchors are now present, every change of one row
keeps an anchor, which is impossible. Otherwise write $`u`$ for the
present anchor and $`x`$ for a missing one. Every pivot involving a
label in $`U-u`$ is safe, and every pivot at $`x`$ is safe. If $`x`$ can
replace any label other than $`u`$, we again get a state with two
anchors. Thus it mates $`u`$ and the claim applies, giving the final
contradiction.

# Simultaneous comparisons over one predicate and order

For [positive-fragment membership](../README.md#positive-fragment-membership) consider the
[graph comparison problem](graph-hardness.md) over $`0<1`$ at
radius zero. Write $`u\sqsubseteq_k v`$ for preservation from $`u`$
to $`v`$ of every positive two-variable sentence of rank at most
$`k`$ with order alone. Write $`u\equiv_k v`$ for ordinary
two-variable equivalence at that rank, and $`u\preceq v`$ for
pointwise inclusion at equal length.

**Theorem.** Given any finite directed graph and regular binary
word languages $`L_v`$ at its vertices, one can decide whether for
every $`k\ge1`$ there are $`w_v\in L_v`$ satisfying
$`w_i\sqsubseteq_k w_j`$ on every edge $`i\to j`$.

The graph need not be acyclic. With sufficiently many zeros in the
lower word and ones in the upper word, matching the two ends
suffices. Otherwise we keep a bounded list of occurrences of the
rarer letter between two long constant runs.

## Comparing ends and arbitrary interiors

A word containing at least $`4q^2`$ copies of a letter $`a`$ has
a cut where inserting arbitrarily many copies of $`a`$ preserves
ordinary rank $`q`$. Indeed, if a single run contains $`2q`$ copies,
cut after $`q`$ of them. Otherwise there are more than $`2q`$ runs
of $`a`$. Group each of the first $`2q`$ with the following run of
the other letter and cut after $`q`$ groups. In either case use
the [middle-factor lemma and concatenation](separation.md#approximating-ordinary-rank-equivalence).

Suppose

```math
u=PUS,\qquad v=P'VS',\qquad P\preceq P',\quad S\preceq S',
   \qquad |P|,|S|\ge8q^2,
```

where $`U`$ has at least $`4q^2`$ zeros and $`V`$ at least $`4q^2`$
ones. We claim $`u\sqsubseteq_q v`$.

At the left end there are at least $`4q^2`$ zeros in $`P`$ or at
least $`4q^2`$ ones in $`P'`$, by pointwise comparison. Choose one
such letter and a cut for inserting it in the corresponding
factor, splitting the opposite factor at the same coordinate.
Do the same at the right end in $`S,S'`$. Denote by $`R,T`$ the
portions of $`u,v`$ between the two cuts, including $`U,V`$
respectively. Outside those portions the words already compare
pointwise. Make the following insertions, according to the
choices on the left and right.

| Choices | Lower portion | Upper portion |
| --- | --- | --- |
| $`0,1`$ | $`0^{\lvert T\rvert}R`$ | $`T1^{\lvert R\rvert}`$ |
| $`1,0`$ | $`R0^{\lvert T\rvert}`$ | $`1^{\lvert R\rvert}T`$ |
| $`0,0`$ | $`0^{\lvert T_1\rvert}R0^{\lvert T_2\rvert}`$ | $`T_1 1^{\lvert R\rvert}T_2`$ |
| $`1,1`$ | $`R_1 0^{\lvert T\rvert}R_2`$ | $`1^{\lvert R_1\rvert}T1^{\lvert R_2\rvert}`$ |

In the third row split $`T=T_1T_2`$ at a cut for inserting ones
inside $`V`$. In the fourth split $`R=R_1R_2`$ at a cut for inserting
zeros inside $`U`$. In each row the modified words compare
pointwise. All insertions preserve ordinary rank $`q`$ since
insertions in distinct factors can be combined by concatenation.
Positivity proves the claim.

## Lists of exceptional letters

A list for background $`0`$ records $`m\ge0`$ occurrences of $`1`$
and the lengths $`d_0,\ldots,d_m`$ of the intervening zero gaps,
including the two outer gaps. Entries are natural numbers or
$`\infty`$. Require $`d_0=d_m=\infty`$, also when $`m=0`$. A realization
at threshold $`t`$ takes every finite entry literally and replaces
each infinite entry by an arbitrary integer at least $`t`$.

For two lists require a strictly increasing injection $`i\mapsto j_i`$
of the lower ones into the upper ones, with

```math
1+d_i=\sum_{h=j_i}^{j_{i+1}-1}(1+d'_h)
                             \quad(1\le i\lt m).                 \tag{1}
```

Primes denote the upper gaps and sums use absorbing infinity.
This condition is equivalent to the existence at every threshold
of pointwise comparable realizations, allowing new lengths at
each threshold.

Indeed, given the injection take any upper realization at threshold
$`t`$. Copy precisely the selected ones into a lower word of the
same length, filling the remaining positions with zeros. Equation
(1) gives exactly the finite gaps and at least $`t`$ for the infinite
ones, including the outer gaps by the upper list convention.
Conversely use the injection from pointwise comparison and pass
to a subsequence of growing thresholds on which this injection is
fixed. Taking limits of distances gives (1).

We also need two facts connecting lists and rank.

* All realizations of one list at threshold $`2q`$ are ordinarily
  rank-$`q`$ equivalent by the middle-factor lemma and concatenation.
  An injection thus gives positive comparison at rank $`q`$ for
  **any** two such realizations.
* Suppose that for arbitrarily large ranks $`k`$ there are positive
  comparisons at rank $`k`$ between realizations of the two lists
  at thresholds tending to infinity. Then (1) has an injection.
  Fix $`t`$ and choose an ordinary rank $`h`$ forcing the prescribed
  finite gaps, the exact numbers of ones and the lower bounds $`t`$
  on infinite gaps. Indeed, use scattered sequences to count ones.
  Given exactly $`m`$ ones, test whether gap $`i`$ contains at least
  $`s`$ positions with a scattered sequence of $`i`$ ones, $`s`$
  unrestricted positions and $`m-i`$ ones. The nested chain tests
  use two variable names. For large $`k`$, the positive comparison
  supplies pointwise comparable representatives of the ordinary
  rank-$`h`$ classes by the
  [one-edge theorem](forest-gluing.md#the-statement-and-rank-bound).
  These are comparable realizations at threshold $`t`$. Apply the
  equivalence just proved.

For background $`1`$ record the occurrences of $`0`$ instead, and
apply (1) with the edge reversed. Bit complementation and reversal
of the comparison preserve the two facts. In particular a positive
sentence on complemented bits, negated and pushed to atoms, is
again positive in the original bits at the same rank.

## A finite-state criterion with lists

Treat each weakly connected component separately. Choose finite
automata for $`L_v`$ reading one letter per transition. First test
for words in all the languages comparing pointwise on every
edge by a synchronized product. These suffice for all ranks.
The alternative criterion uses the following data.

1. Partition the vertices into $`Z,D,O`$, with $`Z`$ closed under
   predecessors and $`O`$ under successors. At vertices in $`Z`$
   use lists of background zero and in $`O`$ lists of background
   one. On every edge internal to $`Z`$ or internal to $`O`$ require
   the corresponding injection test above.
2. At each vertex choose states $`a_v,b_v`$ and paths
   $`X_v`$ from an initial state to $`a_v`$, $`P_v`$ from $`a_v`$ to
   itself, $`S_v`$ from $`b_v`$ to itself, and $`Y_v`$ from $`b_v`$ to
   a final state. Both loops must be nonempty. For each of the
   four families of paths require pointwise comparison of their
   labels along every edge. We use the same notation for a path
   and its label. At vertices with lists the two loops must use
   only the background letter.
3. Between $`a_v`$ and $`b_v`$ require paths with arbitrarily many
   copies of **both** letters simultaneously for $`v\in D`$. For
   $`v\in Z\cup O`$ require paths realizing the given list at
   arbitrarily high thresholds.

For fixed lists and vertex classes all these requirements are
decidable. Use synchronous products for the four path families.
The condition at $`D`$ can be checked by requiring at least $`N`$
copies of each letter, with $`N`$ the maximum number of states of
a vertex automaton. On a witnessing path each letter then occurs
in a closed subpath. One can insert arbitrarily many copies of
each such closed walk at its starting occurrence on the original
path. For the lists use a finite path test with threshold $`N`$.
Each long gap contains a closed nonempty walk and can be pumped
independently.

To see sufficiency fix $`q`$ and take the accepted words

```math
X_v P_v^n U_v S_v^n Y_v
```

with $`n\ge8q^2`$ and $`U_v`$ from item 3, using threshold $`4q^2`$
for lists and at least that many copies of each letter at $`D`$.
On an edge inside either list class, adding the two loops to
the middle words just lengthens the infinite outer gaps. Apply
the list comparison and append $`X_v,Y_v`$ on the respective
sides. More explicitly, use the pointwise comparable realizations
as ordinary rank-$`q`$ representatives of the middle portions
including the loops, then restore the comparable outer factors
by concatenation. On any other edge the lower middle word has
at least $`4q^2`$ zeros and the upper one at least $`4q^2`$ ones,
by closure of $`Z,O`$. The first comparison argument applies
with the loops included in the matched ends.

Conversely suppose there are witnesses for arbitrarily high
ranks. If some vertex has bounded length on an infinite
subsequence, passage to a further subsequence gives fixed words
of the same length throughout the component, comparing pointwise.
Indeed rank $`k`$ detects lengths clipped at $`k`$ by structural
chain tests and detects the bit at any given position once $`k`$
is large. For the latter use existential quantification and
strict chain tests requiring the exact number of predecessors.
Both structural polarities are allowed. The same tests work
from the other end.

Otherwise all lengths tend to infinity. Take a subsequence
on which the count of each letter in each word either is
constant or tends to infinity. Put vertices with bounded
ones in $`Z`$, those with bounded zeros in $`O`$, and the others
in $`D`$. Positive chains of ones and negated chains of zeros
give the required closure conditions.

Choose accepting paths. By successive extraction, pass to a
subsequence on which each fixed-length prefix and suffix of
every path eventually stabilizes, including the states. This
gives a joint infinite initial path and a joint infinite final
path read backwards. Along every edge their letters compare
pointwise by the position tests. Both paths are eventually
constant in the background letter on each list vertex. Beyond
these constant tails' starting points, pick a repeated tuple
of states on each joint path. This gives the four families of
item 2. In the forward path the first occurrence gives the
ends of $`X_v`$ and the repeat gives the loops $`P_v`$. In the
backward path use the same construction and restore the forward
direction to obtain $`Y_v,S_v`$.

Remove only $`X_v,Y_v`$ from the sampled words, leaving paths
from $`a_v`$ to $`b_v`$. At $`D`$ both letter counts still tend to
infinity. At a list vertex the number of exceptional letters
is fixed. Extract again so each gap is constant or tends to
infinity, giving the prescribed list. Both outer gaps tend to
infinity since every fixed number of letters after $`X_v`$ and
before $`Y_v`$ eventually consists of the background letter.
This proves item 3. Positive comparisons remain true at ranks
tending to infinity on the remaining middle words. Relativize
to positions with at least $`|X_v|`$ predecessors and at least
$`|Y_v|`$ successors, a fixed rank cost since the lengths of
these factors are common across vertices and the guards and
their complements are structural. The second rank fact for
lists gives all required injections.

## Bounding the lists

First move every list vertex with at least $`N`$ exceptional
letters to $`D`$. This preserves the closure requirements by
injectivity along each edge. The paths of item 3 at such a
vertex can supply arbitrarily many background letters and
at least $`N`$ exceptional letters. A closed subpath containing
an exceptional letter can be repeated without losing background
letters, proving the new requirement at $`D`$. All other retained
conditions stay valid. Every remaining list now has $`m<N`$.

Write $`s`$ for $`N`$ times the number of vertices. There are at most
$`s`$ finite gap entries in total. Among the $`s+1`$ disjoint intervals

```math
[H,NH],\qquad H=N(N+1)^j,\quad 0\le j\le s,
```

choose one containing no finite entry. Replace all entries at
least $`H`$ by infinity. Every newly infinite gap can be pumped
independently since it already had length at least $`N`$.

Each equality (1) persists. If its left gap was finite and
below $`H`$, every right gap in the sum was also below $`H`$.
If the left gap becomes infinite, it previously exceeded $`NH`$.
There must be a right gap at least $`H`$, since otherwise the
sum of at most $`N`$ terms each at most $`H`$ would be at most
$`NH`$. An equality originally infinite on both sides remains
so. This argument works in either orientation.

It now suffices to try lists with fewer than $`N`$ exceptional
letters and every finite entry below $`N(N+1)^s`$. The criterion
is therefore decidable.

## Space complexity

When the graph is part of the input and automata are explicit,
the problem is PSPACE-complete. Hardness already holds on directed
cycles, and also on paths with arbitrary prescribed orientations.

For the upper bound, enumerate the bounded lists, injections,
classes and states of the algorithm. Every choice takes polynomial
space, since each gap bound uses $`O((s+1)\log(N+1))`$ bits.
All path tests reduce to reachability with polynomially many
bits for a vertex. This includes the synchronous products and
the tests with counters for the prescribed finite and lower-bounded
lengths. A nonempty loop can be required by one flag. To see
the space bound directly, for vertices represented by $`b`$ bits
test reachability within $`2^b`$ steps by recursively guessing a
midpoint by enumeration and testing both halves, down to paths
of length at most one. The depth and space per level are polynomial.
A simple path suffices for reachability.

For hardness fix a deterministic polynomial-space decider for
any language in PSPACE. Use a one-tape machine with a marked
head and state, padding each configuration to the same polynomial
space bound on the given input. This model also simulates a
fixed number of tapes in polynomial space by storing them in
tracks with head marks and scanning to read and update the
marked cells. Use a fixed-length binary code for each cell
symbol, all codewords distinct and of the same Hamming weight,
for example singleton vectors. Comparable codewords are equal.

Construct a polynomial list of deterministic finite automata
on these encodings of computation histories. Check the following
conditions by separate automata.

* There is a nonempty list of complete configurations with the
  proper row lengths and one marked head per configuration. Only
  the last configuration is halting, and it is accepting.
* The initial configuration is correct.
* For each column use one automaton requiring in every two
  successive rows that the next cell there is the prescribed
  update from that cell and its two neighbors in the first row,
  including the fixed boundary convention.

The checks have polynomial size. A column automaton counts
positions within a row and remembers a fixed number of symbols,
since the update is local for a single tape. Make each automaton
additionally check the cell coding. Place the languages at
vertices of a directed cycle or an oriented path, repeating a
check if necessary to have at least three vertices. The
construction takes polynomial time.

An accepting computation gives a single word for every vertex.
Conversely, take witnesses at ranks tending to infinity. In the
bounded-length case the proof above gives pointwise comparable
words, hence one common word by equal code weights and weak
connectivity. This is an accepting computation. In the unbounded
case the limiting initial paths give comparable infinite streams,
again identical by the cell code. Every finite prefix of this
common stream extends to an accepted word for each check
separately. Consequently the stream starts correctly, has valid
complete rows, has no halting row, and every transition is legal.
A violation of any one of these conditions is visible in a finite
prefix to its respective automaton. This would be an infinite
run of a decider, which is impossible.

# Mutual positive comparison on an ordered alphabet

For [positive-fragment membership](../README.md#positive-fragment-membership) we show how to test mutual
preservation of positive two-variable sentences using the same
kind of two-tape graph as for [one direction](separation.md).
This extends the fixed-radius
[graph dichotomy](graph-hardness.md) to arbitrary directed graphs.

Let $`\Gamma`$ be a finite alphabet represented by bit sets, ordered
by inclusion. The logic on these words uses order alone. Write
$`u\equiv_q v`$ for ordinary two-variable rank-$`q`$ equivalence,
$`u\sqsubseteq_q v`$ for preservation of the positive sentences at
that rank, and $`u\sim_q v`$ for the conjunction of the two directions
of $`\sqsubseteq_q`$. Pointwise comparison at equal length is
$`\preceq`$. For $`A\subseteq\Gamma`$ write $`\uparrow A,\downarrow A`$
for its upward and downward closures in $`\Gamma`$.

**Theorem.** There is a relation $`J_q`$ recognized by a fixed
finite two-tape graph with counters testing the common lower
bound $`q\ge1`$, and a computable $`k(q)`$, such that

```math
\sim_{k(q)}\ \subseteq\ J_q
                          \subseteq\ \sim_q .
```


The difficulty is that two independent runs, one per direction,
could read the same two words in different orders. We use two
monotone paths in a grid. Between consecutive meetings their
order forces both factors to have bounds from the supports at
their ends. This gives a common factorization into three kinds
of pairs. The test reads each pair of factors independently,
consulting only their letters and the supports at their ends.

## Cuts admitting simultaneous changes

Number letters from one and cuts from zero. Write $`w(i,j]`$ for
the factor between cuts $`i\le j`$. A pass over a nonempty
$`A\subseteq\Gamma`$ is a word over $`A`$ containing all its letters.
Call $`A`$ supported at level $`t`$ at a cut if immediately before
and immediately after it there are $`t`$ successive passes over
$`A`$. Write $`C_t(i)`$ for the largest such alphabet at cut $`i`$
in the word under consideration, or the empty set if none exists.
It is well defined. The pure runs of passes immediately to the
left of one cut are suffixes of one another, so their alphabets
are nested.

We use three facts.

1. Suppose $`A`$ is supported at level $`t\ge2`$ at a cut $`i`$ of
   $`[l,r]`$, and some $`a\in A`$ is absent from $`w(l,r]`$. Then
   $`w(l,r]`$ is over $`A`$, and $`A`$ is supported at level $`t-1`$
   at **every** cut of $`[l,r]`$. Indeed on either side of $`i`$
   the interval does not exhaust even the first pass, which
   must contain $`a`$. There remain at least $`t-1`$ passes outside
   on each side. Extra letters in $`A`$ can be joined to a pass.
2. Consider any finite ordered sequence of disjoint replacements
   of factors $`w(i,j]`$, permitting $`i=j`$ and touching boundaries.
   For each replacement there must be a nonempty $`A`$ such that
   the old and new factors are over $`A`$ and there are $`q`$ passes
   over $`A`$ immediately before $`i`$ and immediately after $`j`$ in
   the original word. Then the result is ordinarily rank-$`q`$
   equivalent to the original. Different operations may have
   different alphabets and their surrounding passes may overlap.
3. In a finite graph with lower-bound counters we can guess
   annotations of cuts by supported alphabets at level $`q`$.
   All guessed supports must be correct and all true supports
   can be used simultaneously.

To prove fact 2, for $`q`$ rounds mark in each current open interval
the first and last occurrence of every letter present, starting
with the whole word. The marked positions and labels are unchanged
under these replacements, with positions tracked through the
unchanged portions. In the first round no marked letter can be
removed, and no insertion puts a letter outside the span of its
old first and last occurrences. For $`q>1`$, each changed factor
still lies in one open interval together with $`q-1`$ original
passes on either side. Indeed its innermost $`q-1`$ passes on each
side have every one of their letters occurring farther out on
both sides. Apply the same argument in each interval.

For clarity this marking suffices for rank $`q`$. Use the
[point types](separation.md#approximating-ordinary-rank-equivalence)
$`T_0`$ given by the letter and $`T_{h+1}`$ given by $`T_h`$ and
the two sets of $`T_h`$ types strictly to the left and right.
In corresponding cells after $`h`$ rounds, with marked positions
treated as singleton cells, equal letters have equal $`T_h`$
types. Induct from $`h=0`$. Within an old open cell the new
marks determine which letters lie to the left and right of a
position in any new cell. In all other old cells the letter
sets are also known from the marks. This proves the step.
The last marking round records the letter sets in the cells
after $`q-1`$ rounds, so the global $`T_{q-1}`$ sets agree, as
required.

For fact 3, work independently for each $`A`$. In a maximal factor
over $`A`$, the eligible cuts are an interval, possibly empty.
Guess an interval of cuts to annotate, or none. Verify $`q`$
passes before the interval and $`q`$ afterwards within that
factor. Count completed passes greedily, tracking the set of
letters seen since the previous completion. This uses the
[finite control and counters](separation.md#one-finite-graph-for-all-thresholds)
with start, tick and finish actions. In particular the same
annotation can be consulted repeatedly while a tape stays at
one cut.

## A pair of paths at high rank

For words $`x,y`$ put a grid on their cuts, $`x`$ horizontal and
$`y`$ vertical. A forward path uses the following unit steps,
with incoming coordinates $`(i,j)`$.

* A diagonal step requires $`x_{i+1}\le y_{j+1}`$.
* A horizontal step requires $`x_{i+1}\in\downarrow C_t^y(j)`$.
* A vertical step requires $`y_{j+1}\in\uparrow C_t^x(i)`$.

The superscript specifies the word of the cut. The level of
the path is $`t`$. A reverse path moves in the same directions
but with the letter order reversed. These definitions apply
also to subpaths. The supports are always taken in the full
words.

If a forward path at level $`q`$ runs from the origin to the
opposite corner, there are ordinary rank-$`q`$ representatives
of $`x,y`$ comparing pointwise in that direction. At a horizontal
or vertical move insert a witnessing letter in the stationary
word, using fact 2. Likewise a reverse path witnesses the other
direction. All insertions are in path order.

Conversely for any $`Q\ge1`$ there is a computable $`k`$ such that
$`u\sim_k v`$ gives words $`x\equiv_Q u`$, $`y\equiv_Q v`$ with both
paths at level $`Q`$, each from the origin to the opposite corner.
Here are the details. Put $`s=|\Gamma|`$ and let $`f_s(Q)`$ be the
[ordinary approximation bound](separation.md#approximating-ordinary-rank-equivalence)
for $`H_{Q,\Gamma}`$. Choose $`k`$ from the
[one-edge theorem](forest-gluing.md#the-statement-and-rank-bound)
for ordinary rank $`f_s(Q)`$. Apply it separately to the two
directions. We obtain two representatives of each word,
ordinarily equivalent to it at that rank, one comparing to a
representative of the other word in each direction.

Apply the construction of $`H_{Q,\Gamma}`$ simultaneously to
$`u`$ and its two representatives. It gives a common sequence
$`x`$ of retained letters, with each of the three words obtained
by inserting factors over alphabets supported at level $`Q`$ at
the corresponding cuts of $`x`$. To see this directly, in the
rank-bound proof cut off the first occurrences requested by
the fixed enumeration, and the last occurrences from the right
when all $`2Q`$ passes succeed. These deterministic cuts succeed
or fail together on all three words by the same first and last
occurrence rank estimates. Keep the requested letters and recurse
on the smaller alphabets in all intervening factors as there.
Only in the full-pass alternative discard the unrestricted
middle in all three words. The retained requested letters
still supply the $`Q`$ passes over the current alphabet on either
side, even after the recursive discards. This proves the
assertion by induction on alphabet size, and fact 2 gives
$`x\equiv_Q u`$. Obtain $`y`$ similarly from $`v`$.

Read each pointwise comparison of representatives column by
column, advancing a coordinate only on a retained letter, and
doing nothing if neither letter was retained. This gives the
two asserted paths. The retained words $`x,y`$ are the same in
both paths.

## Finding a support along a subpath

Take $`s\ge1`$ and set

```math
D=(2q+1)^{s+1},\qquad C=2D,\qquad
 T=2C+q+2,\qquad Q=T+2 .
```

We call a sequence rich for $`M\ne\varnothing`$ to multiplicity
$`d`$ if it has $`d`$ consecutive factors each containing all the
letters of $`M`$, allowing other letters in those factors.

Consider a factor $`w(l,r]`$ with extra letters interspersed
at its cuts, including the end cuts. Each extra letter belongs
to $`C_Q`$ at its cut in the original word. If this augmented
sequence is rich for $`M`$ to multiplicity $`C`$, then some cut
of $`[l,r]`$ in the original word supports at level $`q`$ an
alphabet containing $`M`$.

First, if the original factor is rich for $`M`$ to multiplicity
$`D`$, it has a subfactor of $`2q`$ passes over some alphabet
containing $`M`$. More generally, for a factor with $`h`$ distinct
letters use the sufficient multiplicity $`(2q+1)^{h+1}`$. If
there are not $`2q`$ passes over its full alphabet, greedily
complete passes and remove the last letter of each completed
pass. This removes at most $`2q-1`$ positions and leaves at most
$`2q`$ pieces, each missing a letter. At most $`2q-1`$ of the
designated rich factors meet the removed positions. Hence
one piece still has multiplicity at least $`(2q+1)^h`$.
Induct on $`h`$, with the claim immediate for one letter.
The cut between the two groups of $`q`$ passes gives the
desired support.

Otherwise greedily complete factors containing $`M`$ in the original
factor. Remove the last letter of each such factor, fewer than
$`D`$ letters, also removing the same occurrences in the augmented
sequence. The resulting pieces of original letters each miss
some member of $`M`$. One corresponding augmented piece contains
all of $`M`$, since fewer than $`D`$ of the $`C`$ designated factors
can meet a removed occurrence. For every missing member of $`M`$
there is an extra occurrence supplied by a support at a cut
within that piece. By fact 1 its alphabet includes all original
letters in the piece and is supported at level $`Q-1`$ throughout
the piece. At any one cut there the largest support at level
$`q`$ thus contains $`M`$. This argument includes a piece with no
original letters.

## The three kinds of factors

Define $`J_q`$ directly on words $`u,v`$ by dividing them into
corresponding factors, allowing empty factors. In every pair
use one of the following tests. Supports are taken at level
$`q`$ in the full words.

1. Read identical single letters.
2. One factor is over a nonempty $`A`$ supported at both its end
   cuts. The other factor is over $`\uparrow A\cap\downarrow A`$.
3. Each factor has a support at its initial cut bounding every
   letter of the opposite factor from below, and a support at
   its terminal cut bounding every letter of the opposite factor
   from above. More precisely, if the supports are $`A,A'`$ in
   that order on the first tape and $`B,B'`$ on the second, the
   first factor is over $`\uparrow B\cap\downarrow B'`$ and the
   second over $`\uparrow A\cap\downarrow A'`$.

In test 3 also allow the **order dual**, exchanging upward
and downward closures throughout that test. The choice of order
is independent for every factor pair. Tests 1 and 2 are already
invariant under this exchange.

These are finite-control tests once the annotations of fact 3
are given. Guess the required alphabets at the start of a pair
and check them at its end cuts. There is no restriction on the
relative order in which the two factors are read.

Successful tests imply $`u\sim_q v`$. To compare the first word
to the second, in test 2 replace the factor over $`A`$ by letters
of $`A`$ below or above those of the opposite factor, as needed.
In test 3 first match the second factor against letters inserted
over $`A`$ at the start of the first, then match the first factor
against letters inserted over $`B'`$ at the end of the second.
For the reverse comparison use $`B`$ and $`A'`$ instead. In the
order-dual test interchange the two comparison roles. By fact 2
about simultaneous changes these are ordinary rank-$`q`$
representatives of the full words comparing pointwise, using
separate changes for each direction. Positivity proves the
implication.

The order-dual option matters even with one predicate. Let
$`q=3`$, $`k\ge1`$ and $`N\ge2k+6`$. Then

```math
x=1^N0^N\preceq y=1^N 01 0^{N-2}
       \preceq 1^{N+2}0^{N-2}\equiv_k x,
```

so $`x\sim_k y`$. The ordinary equivalence uses the
[middle-factor lemma and concatenation](separation.md#approximating-ordinary-rank-equivalence).
Every nonempty level-three support in either word is a singleton,
since neither contains six disjoint passes covering both bits.
Consider the isolated $`0`$ and $`1`$ in the displayed $`01`$ of $`y`$.
In test 2 a factor over a supported singleton at both ends cannot
contain either isolated bit. Thus in any pair covering one of
these bits by test 2, the supported factor is on the $`x`$ tape
and its singleton equals that bit. Test 1 also requires a
matching letter of $`x`$. In test 3 without the dual option, the
two $`x`$ supports are singletons in nonincreasing order, so to
permit a nonempty $`y`$ factor they must be equal and prescribe
its bit. But the letters and supported singletons along $`x`$
are nonincreasing, so they cannot prescribe a $`0`$ and then a
$`1`$. This rules out such a factorization without the dual option.

## Reducing two paths to these tests

Suppose we have forward and reverse paths at level $`Q`$ for
$`x,y`$. We first give the factorization for $`x,y`$, keeping
two additional properties for the final transfer to $`u,v`$.

* In test 2, $`A`$ is the largest support at one end cut of its
  factor at some level between $`q`$ and $`Q-1`$.
* In test 3, the bounds apply also to all letters of level-$`Q`$
  supports at every cut of the opposite factor.

Split at every grid vertex they share. In each rectangle
between consecutive shared vertices reset the cut coordinates
to zero at its initial vertex. Identical diagonal steps give
test 1. Identical horizontal or vertical steps give test 2
with the empty factor on the stationary side, by the two
opposite comparisons at that cut. Use the largest level-$`q`$
support on that side.

Otherwise the paths have disjoint interiors. They are ordered
since unit horizontal, vertical and northeast diagonal edges
cannot cross in their interiors. Reverse the letter order
if necessary so the forward path lies above the reverse one.
This is a local choice, permitted by the two orders in test 3.
Thus at any fixed horizontal coordinate the forward path lies
at least as high as the reverse path, apart from their common
endpoints where equality is allowed. Equivalently it passes
each vertical height at least as far left. More precisely,
the two closed intervals traced at any fixed coordinate are
ordered, allowing contact at the endpoints. We use the analogous
property at fixed height.

### Long enough end factors

At each of the four end cuts take the largest support at level
$`T`$. On the $`x`$ side call these $`A,A'`$ in order, and on the
$`y`$ side $`B,B'`$. Empty supports are allowed.

If $`A\ne\varnothing`$, take the shortest prefix containing
$`C`$ passes over $`A`$, using the right-hand $`T`$ passes of the
support. If this prefix extends past the $`x`$ factor then
the whole factor is over $`A`$, with $`q`$ passes over $`A`$
immediately after it and immediately before it. This also
holds if the prefix is cut inside a pass, since $`T>C+q`$.
More generally whenever the whole factor has these properties
we have test 2. Indeed every level-$`Q`$ support at any cut of
the factor is contained in $`A`$. A letter outside $`A`$ in such
a support would be absent throughout the factor, so fact 1
would put it in the level-$`T`$ support at the initial cut.
Every $`y`$ letter in the rectangle was matched from an $`x`$
letter or support in the forward path and to one in the
reverse path, giving exactly the two required bounds.

The same argument applies at any end, using suffixes at
terminal cuts. Hence we can assume all indicated end factors
fit. Moreover on either side the chosen prefix and suffix
have disjoint interiors. To prove this on the $`x`$ side suppose
both are present. Unless test 2 already applies via $`A`$, more
than $`C`$ complete passes over $`A`$ still fit after the chosen
prefix and inside the factor. Indeed, otherwise the $`T-C`$
remaining passes would extend beyond the factor, leaving
at least $`T-C-C-1\ge q`$ complete passes outside even after
discarding a straddling pass. The factor would then be over
$`A`$ and have $`q`$ passes on either side. The dual observation
holds before the suffix for $`A'`$. If the prefix and suffix
overlap, the part following the prefix lies within the shortest
suffix of $`C`$ passes over $`A'`$. It therefore contains at most
$`C`$ passes over $`A'`$, yet contains more than $`C`$ passes over
$`A`$. This forces $`A\subsetneq A'`$. Applying the same reasoning
at the other end forces $`A'\subsetneq A`$, a contradiction.

### Bounds from the initial and terminal cuts

All letters of both factors, and all members of all level-$`Q`$
supports at cuts of the factors, lie in

```math
\uparrow(A\cup B).                 \tag{1}
```

To prove this, a member of a level-$`Q`$ support is either a
letter occurring earlier in its factor or belongs to the
initial level-$`T`$ support by fact 1 applied back to the initial
cut. Now induct on the $`x`$ letters from left to right. The
reverse path matches $`x_i`$ from a $`y`$ letter $`y_j`$ or from
a support at a $`y`$ cut $`j`$. In the latter case use the preceding
observation, reducing to $`B`$ or to a $`y`$ letter at index
$`h\le j`$. In the former case put $`h=j`$.

The forward path consumes this $`y_h`$ at horizontal coordinate
at most $`i-1`$, measured at the end of the step. For a reverse
horizontal step it has already reached height $`j`$ by coordinate
$`i-1`$. For a reverse diagonal consuming $`y_j`$, look at height
$`j-1/2`$. The forward path is strictly to the left of the
reverse diagonal there, so its step consuming $`y_j`$ ends at
coordinate at most $`i-1`$. Thus the lower bound for $`y_h`$
in the forward path comes from an earlier $`x`$ letter or a
support at an earlier $`x`$ cut. The observation on supports
and the induction hypothesis prove (1) for $`x_i`$. This proves
(1) for all $`x`$ letters and supports. The forward path now
gives it for all $`y`$ letters and hence their supports as well.

One of the two initial alphabets by itself suffices in (1).
The union is nonempty since the first steps differ. If both
alphabets are present let $`i_0,j_0`$ be the lengths of the
first full passes over $`A,B`$ in the respective prefixes.
When the reverse path first reaches coordinate $`i_0`$, if
its height is at most $`j_0`$ then all $`x`$ letters in the
first pass were matched from $`B`$. This holds even for matches
from level-$`Q`$ supports, since an earlier $`y`$ letter in that
prefix belongs to $`B`$, and a support member absent earlier
belongs to $`B`$ by fact 1. We get $`A\subseteq\uparrow B`$.
Otherwise the forward path reaches height $`j_0`$ by coordinate
$`i_0`$, giving $`B\subseteq\uparrow A`$ by the same argument.

Reverse the words and reverse the letter order, interchanging
the roles of the two paths. The forward path in these conventions
is again above the reverse path. We obtain the corresponding
upper bound by one of $`A',B'`$. Thus we have selected one
nonempty initial support giving a lower bound and one nonempty
terminal support giving an upper bound.

### Cutting off a prefix and a suffix

Suppose the selected initial support is $`A`$ on the $`x`$ tape.
Otherwise exchange $`x,y`$, which also exchanges forward and
reverse, maintaining the geometric order of the two paths.

Use the reverse path up to its first visit to the right edge
of the chosen $`C`$-pass prefix over $`A`$. Every prefix of this
subpath satisfies test 2. Indeed its $`x`$ letters belong to $`A`$,
and $`A`$ is supported at level $`q`$ at both ends since $`T-C\ge q`$.
At any such $`x`$ cut the level-$`Q`$ support is contained in $`A`$,
as its letters occur earlier in the prefix or belong to the
initial support. Every $`y`$ letter consumed on this subpath is
therefore in $`\downarrow A`$ by the reverse path, and is in
$`\uparrow A`$ by the initial bound.

Read the $`y`$ letters consumed on this subpath, interspersing an
extra $`y`$ letter witnessing each horizontal step from the
level-$`Q`$ support at that cut. In this augmented sequence every
occurrence of a minimal element $`a`$ of $`A`$ in the $`x`$ prefix is
matched to that same letter. In fact the match is at most $`a`$
by reverse comparison and is in $`\uparrow A`$ by the initial
bound. Each of the $`C`$ passes therefore supplies all minimal
elements of $`A`$ in this sequence.

By the [subpath argument](#finding-a-support-along-a-subpath)
there is a cut $`j_L`$ of this $`y`$ portion supporting at level
$`q`$ an alphabet $`E`$ containing all minimal elements of $`A`$.
Choose a vertex $`(i_L,j_L)`$ of the subpath at that height.
Thus at these two cuts we have supports $`A,E`$ whose upward
closures both contain $`\uparrow A`$.

Apply the same construction from the other end with the order
reversed as above. We obtain a vertex $`(i_R,j_R)`$ with supports
on both tapes whose downward closures contain the entire upper
bound previously obtained. From this vertex to the end the
subpath, or any suffix of it, satisfies test 2. There are two
possibilities.

* If the terminal support was $`A'`$ on the $`x`$ tape, the suffix
  construction uses the forward path. Then $`i_L\le i_R`$ by
  disjointness of the prefix and suffix on $`x`$. The reverse
  path lies below the forward path, so $`j_L\le j_R`$ too.
* If the terminal support was $`B'`$ on the $`y`$ tape, the suffix
  construction uses the reverse path, just as the prefix did.
  If $`(i_R,j_R)`$ precedes $`(i_L,j_L)`$ along that path, cut at
  the former vertex. The two parts both satisfy test 2, and
  we are done. Otherwise the vertices are again coordinatewise
  ordered.

For ordered vertices cut at both. Test 2 applies to the prefix
and suffix. Test 3 applies between the cuts by the bounds from
the two ends. Since the bounds include all level-$`Q`$ supports
in the rectangle, and test 2 always uses an end alphabet maximal
at level $`T`$, the additional properties hold as well.

## Returning to the original words

Take $`k(q)`$ from the high-rank pair-of-paths argument for $`Q`$
as above. Given $`u\sim_{k(q)}v`$, factor the retained words
$`x,y`$ as just proved. To recover $`u,v`$, insert letters at
some cuts of $`x,y`$, each inserted letter belonging to the
level-$`Q`$ support there. We show that we can factor the
original words into pairs passing the three tests at level
$`q`$.

At an old cut $`i`$, the largest support $`A`$ at any level
$`q\le t\le Q-1`$, if nonempty, is still supported at level
$`t`$ before and after the new letters at $`i`$. Indeed, in any
old interval over $`A`$ containing that cut, every inserted
letter is in $`A`$, including at the end cuts. If an inserted
letter outside $`A`$ existed, its level-$`Q`$ support would carry
it to cut $`i`$ at level $`Q-1`$ by fact 1, contradicting maximality.
Apply this observation to the $`t`$ passes over $`A`$ on either
side of $`i`$.

At cuts between factors treat each insertion separately by
test 2 with the opposite factor empty. This is possible using
the largest support at level $`q`$ at the insertion cut. If a
cut occurs in several consecutive pairs with an empty factor
on that tape, use the insertion just once. Test 1 requires
no further changes.

For test 2 its alphabet $`A`$ is maximal at some level between
$`q`$ and $`Q-1`$ at one end cut. The entire old factor over $`A`$
together with its $`q`$ passes over $`A`$ on either side therefore
remains over $`A`$ after all insertions. The passes and the
support at both ends are preserved. On the opposite tape
insertions may have other letters. Read each of these insertions
as a separate test 2 with an empty factor on the $`A`$ tape.
Read the intervening old pieces, still over
$`\uparrow A\cap\downarrow A`$, against empty factors at the
initial cut on the $`A`$ tape, again by test 2. Finally consume
the full factor over $`A`$ against an empty factor.

For test 3 enlarge the four supports to the largest at level
$`q`$ at their respective cuts before inserting. They remain
supported, and by the additional property of this test every
inserted letter within the factors satisfies the required
bounds. The whole pair therefore still passes test 3 in its
chosen order. This
proves $`J_q`$ on the original words, completing the theorem.
For an empty alphabet only the empty word occurs and the
theorem is immediate.

## Consequences for finite graphs

**Corollary.** Fix a finite directed graph. For every fixed
radius, including zero, the [all-ranks problem](graph-hardness.md)
is decidable on all finite predicate sets if the reachability
order of the strongly connected components has a forest as its
undirected cover graph. Otherwise the problem is complete for
the complements of the recursively enumerable languages at
some fixed finite predicate set.

Only the decidable case needs proof. Take $`\Gamma`$ to be the
[window alphabet](successor-membership.md#window-encoding).
Use one regular language of physical window words $`D_r(L_v)`$
at each vertex. Select one root in each strongly connected
component. Require $`J_q`$ between the root and every other
member of that component. On each cover edge between components
require $`R_q`$ from the [Horn algorithm](horn.md#checking-all-ranks)
between their roots, in the given direction. The two rank
inclusions for each kind of test and transitivity of positive
preservation show that existence of assignments at every common
threshold $`q`$ is equivalent to the original all-ranks condition.
In particular one may start with sufficiently high rank at each
threshold, and conversely the tests themselves imply all the
rank-$`q`$ comparisons. Only the vertex words have to be physical.
Internal words of the tests are formal words over $`\Gamma`$.

The graph of these two-tape tests is a forest, since each
nonroot vertex is attached to only its own root. Compose the
graphs as in the Horn algorithm, with distinct counters. The
[simultaneous pumping lemma](separation.md#pumping-all-checks-at-once)
then decides the condition. For fixed graph, predicate set and
radius, the finite control outside the input automata and the
number of counters are fixed. The same logarithmic-space
reachability argument gives an NL upper bound on explicit
nondeterministic input automata.

For instance, two mutually reachable vertices give a decision
procedure for separation by the **Boolean closure** of positive
two-variable order-only sentences on windows of a fixed radius.
Indeed, at any rank the finite equivalence classes for mutual
positive comparison have Boolean definitions by taking the
positive sentence truth vectors. Existence of a separator means
that at some rank no such class meets both languages.

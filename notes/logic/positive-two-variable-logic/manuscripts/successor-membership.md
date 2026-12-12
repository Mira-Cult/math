# Deciding positive two-variable membership with successor

This treats the successor variant of [positive-fragment membership](../README.md#positive-fragment-membership),
the other membership question in [IKM25, Open Problem 37](../references.md#sources).
The [one-predicate counterexample](successor.md) precludes a decision
test using only ordinary definability and monotonicity.

**Theorem.** Given a finite automaton on a finite alphabet $`2^P`$, it is
decidable whether its language is definable by a predicate-positive
two-variable sentence with order, successor and their complements.

The test first checks ordinary two-variable definability and monotonicity.
Both are necessary. The additional conditions concern replacements inside
a word between two stretches rich in occurrences of a fixed set of local
windows. Only a bounded length of simultaneous comparisons has to be
checked. The necessity proof extends these comparisons to any required
finite radius. For sufficiency, we start with a hypothetical failure of
separation on large windows. We change the two actual words inside
disjoint intervals until their letters compare everywhere. The two
replacement conditions control membership during those changes.

Let $`\Sigma=2^P`$ with $`P`$ finite. The structural predicates are order,
successor and their complements. Write $`\preceq`$ for pointwise inclusion at
equal length and use the same notation for the induced orders on windows
and words of windows.

## Window encoding

For $`r\geq 1`$ let $`D_r(w)`$ replace each position by its centered window
of radius $`r`$, padded outside the word by a new symbol $`\#`$. Padding is
comparable only to itself. Represent a window by unary predicates for the
presence of each bit at each offset and for each offset being inside and
being outside the word. Inclusion of the predicate sets thus represents
the stated order, including equality of padding patterns.

A positive successor sentence can be evaluated by a positive order-only
two-variable sentence on $`D_r(w)`$ for some $`r`$. Conversely every such
test on windows is a positive successor test on $`w`$. The same translations
work for ordinary logic.

Here are details. A unary test at a fixed shifted position uses only two
variable names by iterating existential successor or predecessor steps.
Inside and outside are both positive tests, since the complement of the
successor relation is supplied. This proves the converse.

For the forward direction first rewrite unary subformulas using strict
future and past existential and universal modalities, strong and weak
one-step modalities, and positive Boolean operations. A strong one-step
test requires the neighbor to exist and satisfy the test. A weak one-step
test is true also if there is no such neighbor. To eliminate a quantifier
leaving one free variable, divide the quantified positions into the five
cases of equality, immediate neighbor in either direction, and distance
at least two in either direction. The structural atoms are constant in
each case. All proper quantified subformulas are unary or closed. In
the existential case distribute over disjunctions of conjunctions and
factor out the terms independent of the quantified variable. For a
universal quantifier use conjunctions of disjunctions instead. The
remaining restricted test uses the indicated one-step modality for a
neighbor, or a strict modality twice for a distance of at least two.
Equality just substitutes the retained position. Closed quantifications
can use the ordinary global existential or universal quantifier.

Now evaluate a unary test at offset $`c`$ from the current position, assuming
the offset is inside. One-step modalities change $`c`$ by one, with the
appropriate boundary test. An existential strict future test at $`c\geq0`$
is $`c+1`$ successive strict future modalities applied to the translated
argument at offset zero. At $`c<0`$ use the disjunction of the strict
future test at zero and the argument at offsets $`c+1,\ldots,0`$. Universal
tests use the universal modalities and conjunction. Past is symmetric.
The offsets are bounded by the syntax. This produces the required
order-only formula on windows, including on the empty word since the
global quantifiers retain their usual meanings. For ordinary formulas
first push negations to atoms and allow the negated letter tests.

Ordinary successor membership is decidable by Place and Zeitoun,
*All about unambiguous polynomial closure*,
[DOI 10.46298/theoretics.23.11](https://doi.org/10.46298/theoretics.23.11),
§10.2, equation (16), Theorem 10.4 and the specialization to the trivial
group language class immediately after Corollary 10.5, pp. 70–72.
The criterion is membership of the syntactic semigroup in $`\mathbf{LDA}`$.
Here the semigroup uses the images of nonempty words under the syntactic
morphism. Their §3, p. 14, includes two artificial unlabeled positions
named $`\min,\max`$. Ordinary two-variable definability is unchanged. In
their structures restrict quantifiers to $`\min<x<\max`$ to recover ours.
In the reverse direction split each quantifier into its two endpoint
cases and the quantifier over actual positions. A letter test at an
endpoint is false. Comparisons involving endpoints simplify to constants,
first or last position tests, or emptiness for successor from $`\min`$
to $`\max`$. Each unary test can bind the other variable locally. Exact
letter tests on actual positions are interdefinable with the original
predicates in ordinary logic.

If this test succeeds one can find an
ordinary formula by enumeration, testing equality of regular languages.
For instance the automaton for a formula marks positions of the free
variables on extra tracks and uses Boolean operations and projection
for connectives and quantification.

Fix such a language $`L`$, radius $`r\geq1`$, and an ordinary order-only
sentence of rank at most $`k\geq1`$ testing $`L`$ on $`D_r`$ encodings. Write
$`\Gamma`$ for their finite alphabet. A nonpadded window is an edge in
the graph on vertices $`V=\Sigma^{2r}`$, from its length-$`2r`$ prefix to its
length-$`2r`$ suffix. Consecutive windows trace a walk. In particular an
internal nonpadded subwalk can be replaced by any nonempty walk with
the same endpoints, leaving a valid encoding. Let $`Q`$ be the state set
of a deterministic automaton on $`\Gamma`$ testing membership on valid
encodings.

## A bounded test

Use the constants


```math
B=1+|Q|^2|V|^3,\qquad D=4B,\qquad g=4k+2D.
```


For a nonempty edge alphabet $`A\subseteq\Sigma^{2r+1}`$ whose incident
graph is strongly connected, a *pass* is a word over $`A`$ containing every
edge of $`A`$. For the test choose two valid $`D_r`$ encodings


```math
U=P_0\,I\,u\,J\,P_1,\qquad Z=P_0\,I\,z\,J\,P_1
```


where $`I,J`$ are words over $`A`$, each a product of at least $`g`$ passes,
and $`z\in A^*`$. The words $`u,z`$ may have different lengths or be empty.
All factors in the following conditions are contiguous. Write $`L_r`$ for
the valid encodings of words in $`L`$.

* If every factor of $`IuJ`$ of length at most $`D`$ lies below a walk over
  $`A`$ of the same length, require $`U\in L_r\Rightarrow Z\in L_r`$.
* If every such factor lies above a walk over $`A`$ of the same length,
  require $`Z\in L_r\Rightarrow U\in L_r`$.

The two tests concern the letters of $`\Gamma`$, so a comparison of
length $`D`$ compares $`D`$ consecutive radius-$`r`$ windows in order. A
different witnessing walk is allowed for each factor.

Both requirements are effective. One can simultaneously generate the
two words with a finite graph, reading common portions in lockstep and
the two centers independently. The conditions on walks of bounded length
exclude a finite list of factors, and the pass, validity and membership
tests are regular. Check for a violation by finite reachability and
enumerate all $`A`$.

**Lemma.** If $`L`$ has a positive successor definition, it passes both tests.

**Proof.** We prove the first test. The other proof reverses all label
comparisons and the implication. Let $`h\geq1`$ be arbitrary. We first
lengthen the words without changing either membership value, so that
the required walk condition around the center holds for factors of
length $`2h+1`$. We will later choose $`h`$ large enough for a proposed
positive definition.

Partition the central subword of $`U`$ comprising the last $`B`$ edges of
$`I`$, all of $`u`$, and the first $`B`$ edges of $`J`$ into at least two chunks
of lengths between $`B`$ and $`2B-1`$. This can be done by taking chunks
of length $`B`$ and adding a final short remainder to the last chunk.
Each adjacent pair has length at most $`D`$. Fix a walk over $`A`$ above each
such pair. Each chunk thus has one or two chosen lifts according to the
adjacent pairs in which it occurs.

In each chunk record at each cut the actual walk vertex, the vertices
of its chosen lifts, and the state reached in $`Q`$ on the prefix of $`U`$.
For the first chunk, restrict attention to its first $`B`$ edges, which
are in $`I`$, and include also the automaton state on the corresponding
prefix of $`Z`$. For the last chunk use its last $`B`$ edges in $`J`$ and
include the state on the corresponding prefix of $`Z`$ as well.
For each chunk there are at most $`|Q|^2|V|^3`$ records, so two cuts among
the $`B+1`$ or more available cuts have the same record. Repeat the
nonempty piece between them as often as needed to make each chunk of
length at least $`2h+1`$. Repeat it also in each of its lifts and, for
the outer chunks, at the corresponding place in $`Z`$. These are loops
in all recorded components, so the resulting paths are valid, both
membership values are unchanged and each adjacent chunk pair retains
a walk above it. Repeating sufficiently many times also makes the
initial and terminal portions of the chunk sequence common to both
words, and over $`A`$, of length at least $`2h+1`$ each.

Thus every factor of length $`2h+1`$ in the modified chunk sequence
of $`U`$ has an $`A`$-walk above it. It is contained in one or two adjacent
chunks. A factor crossing the outer boundary of that sequence also has
such a walk whenever the surrounding part is in $`A`$, since the common
outer portions just described are in $`A`$.

There remain at least $`2k`$ whole passes in each of $`I,J`$ outside the
chunk sequence. Indeed, taking $`B`$ edges from the end of a product of
passes removes at most $`B`$ whole or partial passes. Inside each untouched
part choose a cut with $`k`$ full passes on either side within that part.
Insert at each cut, in both words, a closed walk over $`A`$ based at the
cut vertex. This preserves both membership values by the [ordinary middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence) at rank $`k`$,
applied inside the passes and then in the full context by concatenation.
All insertions are actual walks and preserve the window overlaps.

Let $`m\geq1`$ be arbitrary and let $`\Lambda_h`$ consist of the words of
length $`2h+1`$ tracing walks over $`A`$. Choose each inserted walk so that
its own centered radius-$`h`$ windows with support inside the insertion
contain at least $`m`$ consecutive full passes over $`\Lambda_h`$.
This is possible since strong connectivity allows one closed walk
traversing every member of $`\Lambda_h`$ as a factor, repeated sufficiently
often. The two insertions may use different base vertices.

Apply $`D_h`$ now to the words of $`\Gamma`$-letters so obtained. At each
offset keep the unary predicates of the $`\Gamma`$-letter, and include
inside and outside predicates for the outer window as well. In the
enlarged version of $`Z`$, every centered label from the first of these
passes through the last is in $`\Lambda_h`$. The central sequence of
labels indexed by the modified chunks of $`U`$ can be dominated position
by position by labels of $`\Lambda_h`$, by the walk condition just proved.
Replace the corresponding middle in $`D_h(Z)`$, using the modified chunks
in $`Z`$ as the boundaries, by those dominating labels in order. This
replacement may be a formal sequence of windows with inconsistent
overlaps. Nevertheless it preserves every ordinary order-only rank-$`m`$
sentence, by the same middle-factor lemma using the two sets of $`m`$
passes. All remaining labels agree between the enlarged words, since
the outer portions of the chunk sequences are shared for more than $`h`$
positions. Thus the resulting formal word lies pointwise above the
enlarged $`D_h(U)`$.

Every positive successor definition is an order-only positive test on
$`D_h(D_r(w))`$ for sufficiently large $`h`$, since the outer windows include
the center letters and all required offsets. Take $`m`$ at least its
order-only rank. The test transfers from the enlarged encoding of $`U`$
to the formal word by positivity, and from there to the enlarged
encoding of $`Z`$ by rank equivalence. Both actual membership values were
unchanged, proving the desired implication. For the second test, take
walks below the factors, so the formal word lies below the enlarged
encoding of $`U`$. The test transfers from $`Z`$ to the formal word and
then to $`U`$. $`\square`$

### A failure of the first test

Consider the [first-error language](successor.md#three-predicates)
before its binary encoding. Write $`s_i=\{i\}`$, $`d_i=\{i,i+1\}`$ with
indices modulo three, and $`p=d_0d_1d_2`$. For any parameters of the
test, choose $`3t>D+2r`$ and $`N`$ sufficiently large. Take the two
underlying words


```math
x=p^N(s_0s_1s_2)^t\,d_2p^Nd_0d_1,\qquad
y=p^N p^td_0d_1\,d_2p^Nd_0d_1.
```


In $`x`$ the first error is $`-1`$ at $`s_2d_2`$, so $`x`$ is accepted.
Every edge in $`y`$ is normal, so $`y`$ is rejected. Use as $`A`$ the
radius-$`r`$ windows in the two-sided periodic repetition of $`p`$.
They form a directed cycle. In the encodings of $`x,y`$, take $`I,J`$
wholly inside the common periodic prefix and suffix, at least $`r`$
letters from any end or join. Each can contain $`g`$ passes. The
intervening factor in the encoding of $`y`$ is over $`A`$.

At most $`D`$ consecutive windows examine at most $`D+2r`$ underlying
letters, so they cannot see both joins with the $`s`$-block. At the
left join lift each $`s_i`$ to $`d_i`$. At the right join lift each
$`s_i`$ to $`d_{i-1}`$. Both choices increase labels and continue the
adjacent periodic word. Away from the joins a periodic lift is
immediate. Thus the first test fails for $`D_r(x),D_r(y)`$, just as
required by the example.

## Sufficiency of the two tests

Use the definitions and constants $`r,k,B,D,g,Q,V,\Gamma`$ from the [bounded test](#a-bounded-test). Assume $`L`$ passes its two
tests and is monotone for pointwise inclusion. We show it has a positive
two-variable definition with successor. Take


```math
m=D+2r+1,\qquad M=10m,\qquad R=10M,\qquad q=g+5.
```


Use the alphabet $`\Omega`$ of radius-$`R`$ windows with padding, represented
as sets of unary predicates as in the [window encoding](#window-encoding). Their
coordinatewise order is denoted by $`\leq`$. A window's *center* is the
underlying letter at offset zero. A word of windows is *physical* when it
is the encoding $`D_R(w)`$ of a word $`w`$. Other, formal words of windows need
not satisfy overlap.

## Buffered decompositions

For words on $`T\subseteq\Omega`$ we use the paired decompositions below.
Members of a paired decomposition are called the physical and formal
words. The recursive definition also applies to factors of them.
In the construction, only the first member has to come from a physical
word. A copied part is the same in both members.

Fix an enumeration of each nonempty $`T`$. A full pass on $`T`$ consists of
$`M`$ copied positions, then one copy of every letter of $`T`$ in enumeration
order with intervening recursively decomposed factors, then $`M`$ copied
positions. In a left pass each listed letter $`a`$ is immediately preceded
by its own recursive factor over $`T\setminus\{a\}`$. In a right pass
each listed letter $`a`$ is immediately followed by its own such factor.
In particular a full pass covers $`T`$ in **both** members. It begins
and ends with a buffer of $`M`$ copied positions. All references to the
intervals of a decomposition, including corresponding intervals in two
members, are by the indicated cuts.

At a node over nonempty $`T`$, either

* the pair is split entirely into copied positions and paired
  decompositions over proper subalphabets, or
* there are $`q`$ full left passes, a central pair of arbitrary words on
  $`T`$ called a hole, and $`q`$ full right passes.

For $`T=\varnothing`$ both words are empty. In the first alternative we
use only the splitting furnished below. Every empty physical recursive
word there has empty formal companion and conversely.

The following finite rank suffices. Set $`f_0=0`$ and


```math
f_s=f_{s-1}+2q(2M+s)+1 .
```


Any pair of words over $`T`$ agreeing on all ordinary order-only
two-variable sentences through rank $`f_{|T|}`$ admits such a decomposition.
Use the [first/last-letter splitting fact](separation.md#approximating-ordinary-rank-equivalence),
also with the always-true letter test for copying first or last
positions. The copied first or last letter is determined by rank two,
which is available even at the last cut because of the spare unit in
$`f_s`$. Starting at the left, try to extract $`2q`$ left passes, greedily
taking the first occurrence of each requested letter in the remaining
suffix. Each cut costs one rank and preserves the lower-rank agreement
in each remaining pair. The pre-letter factors omit the requested letter.
If copying a position fails, the remaining suffixes are empty. If taking
a requested letter fails, both suffixes omit it. In either case this gives
the first alternative by induction on proper subalphabets. If all passes
succeed, retain only the first $`q`$. From the suffixes after the retained
passes, extract $`q`$ right passes greedily from the right. The discarded
$`q`$ left passes guaranteed existence of the required scattered pattern,
including the $`M`$ positions at each end of each pass. Reversing the search
order still finds it. Thus the retained cuts cost at most $`2q(2M+|T|)`$
ranks. This gives the second alternative by induction. Nonemptiness
agreement in recursive factors follows from the same procedure with its
spare rank, or directly by rank one where $`T`$ is nonempty.

If $`L`$ had no positive successor definition, the two sets
$`D_R(L)`$ and $`D_R(\Sigma^*\setminus L)`$ would have no positive order-only
separator. Apply the [order-only separation criterion](order.md#membership-and-separation) to the
unions of ordinary rank-$`f_{|\Omega|}`$ classes meeting these two sets.
There are $`x\in L`$, $`y\notin L`$ and formal words $`X,Y`$ with


```math
D_R(x)\equiv_{f_{|\Omega|}} X,\qquad
X\leq Y,\qquad
D_R(y)\equiv_{f_{|\Omega|}} Y.
```


Here $`X\leq Y`$ entails equal length. Even if the classes were formed
over the full powerset of window predicates, rank one detects each
individual letter, so $`X,Y`$ use actual members of $`\Omega`$.
Their positions form a single
common line. Use a buffered paired decomposition on each side,
calling the $`x,X`$ side lower and the $`y,Y`$ side upper.

## Selecting disjoint zones

On each side first elect a disjoint family of intervals called zones.
At a hole node on $`T`$ elect the hole together with the two innermost
left and two innermost right passes. Continue recursively in the
remaining passes only. At nodes with no hole continue in every recursive
factor. A zone on the formal line has its corresponding physical zone.
Outside the elected zones all positions are copied. Each zone contains
a full pass at either end, called its first and last pass. Its alphabet
is $`T`$, in both members. Its first and last $`M`$ positions are copied,
as are the $`M`$ positions immediately outside either end. Zones on the
same side are separated by at least $`2M`$ copied positions in each member.
Indeed each has an exterior neighboring pass with an $`M`$-position
buffer at the boundary, and any other zone there is entirely in a
recursive child of that pass, itself with exterior buffers. If neither
zone is in the other's ancestral passes, their exterior buffers occur
in disjoint parts of the decomposition.

For a lower zone on $`T`$ and an upper one on $`T'`$ say that $`T`$ is covered
if each $`a\in T`$ satisfies $`a\le b`$ for some $`b\in T'`$. Dually $`T'`$ is
covered if each $`b\in T'`$ has such an $`a\in T`$. At any intersection of
zones, if either zone has a complete formal pass inside the other then
its alphabet is covered, by $`X\le Y`$.

While intersecting zones have neither alphabet covered, they cross
strictly, in one order or the other. Suppose their formal intervals,
written inclusively, are $`[a,b]`$ and $`[c,d]`$ with $`a<c\le b<d`$. Release
the last pass of the first zone and first pass of the second from their
respective zones, electing zones recursively in those released passes.
Since neither released pass was wholly in the intersection, the shortened
first end $`b'`$ is strictly before $`c`$ and the shortened second start
$`c'`$ is strictly after $`b`$.

Each end of an elected zone is shortened at most once. For example,
after the shortening to $`b'`$, any later opposite zone starting inside
this first zone and crossing its right end must be wholly to the left
of the original $`[c,d]`$. Opposite zones can only shrink or be replaced
by intervals inside them, never extend across a previous zone boundary.
Hence this later opposite zone is wholly inside the original $`[a,b]`$.
Its full formal pass gives coverage by the unchanged alphabet of this
first zone. This rules out another shortening of that end. The argument
for the other end is symmetric. Thus the process terminates since the
original syntax trees are finite. Each final zone retains at least one
whole private pass at either end. All buffer and disjointness properties
persist. Every intersecting pair now has at least one covered alphabet.

## Constructing two comparable edited words

Think of $`X,Y`$ as two rows of windows. Off their zones the actual rows
are identical to their respective formal rows. On a zone one may replace
its entire physical interval by a word of **underlying letters**, whose
length need not equal either the physical or formal length of the zone.
We prescribe replacements on both sides, leaving both actual words
unchanged off their own zones. The resulting words $`x_*,y_*`$ will have
the same length. They coincide throughout the union of zones in their
new coordinates, and satisfy $`x_*\preceq y_*`$ off this union.

At a portion occupied by just a lower zone emit the actual upper
letters into both rows. At a portion occupied by just an upper zone
emit the actual lower letters into both. Where a zone is contained in
the opposite one, emit the contained zone's entire physical word into
both rows, even if the corresponding formal interval has another length.
In case of equality either choice is allowed. These portions have
unambiguous physical coordinates since off zones positions are copied,
and a contained zone is taken as a whole. A containing zone never needs
to split a contained zone. Outside both families, keep the two
respective letters. It remains to give instructions on the overlaps
of strictly crossing zones.

For an overlap $`[c,b]`$ of zones $`I=[a,b]`$, $`J=[c,d]`$, $`a<c\le b<d`$,
the letters emitted on the left of the overlap come from the $`J`$ side
and those on the right from the $`I`$ side. Write $`\bar I,\bar J`$ for
the corresponding physical zones. Choose two compatible actual
radius-$`R`$ windows at positions $`i`$ in the last pass of $`\bar I`$ and
$`j`$ in the first pass of $`\bar J`$. Compatibility always means lower
window below upper window, independently of their left-right order.

* If the alphabet of $`I`$ is covered, take $`j`$ to be the **first**
  position of $`\bar J`$. Its formal copy at $`c`$ is compatible with the
  formal letter of $`I`$ there. Choose $`i`$ at the listed occurrence of
  this **exact** letter in the last physical pass of $`\bar I`$, between
  the two copied buffers of that pass.
* Otherwise the alphabet of $`J`$ is covered. Take $`i`$ to be the **last**
  position of $`\bar I`$. Its formal copy at $`b`$ is compatible with the
  formal letter of $`J`$ there. Choose $`j`$ at the listed occurrence of
  this **exact** letter in the first physical pass of $`\bar J`$, between
  the two copied buffers of that pass.

In place of the formal overlap emit, into both rows, the prefix of
$`\bar J`$ **strictly before** $`j`$, followed by the suffix of $`\bar I`$
**starting at** $`i`$. In the first case the prefix is empty and all the
emitted $`I`$ letters have compatible windows from the $`J`$ alphabet by
coverage. In the second case the suffix consists of one position,
compatible with $`j`$, and all emitted $`J`$ letters have compatible windows
from the $`I`$ alphabet by coverage. In either case the overlap emits at
least $`M`$ letters, by the retained buffer after $`i`$ or before $`j`$.

Each overlap is a separate interval. If both ends of a zone cross
opposite zones, the two choices use its disjoint first and last passes.
The intervening portions use the opposite physical word, not a fragment
of this same zone. Thus these prescriptions assign a single replacement
word to each zone. No alteration of the raw word outside that zone is
part of the prescription.

## Local verification

For a zone of alphabet $`T`$, write $`A`$ for the set of radius-$`r`$
centers of the radius-$`R`$ windows in $`T`$. There is no padded window in
$`T`$. Any padded window occurs at most once in a physical encoding, while
a hole node has many disjoint passes. Each physical full pass on $`T`$
projects to a full pass on $`A`$. The walk containing two such consecutive
passes shows that the incident graph on $`A`$ is strongly connected, by
taking occurrences of any two edges in either order. Every member of
$`T`$ has an occurrence in an interior pass at distance at least $`M`$
from the ends of the node. Its shifted radius-$`r`$ windows for offsets
of absolute value at most $`M-r`$ are therefore all in $`A`$.

We check a single zone, always comparing in the direction from the lower
side to the upper. Write $`H`$ for the zone's actual word of underlying
letters, and $`K`$ for the assigned replacement of it. We need the following.

1. Any factor of $`K`$ of length at most $`m`$ admits the directed comparison
   with a factor in the original node of this zone, with $`K`$ above the
   node for a lower zone and below it for an upper zone.
2. The first and last $`m`$ letters of $`K`$ compare in these directions to
   the corresponding first and last $`m`$ letters of $`H`$ itself.

In both assertions the witnesses in the original node have distance
at least $`m`$ from its ends. Both $`H`$ and $`K`$ have length at least $`M`$.
For $`K`$ this follows from the overlap bound in the crossing case. In
the absence of crossings, either an entire actual zone is emitted, or
the zone length in the formal word is retained, or both unchanged
portions and whole contained zones are emitted.

Consider $`K`$ for a zone that is not itself contained in another. The
output follows the opposite physical word, including every intervening
contained zone in full, except for the possible switch at either end
where a strict crossing occurs. With two such switches, the intervening
opposite trajectory runs through the space between two distinct zones
on that opposite side, hence for at least $`2M`$ letters. Thus a factor
internal to $`K`$ of length at most $`m`$ meets at most one switch. A zone
strictly contained in another is emitted unchanged, and for equal
zones the output follows one physical side throughout.

For a factor following a single trajectory, take the radius-$`R`$ window
at any of its positions in that trajectory. It is compatible with some
member of $`T`$. For letters from the zone itself this is immediate. For
letters from the opposite side this follows from $`X\le Y`$ in portions
occupied by just one zone, from coverage for a contained zone, and from
the explicit choices in the strict overlaps. Use the interior occurrence
of that member of $`T`$ to compare the whole factor. For a factor crossing
a switch, the output agrees up to the switch with the trajectory of $`j`$
and thereafter with that of $`i`$, reading $`i,j`$ as the same offset zero.
The two radius-$`R`$ windows are compatible, so this factor lies between
the corresponding factors of those two trajectories. This proves 1.

For 2, first consider a left end participating in a strict crossing, so
the zone is $`J`$ in the notation above. Either at least $`M`$ of its own
initial letters are emitted before switching, or $`j`$ is its first
position and at least $`M`$ letters are emitted starting at $`i`$.
The window comparison at $`i,j`$ suffices in the latter case.
For a right end in a strict crossing, the zone is $`I`$. Either at least
$`M`$ of its own final letters are emitted, or $`i`$ is its last position.
In the latter case the preceding $`m-1`$ letters are taken from just before
$`j`$ and compare with those just before $`i`$.

At a left end not in such a crossing, the output from the opposite side
initially agrees with that side's formal letters. Indeed the first $`M`$
letters of any contained zone are copied. Since the zone's own first
$`M`$ letters are copied as well, the first $`m`$ letters compare by $`X\le Y`$
unless there is a switch within them. The only such case is a crossing
with $`j`$ first in $`\bar J`$ and $`c-a<m`$. Then $`i`$ has exactly the formal
window on the $`I`$ side at $`c`$, hence exactly the physical window at
offset $`c-a`$ in $`H`$. Thus from the switch through the end of this short
prefix the letters equal the original letters of $`H`$.

For a right end not in a crossing the same buffer argument works unless
there is a nearby switch with $`i`$ last in $`\bar I`$ and $`d-b<m`$. In this
case $`j`$ has the exact formal window on the $`J`$ side at $`b`$, which is
the window of $`H`$ at distance $`d-b`$ from its end. The preceding letters
of the short suffix therefore equal the original ones. From position $`i`$
onward the letters compare by the copied buffers and $`X\le Y`$, including
the letter at $`i`$ itself. These arguments include equal or contained
zones, where no switch is needed. This proves 2.

It follows that any factor of length at most $`m`$ crossing the junction
between $`K`$ and the unmodified physical exterior has the required
comparison with the corresponding factor at the end of $`H`$, since the
exterior agrees on the two sides of this comparison.

All choices involving radius-$`R`$ windows were made on the original
words. Execute the edits on either side in order from outer nodes to
inner ones. The $`q-2`$ or more original exterior passes on each side of
a zone still have their original underlying letters and radius-$`r`$
projections at the time it is edited. No preservation of radius-$`R`$
windows is needed. A previous edit at an ancestor
could change radius-$`r`$ windows near the earlier boundary, but that
boundary is separated from this node by the copied buffer at the end
of its enclosing pass. Disjoint siblings have the same protection.
To express the edit on radius-$`r`$ encodings, include an additional $`r`$
positions on each side in both old and new central portions. The
remaining guards agree exactly. On each side at least $`g`$ full passes
remain, since the nearest exterior pass can absorb the loss of $`r`$
positions and any leftover part can be attached to a neighboring full
pass. The old internal portion is over $`A`$. Every factor of length at
most $`D`$ in the new portion with its guards, when it touches a changed
window, uses at most $`D+2r<m`$ consecutive underlying positions. The
local comparisons above supply a directed lift to an $`A`$-walk, by
the radius-$`R`$ witness and its shifted windows in the node. Unaffected
factors already trace walks over $`A`$.

For the lower side the second replacement test therefore gives
$`x\in L\Rightarrow x_*\in L`$. For the upper side the first gives
$`y_*\in L\Rightarrow y\in L`$. Together with $`x_*\preceq y_*`$ and
monotonicity this contradicts the choice of $`x,y`$.

## Decision and a rank bound

Given an input automaton, reject if ordinary two-variable definability
fails, or if the [monotonicity test](order.md#membership-and-separation)
finds a violation. Otherwise compute $`r,k`$ and the automaton on valid
encodings as above. Check both bounded conditions for every allowed
edge set $`A`$. A violation proves nondefinability by the necessity lemma.
If all the tests pass, the preceding argument shows that the two ordinary
rank-$`f_{|\Omega|}`$ closures of the encoded languages have no comparable
pair. The [product separator](order.md#separating-two-products) supplies a
positive order-only separator on windows. Translate back by fixed shifts.

For clarity, write $`D_{\rm cov}(t,s)`$ for the binomial sum in the
[order-only preservation theorem](order.md). The resulting bound on
positive successor rank is


```math
1+\big(D_{\rm cov}(f_{|\Omega|},|\Omega|)-1\big)^2+R.
```


Indeed the cover uses the actual window alphabet, and each predicate
for an offset or for the padding pattern costs at most $`R`$ additional
rank. The parameters are finite and computable from the input.
No practical complexity estimate is asserted.

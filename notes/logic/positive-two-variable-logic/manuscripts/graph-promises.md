# Restrictions on the input languages in the cycle reduction

The [cover-cycle reduction](graph-hardness.md) remains valid with
the following promises imposed together.

* Every vertex language is ordinary two-variable definable with
  order and successor.
* Every nonisolated source language is upward closed and every
  nonisolated sink language is downward closed.
* Every such source language is disjoint from every such sink
  language.

Here sources and sinks refer to the original directed acyclic graph.
In particular on the four-cycle oriented from two sources to two
sinks these promises cover all four vertices and all four comparisons.
The finite predicate set is still fixed, and only one language varies.
The binary and all-radii conclusions still hold.

## Checking the lists locally

Write the selected cycle in traversal order as
$`v_0,v_1,\ldots,v_{m-1}`$, with $`v_1`$ receiving stream $`A`$ and
$`v_{m-1}`$ stream $`B`$ from $`v_0`$, independently of the edge
orientations. We have $`m\ge4`$. A triangle in the cover graph
would have an edge with an intermediate vertex.

First take a fixed automaton for the lists at $`v_0`$ allowing any
valid initial configuration. The prescribed initial packet can
be enforced separately by requiring its fixed prefix of events
after deleting idles. This is an ordinary two-variable test with
order alone, by the position tests in the two-stream argument.
The delimiter ensures that a different initial packet cannot have
that prefix.

Enlarge the idle alphabet of every channel by fixed distinct tags
for the states and transitions of this automaton. All tags count as
$`*`$ in extracting streams. At $`v_0`$ an event sends a data symbol on
one channel and the tag of its transition on the other. An idle
letter sends the same state tag on both channels, recording a
self-loop at that state. Thus each position identifies a transition,
including its source and target states. Require a legal accepting
path by checking first and last positions and every adjacent pair.
These are ordinary two-variable tests with successor. The first
packet ensures nonemptiness. At each other cycle vertex allow
exactly pairs of equal data symbols and pairs of arbitrary idle
tags. This requires just letter tests.

To verify the nonhalting direction, keep the accepting list at
$`v_0`$ and use $`M`$ state-tag idles in every gap as in the
[realization argument](graph-hardness.md#realizing-the-comparisons).
Give $`v_1`$ the exact channel sequence it sees from $`v_0`$ including
all tags. Give its other channel the same data positions and one
fixed idle symbol everywhere else. Do the same at $`v_{m-1}`$ for
the other stream. The remaining vertices on the cycle, including
$`v_{m-2}`$, use list $`A`$ with uniform $`M`$ idles carrying just the
fixed symbol on both channels. Outside the cycle keep the previous
witnesses. Nonincident predicate blocks can still be filled with
the prescribed constants.

Each edge at $`v_0`$ on the cycle already matches its entire channel.
On the edge from $`v_{m-2}`$ to $`v_{m-1}`$ in traversal order, first
replace list $`A`$ by list $`B`$ at $`v_{m-2}`$ as before. This vertex
is distinct from $`v_1`$ and its uniform coding permits that replacement.
All remaining cycle comparisons now have identical data streams
on the two sides and only the fixed idle symbol on that edge.
Each gap between data events, including each outer gap, contains
at least one constant run of at least $`M`$ idles in the full vertex
word. This holds also at $`v_1,v_{m-1}`$ because the state tags are
constant in each gap of the list at $`v_0`$. Equalize corresponding
gap lengths by increasing one such run on the shorter side, using
ordinary rank preservation under stretching. Edges off the cycle
only require equalizing the total lengths by the same operation.
This proves all comparisons with the tagged lists.

## Monotonicity at the endpoints

Within the event words at a cycle vertex consider only the blocks
of its two incident cycle edges. Require at least one bit at each
position of each outgoing block, and at most one at each position
of each incoming block. Subject to these requirements, accept if
either block ever fails to be a singleton. Otherwise apply the exact
test of the tagged list just given. Ignore all other blocks. Outside
the cycle we can accept all event words.

These conditions are monotone increasing in outgoing blocks and
decreasing in incoming blocks. A change in those directions preserves
the initial requirements and any nonsingleton defect. If all blocks
remain singletons, their data are unchanged. This gives the required
closure at sources and sinks. Moreover comparison at rank one on
a cycle edge forces singletons at both ends. A universal disjunction
of the bits transfers the lower requirement to the upper endpoint.
An existential conjunction of two distinct bits would transfer a
clash to the upper endpoint where it is forbidden. Thus in any
witness to the comparisons the test of the exact lists still
applies. The same witnesses as before prove the nonhalting direction.

## Disjointness

Prepend a prefix on three fresh bits, using the monotone language
$`L`$ and the words $`u_n,v_n`$ of the
[first-error construction](successor.md#three-predicates).
At every source require the prefix in $`L`$, and at every other
vertex require it outside $`L`$. Ignore the three bits in the event
suffix, and ignore event bits in the prefix.

Use two more bits to mark respectively prefix and suffix. A source
requires at least one mark everywhere and accepts immediately if
both occur together anywhere, subject to that requirement. A sink
requires at most one mark everywhere and accepts immediately if
neither occurs somewhere, subject to its requirement. All other
vertices require exactly one mark everywhere. In the remaining
case of exact marks require that all prefix positions precede
all suffix positions, and apply the two tests above to the
respective intervals. Isolated vertices can be left unrestricted.
These conditions preserve the asserted monotonicities for the same
reason as the singleton tests. They are ordinary two-variable tests
by relativization to the two intervals. Any word common to a
nonisolated source and a nonisolated sink would have exact marks
and its prefix would have to lie both in and outside $`L`$.

In comparable assignments at rank at least one, exact marks are
forced at every nonisolated vertex by the universal disjunction
and existential clash tests, propagating from sources and to
sinks along paths. All stream tests on the suffix now relativize
positively by requiring the suffix mark at existential quantifiers
and disjoining the prefix mark at universal quantifiers. This gives
the halting direction.

For nonhalting inputs use $`u_n`$ at sources and $`v_n`$ elsewhere,
with the prefix mark set throughout and all event bits zero.
Keep the event witnesses above with the suffix mark set and the
three extra bits zero. For a fixed edge, the changes to the suffixes
used above still preserve ordinary rank $`k`$ on windows of the
whole words. The stretches are internal to long constant runs,
and the block substitution leaves enough idle letters in its
fixed initial part to isolate it from the prefix.

The modified suffixes compare pointwise. The prefixes are identical
or are the pair $`u_n,v_n`$. This also works after applying the
fixed-length order-preserving binary code to the extended alphabet.
In the latter pair every lower prefix letter is below both upper
letters at offsets zero and the length difference, as is every
coded bit at offsets zero and the coded length difference. For
$`n`$ large the [endpoint strategy](successor.md#positive-formulas-cannot-distinguish-the-witnesses-in-the-required-direction)
therefore transfers every positive successor sentence of any
prescribed rank across the concatenations. Play the prefix
strategy there and copy positions in the two suffixes, retaining
the two last prefix positions as a matched pair. This preserves
even adjacency and nonadjacency across the cut. For fixed $`r,k`$
a finite set of positive successor sentences suffices by
[window translation](successor-membership.md#window-encoding)
and finiteness of the rank-$`k`$ window tests. Taking $`n`$ large for
these sentences completes the verification.

## Keeping the promises in the binary reduction

Use the same length-$`\ell`$ code as in the
[binary reduction](graph-hardness.md#a-binary-code-and-arbitrary-directed-graphs).
Let a start mean a position beginning three ones. Use two conditions
on binary words.

1. Every position has a start at it or within the preceding
   $`\ell-1`$ positions. The last position, if any, has a start
   exactly $`\ell-1`$ positions earlier.
2. No two distinct starts have distance below $`\ell`$, and no
   start has a one at a mandatory zero offset of the code.

The first condition is positive and the second is the negation
of a positive condition, both on windows of radius $`r\ge\ell`$.
The first forces a start at the beginning of a nonempty word,
gaps of at most $`\ell`$, and a full final block. Together they
give exactly the valid encodings, including the empty word.

At sources require condition 1 and either failure of condition 2
or membership of the decoded word. At sinks require condition 2
and either failure of condition 1 or membership of the decoded
word. Elsewhere require a valid encoding and membership. All
nonisolated vertices in a comparable assignment must then carry
valid codes by propagation of the two tests. A common source
and sink word would also be valid. Between valid encodings an
increase of bits is precisely an increase of the data bits, so
the monotonicities hold on all binary words. Finally an ordinary
two-variable successor formula on decoded words can first be
written as an order-only formula on windows of some finite radius.
Restrict quantifiers to starts and read every such window predicate
by fixed unary shifts in the code. This uses only two variable
names. All promises and the reduction therefore survive binary
coding.

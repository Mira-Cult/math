# Simultaneous positive comparisons on directed acyclic graphs

For [positive-fragment membership](../README.md#positive-fragment-membership) let $`G`$ be a fixed finite
directed acyclic graph. Its reachability order is written $`\le_G`$.
A cover edge $`u\to v`$ means $`u<_G v`$ with no vertex strictly between.
Testing only the cover edges suffices for any preorder on the vertex
values. The **cover graph** here forgets the orientations of those
edges.

At a fixed radius $`r\ge0`$ the inputs are regular word languages
$`L_v`$ over $`2^P`$, one at each vertex. As in the
[forest theorem](forest-gluing.md#all-ranks-at-a-fixed-radius), ask
whether for every $`k\ge1`$ there are $`w_v\in L_v`$ with

```math
D_r(w_u)\sqsubseteq_k D_r(w_v)\qquad(u\to v).
```

Here $`D_0`$ is the identity and $`\sqsubseteq_k`$ means preservation
of every positive two-variable order-only sentence of rank at most
$`k`$. The words may depend on $`k`$.

**Theorem.** If the cover graph is a forest the problem is decidable
for every finite $`P`$ and fixed $`r`$. Otherwise there is a fixed finite
$`P`$ for which the problem is complete for the complements of the
recursively enumerable languages under computable many-one reductions,
at every fixed $`r`$ including zero. Only one vertex language needs to
vary. In the hard case the same result holds with just one predicate
at every sufficiently large fixed radius, and also when the comparison
must hold for every radius and rank.

The forest case is the cited theorem. Failure is recursively enumerable
in all cases. For each given $`r,k`$ enumerate a finite list representing
all the positive formulas through rank $`k`$, by positive Boolean closure
of atoms and lower-rank quantified formulas with the two variable names.
The truth vectors of the sentences on each $`D_r(L_v)`$ can be computed
by finite automata. Test all assignments of these vectors, and enumerate
the specified parameters. We prove hardness by reduction from
nonhalting for the [fixed universal machine](../references.md#sources)
of the [successor separation reduction](undecidable-separation.md#machine-and-packets).
Indeed for any recursively enumerable language one can effectively
encode a recognizer and its input for the universal machine so that
it halts exactly on members.

## Two streams

Use the fixed alphabet of valid configurations of the universal
one-tape machine, encoding the tape through the last nonblank or
the head, whichever is farther right. Let $`c_0`$ be the prescribed
initial configuration and $`f`$ the operation of taking one step,
undefined on halting configurations. The padded convolutions of
$`(c,f(c))`$ are regular. As in the cited reduction, one checks the
finite transition rule at the head, the new head position, and
unchanged tape cells elsewhere. The two lengths differ by at most
one, and omitted cells are blank.

Add distinct fresh symbols $`s,t,z`$ to the configuration alphabet,
calling the resulting alphabet $`\Delta`$. Fix a word $`W`$ listing
every symbol of $`\Delta`$ and write $`P(c)=s\,c\,t\,W`$. Consider
the following pairs of streams, with $`n,N\ge0`$ and arbitrary
nonhalting configurations $`b_1,\ldots,b_n`$:

```math
\begin{aligned}
   A&=P(c_0)P(f(b_1))\cdots P(f(b_n))W^N,\\
   B&=P(b_1)\cdots P(b_n)zW^N .
\end{aligned}
```

There is a regular language of lists of events producing exactly
these pairs. Each event sends one symbol to one of the two streams.
Produce the first packet on $`A`$, then use the regular convolution
test separately for each transition. At a column send the target
symbol to $`A`$ and the source symbol to $`B`$, in that order, skipping
padding. Supply the fixed packet delimiters and $`W`$ on both streams.
Finally send $`z`$ to $`B`$ and a common arbitrary number of copies
of $`W`$ to both. This finite-state procedure can be implemented by
labeling each transition by its fixed short list of events and
expanding the list into a path.

Write $`\equiv_k`$ for ordinary two-variable rank equivalence with
order alone. The streams have the following property.

* If the machine never halts, choose $`b_i=c_{i-1}`$ from its run,
  and $`n,N\ge k`$. Then $`A\equiv_k B`$. Their first $`n`$ packets
  coincide, and each is a full pass over $`\Delta`$. Their common
  suffix $`W^N`$ supplies another $`k`$ passes. Apply the
  [middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence).
* If it halts at $`c_H`$, set $`h=\sum_{i=0}^H |P(c_i)|`$. The streams
  disagree within their first $`h`$ symbols, counting a missing
  symbol as a discrepancy. Indeed, agreement through the first
  true packet forces $`b_1=c_0`$. The delimiter $`t`$ makes distinct
  packets prefix-incomparable and the terminal $`z`$ cannot start
  a packet. Inductively agreement through packet $`i+1`$ forces
  $`b_{i+1}=c_i`$. This is impossible at $`i=H`$ since all $`b_j`$
  are nonhalting. In particular $`A\not\equiv_{h+1} B`$ for every
  choice in the construction. A two-variable sentence inspects
  any given position $`j\le h`$ by existentially testing its letter
  and requiring at least $`j-1`$ but fewer than $`j`$ strictly earlier
  positions. The latter tests use nested strict past quantifiers,
  reusing alternate variable names.

## Edge comparisons

Fix a simple undirected cycle in the cover graph. At one cycle
vertex $`v_0`$ take the lists just constructed, sending $`A`$ on one
incident cycle edge and $`B`$ on the other. At each other cycle
vertex take an arbitrary list of symbols of $`\Delta`$, sending
each symbol to both incident cycle edges at once. Vertices
outside the cycle have empty lists. Allow any number of idle
letters before, between and after events, including when there
are no events. On an incident cycle edge an event that sends
nothing and an idle letter both carry the same fresh symbol $`*`$.

Use one block of predicates indexed by $`\Delta\cup\{*\}`$ for
each cycle edge $`e`$, disjoint across edges. For $`e`$ oriented
$`u\to v`$, give each endpoint the singleton of the symbol it
carries on $`e`$. At every other vertex $`x`$ put all the bits of
this block if $`u<_G x`$, and none otherwise. This defines one
regular word language per vertex, with just the language at
$`v_0`$ depending on the initial configuration.

For the edge $`e`$ itself, inclusion in this block requires equal
symbols, including $`*`$. It is automatic on every other cover
edge. Indeed, a different successor of $`u`$ along a cover edge
gets the whole block, as does every strict successor of $`v`$.
A different predecessor of $`v`$ along a cover edge gets none,
since it cannot lie strictly between $`u`$ and $`v`$. All strict
predecessors of $`u`$ get none, and elsewhere inclusion follows
from transitivity of $`<_G`$.

On either endpoint of $`e`$, delete all $`*`$ positions to recover
the stream sent on $`e`$. Every ordinary order-only rank-$`k`$
two-variable sentence on this stream is a positive order-only
rank-at-most-$`k`$ test on the endpoint's $`D_r`$ encoding. Push
negations to atoms. Use the center bit for each letter and the
disjunction of the other bits of the block for its complement.
Relativize existential quantifiers by requiring some bit indexed
by $`\Delta`$ and universal quantifiers by disjoining the $`*`$ bit.
Structural complements are available. The same construction
applies to the negated sentence. Thus positive preservation on
the edge forces ordinary rank-$`k`$ equivalence of the two streams,
in either orientation of the edge. Following the cycle, identity
of the two streams at every vertex other than $`v_0`$ gives
$`A\equiv_k B`$. This rules out the all-ranks condition on halting
inputs.

## Realizing the comparisons

Suppose now the machine never halts. Fix $`r,k`$ and choose the
pair $`A,B`$ with $`A\equiv_k B`$ given above. Put the list $`A`$
at all other cycle vertices. Give every gap at every vertex
exactly $`M=2r+2k+2`$ idle letters, including the two end gaps
or the unique gap for an empty list. These are the physical
words for the simultaneous comparisons.

We record two facts that also work after applying any fixed
constant-length nonerasing code to the letters, taking windows
after coding. Here lengths of idle runs count entire copies of
the idle letter, before coding.

1. Increasing any idle run from length at least $`M`$ preserves
   ordinary rank $`k`$ on the windows. Leave $`r`$ copies at each end
   unchanged. The remaining copies give a power of a fixed word
   of windows over one period, with at least $`2k`$ periods.
   The middle-factor lemma and concatenation give the assertion.
2. At a cycle vertex other than $`v_0`$, replacing list $`A`$ by list
   $`B`$ with the same uniform idle spacing preserves ordinary rank
   $`k`$ on the windows. Cut every idle run after $`\lfloor M/2\rfloor`$
   copies. The window word has a fixed prefix and suffix and,
   between them, one fixed block per stream symbol. Both sides
   of every cut inside the run have enough copies to fix all
   windows there independently of the adjacent events. Ordinary
   rank equivalence is preserved under such block substitution.
   To see this, interpret each position of a substituted block
   by its source position and an offset. Split each quantifier
   into the finitely many offset cases, testing validity from
   the source letter. Letters are determined by the offset and
   source letter, and order is lexicographic. This uses the same
   two variables and no extra rank. Now apply concatenation.

On any one cycle edge the streams agree, except possibly for
the edge carrying $`B`$ at $`v_0`$. On that edge first use fact 2
at the other endpoint. For matching streams align the events
sending successive symbols in order. In each interval between
these events, including the outer intervals, place all other
events from either endpoint in any order respecting their two
lists, against idle letters on the opposite side. Insert $`M`$
simultaneous idle positions at both ends and between every two
successive events of this joint list. Each original idle run
has only been lengthened or retained. The two resulting words
compare pointwise on this edge by the block construction. For
a cover edge outside the cycle all letter pairs already compare,
so we may simply equalize lengths by increasing idle runs.

Pointwise inclusion implies pointwise inclusion of the physical
windows, also after any order-preserving fixed-length code.
By fact 1, fact 2 and positivity, the original words with uniform
idle runs therefore satisfy every required positive comparison
at rank $`k`$. The modifications used to verify one edge need
only preserve ordinary rank on its endpoints. The original
words are the same for all edges. This proves the reduction
for the stated finite predicate set.

## A binary code and arbitrary directed graphs

For $`p`$ predicates code their truth values by the length
$`\ell=4+2p`$ binary block

```math
1110\,b_1 0\cdots b_p 0 .
```

The code preserves inclusion. At any radius $`r\ge\ell`$, a
block start is positively recognizable in the windows by
three consecutive ones starting there. A nonstart is also
positively recognizable, by a block start at one of the preceding
$`\ell-1`$ offsets. The ones at fixed offsets of a block start
recover its original bits. Thus the positive stream translation
still works. Existential quantifiers require a block start,
and universal quantifiers further disjoin the nonstart test.
The realization just proved applies to the code. This gives
hardness for one predicate, including for the version asking
for such words for every pair $`r,k`$, since in the nonhalting
case the construction works for every radius. By the
[window translation](successor-membership.md#window-encoding),
this latter version equivalently asks for comparisons at every
positive two-variable rank with order and successor. In both
directions finitely many sentences suffice at any one rank,
and tests at smaller radii can be read at larger ones.

For a finite directed graph with cycles, contract the strongly
connected components and take the cover graph of the resulting
reachability order. If this cover graph contains an undirected
cycle, give one representative in each component the language
from the reduction, and give all other vertices the full language.
This still varies only one vertex language. Identical words can be
used within a component in a yes-instance, and conversely one can
restrict to the chosen representatives by transitivity of
$`\sqsubseteq_k`$. This observation does not
settle arbitrary languages within a nontrivial component when
the cover graph of the contraction is a forest.

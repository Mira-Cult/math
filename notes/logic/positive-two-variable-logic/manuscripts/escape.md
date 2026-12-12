# Avoiding every bounded expression on several tapes

For [positive-fragment membership](../README.md#positive-fragment-membership), we extend the
[simultaneous pumping test](separation.md#pumping-all-checks-at-once).
We will apply the extension to the [Horn systems](horn.md) used to
find simultaneous positive definitions.

## The path problem

Use a finite directed graph with initial and final vertices as in
[the threshold graph](separation.md#one-finite-graph-for-all-thresholds).
Each counter starts inactive. A start sets it to zero, ticks increase
it by one, and a finish checks that the count is at least a common
integer $`q\ge1`$ and makes it inactive. Finite control enforces these
phases and requires all counters inactive at acceptance. A path
passing all the checks and going from an initial to a final vertex
is called successful at $`q`$.

Fix a finite nonempty output alphabet $`\Delta`$ and a finite number of
tapes, possibly zero. On each tape, an edge may be silent or emit
one subset of $`\Delta`$. Emission of the empty subset is different
from silence. The output of a path on one tape is a sequence of
subsets. A spelling chooses one letter from each, so the sequence
of length zero spells the empty word. Say that $`D\subseteq\Delta^*`$
meets a tape if some spelling belongs to $`D`$.

A bounded expression is $`D=v_1^*\cdots v_l^*`$ with nonempty fixed
words $`v_i`$, allowing $`l=0`$. Finite unions and concatenations of
sets contained in bounded expressions are again contained in a
bounded expression, by concatenating the lists of words.

**Theorem.** It is decidable whether for **every** $`q\ge1`$ and
**every** bounded expression $`D`$ there exists a path successful at
$`q`$ on which $`D`$ meets none of the tapes.

## A conflict inside a component

First ignore counters. Fix one strongly connected component, a
vertex $`v`$ in it and a tape. Consider closed walks at $`v`$. Call
it a conflict if there are at most $`|\Delta|`$ such walks and
one positive index $`d`$ such that they all emit at least $`d`$
subsets on this tape and their $`d`$-th subsets have empty intersection.

If there is no conflict, there is one ultimately periodic infinite
word such that every walk starting at $`v`$ within the component
can spell the prefix of matching length. Indeed for each $`d`$ the
possible $`d`$-th subsets share a letter, since otherwise we could
take one walk excluding each letter and return to $`v`$. If no such
emission is possible take any letter. Choose always the first
available letter in a fixed ordering. The resulting word is
ultimately periodic. The set of vertices reachable from $`v`$ with
exactly $`d-1`$ emissions determines the possible next subsets and
the next reachable set, by taking emitting edges and closing under
silent moves. This is iteration on a finite set.

Every walk anywhere in this component can be prefixed by a path
from $`v`$, so it has a spelling that is a factor of this same
ultimately periodic word. The set of factors is contained in a
bounded expression. Indeed each uses at most a piece of the initial
transient, a partial period, a power of the period and another
partial period. There are only finitely many choices for the
bounded pieces.

## Schemes at a fixed threshold

A scheme has the form

```math
R_0\,\mathcal B_1^*\,R_1\cdots
                       \mathcal B_b^*\,R_b .                  \tag{1}
```

The $`R_i`$ are fixed connecting walks. Each $`\mathcal B_i`$ is a
list of one to $`|\Delta|`$ fixed closed walks based at the common
vertex between the adjacent connectors. The star permits arbitrary
concatenations from its list, including the empty one. Require the
following.

* Each tape is assigned either an emission of the empty subset in
  a connector or one list witnessing a conflict on that tape.
  Use one list per tape of the second kind, so $`b`$ is bounded by
  the tape count.
* **Every** expansion of (1) is successful at $`q`$.

For fixed $`q`$ a scheme exists precisely when for every $`D`$ there is
a successful path meeting the avoidance requirement.

To see necessity, cap every counter at $`q`$ and include its value
in the state. The resulting graph is finite. Partition accepting
walks by their routes through the acyclic graph of strongly
connected components, specifying crossing edges and initial and
final vertices. There are finitely many routes.

Suppose that for each route there is some tape with no empty
emission on crossing edges and no conflict in any component,
using a chosen base vertex in each component. By the preceding
argument, for each route its chosen tape always has a spelling
in a single bounded expression. Include one chosen letter for
each crossing edge emitting on that tape. Combining the finitely
many expressions gives one $`D`$ that meets some tape of every
successful path, contrary to hypothesis. Thus on some route
every tape has either an empty emission on a crossing edge or
a conflict in a component. Visit the specified bases in route
order, using strong connectivity within components. Take these
connecting walks and the conflicting loops in the capped graph.
All star expansions work since each loop returns to its exact
capped state. Forget the values to obtain (1).

Conversely take $`D=v_1^*\cdots v_l^*`$ and let $`p`$ be a positive
common multiple of the word lengths, taking $`1`$ for the empty list.
For each list in (1), take $`p`$ copies of its first walk followed
by $`p`$ copies of the second, and so on. On the assigned tape the
distinguished $`d`$-th emissions in the first copy of each walk are
at offsets congruent modulo $`p`$. Thus no spelling of this block
can be a factor of any $`v_i^*`$, since the letters at all these
offsets would have to agree.
Repeat the block $`l+1`$ times within the star. These nonempty
blocks cannot all straddle boundaries of the $`l`$ powers in a
spelling in $`D`$. For $`l=0`$ even one nonempty block suffices.
Tapes with an empty emission in a connector have no spelling
at all. This proves the converse simultaneously on all tapes.

## Eliminating the threshold

The issue is to find schemes without putting the numerical
counter values into the state. We give a finite graph with
threshold tests only. Let $`t`$ be the number of tapes. For
each $`q`$ we arrange the implications

```math
\text{scheme at }(t+3)q
 \ \Longrightarrow\ \text{new graph succeeds at }q
 \ \Longrightarrow\ \text{scheme at }q .                       \tag{2}
```

The [pumping lemma](separation.md#pumping-all-checks-at-once)
will then decide the question by testing one threshold.

Guess the finite form of (1), including all connector and loop
endpoints in the original graph, the initial and final vertices
and the tape assignments. A *piece* means one connector or one
alternative walk within a list. For each piece and each counter
the active flags at its ends are fixed. Classify its actions as follows.

* If there is no start or finish, then it is inactive throughout,
  or its ticks form one through fragment.
* Otherwise, an initially active counter has an initial fragment
  of ticks up to the first finish. A finally active counter has
  a final fragment from the last start. Each start and its matching
  finish both in the piece enclose a complete interval of ticks.

Guess this finite shape, leaving the number of complete intervals
unrestricted. Mark any subset of the partial fragments, including
through fragments. Each marked fragment must have at least $`q`$ ticks.
Each complete interval must also have at least $`q`$ ticks.

Impose one more finite condition on the guesses. Every counter
interval crossing a piece boundary in any expansion of (1) must
contain a marked fragment. This is a regular test on sequences
of piece names. In a scan, an open interval at a boundary carries
a bit saying whether a marked fragment has been seen. A through
fragment updates the bit by disjunction. On an initial fragment,
the incoming bit or this fragment must be marked. A final
fragment sets the new bit. Test reachability of any violation
in the regular set (1) over piece names, discarding such guesses.

Checking the remaining requirements uses a graph independent of $`q`$.

* Simulate each piece once with its own fresh counters. Its shape
  and the division into fragments are regular checks. Test every
  complete interval by the original three actions in this copy.
  For a marked fragment insert a local start before it, tick for
  each of its ticks and impose a local finish at its end, even if
  an endpoint is a piece boundary. Unmarked partial fragments
  need only finite control. Active flags of the original walk
  are always respected.
* Check the required empty emissions in connectors by finite
  control. For a list witnessing a conflict, synchronize its walks
  on emissions of the assigned tape up to the chosen index, taking
  silent moves independently. At the chosen simultaneous emission
  require empty intersection of the subsets, then let the runs finish
  independently. This tests existence of a common index without
  needing to store it.

Take the finite union over all guesses and split simultaneous
actions into paths in the usual way. The new counters start and
end inactive and have only start, tick and finish actions. The
piece descriptions guarantee that every expansion passes at $`q`$,
which proves the second implication of (2).

For the first implication, take a scheme at $`(t+3)q`$ and mark
all partial fragments with at least $`q`$ ticks. Every piece occurs
in some expansion, so the complete intervals pass. If some
crossing interval has no marked fragment, keep its start and finish
pieces and delete all loop instances strictly between them.
This is another expansion of (1). There were no starts or finishes
of this counter between the two chosen endpoints. Its interval
in the shortened expansion now uses at most $`b+1`$ connectors
and at most two loop instances. It has fewer than $`(t+3)q`$ ticks,
a contradiction. The finite mark test thus succeeds. This proves
(2) and the theorem. $`\square`$

## Horn systems with a bounded exception

Allow the following extra data for each rule of [the simultaneous
definition problem](horn.md). Give finitely many functions on the
guard language $`E`$, each sending $`w`$ to a sequence of $`|w|`$ subsets
of $`\Delta`$, with the tuple of outputs and $`w`$ recognized
synchronously by a finite automaton. The list may be empty. We
seek a **single** bounded expression $`D`$ and simultaneous definitions
at the given radius, with a rule required at $`w\in E`$ only if $`D`$
meets none of its outputs there.

**Corollary.** Existence of such a solution is decidable, for either
orientation of the system, and witnesses can be constructed.

For fixed $`D`$ the modified guards are regular. In the
[bounded derivation trees](horn.md#small-trees-of-implications)
use the original guard automata annotated to emit the listed
sequences, with separate tapes for each node and each function.
Carry the tapes along unaltered in the synchronization, making
all unrelated moves silent on them. This is possible even with
a window encoding by buffering positions for the fixed radius,
emitting each output once in order. A rule tree is a witness at
threshold $`q`$ for the modified guards exactly if its graph has
a successful path at $`q`$ avoiding $`D`$ on every tape.

When taking the finite union of the tree graphs, pad shorter tape
lists with a single emission of the empty subset on each unused
tape, so no such tape can meet $`D`$. By the
[rank comparison](horn.md#checking-all-ranks) absence of a solution
for every choice of $`D`$ is exactly the universal condition of the
path theorem. The graph, including its counter discipline, does
not depend on $`D`$. Finally, in the positive case enumerate the
expression and the defining formulas together, using regular
inclusion to check each candidate. $`\square`$

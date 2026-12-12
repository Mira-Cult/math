# Complexity of two-variable membership with successor

This sharpens the [membership test](successor-membership.md) in
[positive-fragment membership](../README.md#positive-fragment-membership). Given an automaton, the question
is definability of its language of finite words, including the empty
word. Use order and successor with their structural complements, and
the alphabet $`\Sigma=2^P`$.

**Theorem.** For every fixed finite nonempty predicate set $`P`$,
membership in predicate-positive two-variable logic is NL-complete
on explicit deterministic automata and PSPACE-complete on explicit
nondeterministic automata. Both hardness results hold under the
simultaneous promises of monotonicity and ordinary two-variable
definability with successor. Ordinary two-variable membership itself
has the same complexities, with hardness even on monotone languages.
We use deterministic logarithmic-space many-one reductions for NL
and polynomial-time many-one reductions for PSPACE.

The space upper bounds work also for varying $`P`$ with an explicit
alphabet. An $`n`$-state deterministic input having a positive definition
has one on [padded windows](successor-membership.md#window-encoding)
of radius $`O(n^5)`$ using positive order-only logic.

The earlier tests examine two stretches with many passes through
a common alphabet of overlapping windows. A single strongly connected
component of a graph on pairs of automaton states will supply both
stretches here. This lets the decision procedure work directly on
the original automaton. The radius bound enters the proof that
passing the tests suffices.

## Three path tests

Take a complete deterministic automaton with state set $`Q`$ of size
$`n`$. Write $`p w`$ for the state after reading $`w`$ from $`p`$. For
states $`p,q`$ write $`p\sqsubseteq q`$ if every continuation accepted
from $`p`$ is accepted from $`q`$, and $`p\simeq q`$ for equivalence in
this preorder. Both relations are preserved by reading the same
word on the two sides. The automaton need not be minimal.

Choose a reachable state $`p`$ and a state $`q`$. In the graph on
$`Q^2`$ in which both coordinates read the same letter, let $`C`$ be
the strong component of $`b=(p,q)`$. A witness uses one row of this
table throughout. The letter $`x`$ is on an actual run in $`Q`$ and
$`y`$ on a walk in $`C`$.

| Mode | State requirement | Allowed actual and walk letters |
| --- | --- | --- |
| Equal | $`p\not\simeq q`$ | $`x=y`$ |
| Lower | $`q\not\sqsubseteq p`$ | $`x\subseteq y`$ |
| Upper | $`p\not\sqsubseteq q`$ | $`x\supseteq y`$ |

Put $`B=1+n^5`$. Seek a word $`Z`$ taking $`p`$ to $`q`$, split into
one or more chunks of length at least $`B`$. For each chunk take
**two** walks in $`C`$ of its length, called its left and right
walks. Both must respect the letter condition at each step. Require

* the first left walk to start at $`b`$,
* each right walk except the last to end where the next left
  walk begins,
* the last right walk to end at $`b`$.

Thus each adjacent pair of chunks has a single walk respecting
the comparison on that pair. The two walks of one chunk may
disagree completely.

**Criterion.** Ordinary membership is equivalent to absence of
an equal witness. Positive membership is equivalent to monotonicity
and absence of lower and upper witnesses. The latter absences already
exclude an equal witness, since distinguishable states fail at
least one direction of continuation inclusion.

## A witness defeats definitions at every radius

Fix a witness, a word $`s`$ reaching $`p`$, and a suffix $`t`$ witnessing
the state requirement in the table. Let the target radius $`h`$ and
order-only rank $`m`$ be arbitrary positive integers.

In each chunk record at every cut the current actual state and
both walk vertices. There are at most $`n(n^2)^2=n^5`$ possible
records. Between two cuts with identical records repeat the
nonempty piece, on the actual run and on both walks together,
until the chunk has length greater than $`2h`$. Every endpoint
survives unchanged. Write $`Z'`$ for the new actual word.

Let $`\Lambda`$ consist of all length-$`(2h+1)`$ words readable on
walks inside $`C`$. There is a closed walk $`T`$ based at $`b`$ with
each such word occurring wholly within it. Indeed $`C`$ contains
a nonempty cycle by the first walk and strong connectivity, so
there are walks of every length. Concatenate one for each word
using connecting paths and return to $`b`$. Take $`|T|>2h`$.

Consider the two words

```math
\begin{aligned}
 w_0 &= s\, T^{m+2}\phantom{Z'}T^{m+2}\,t,\\
 w_1 &= s\, T^{m+2} Z' T^{m+2}\,t .
\end{aligned}
```

Since $`T`$ fixes both $`p`$ and $`q`$, the states before $`t`$ are
$`p`$ and $`q`$, respectively. In the radius-$`h`$ encodings use the
inner $`m`$ copies of each group of $`m+2`$ as passes, leaving one
spare copy at each end of the group. Each pass contains all of
$`\Lambda`$ and uses only $`\Lambda`$, by the choice of $`T`$ and the
closed joins. The encodings agree from the beginning through
the left passes and from the right passes to the end.

The middle of $`D_h(w_0)`$ between these passes uses only
$`\Lambda`$. Each letter in the corresponding middle of $`D_h(w_1)`$
has a comparison in the table's direction with a member of
$`\Lambda`$. A window internal to $`Z'`$ fits in one chunk or two
adjacent chunks. At the two joins with $`T`$, the exterior walks
at $`b`$ extend over the required part of $`T`$. Other windows
in this middle already belong to $`\Lambda`$.

Change the latter middle letter by letter to these chosen
members of $`\Lambda`$, obtaining a formal word $`V`$ with no
overlap requirement. The [middle-factor and concatenation
lemmas](separation.md#approximating-ordinary-rank-equivalence)
give ordinary rank-$`m`$ agreement of $`V`$ with $`D_h(w_0)`$.
This rules out a defining order-only sentence on these windows
at this rank in the appropriate fragment.

* In equal mode $`V=D_h(w_1)`$, despite the different outcomes.
* In lower mode $`w_1`$ is accepted and $`w_0`$ rejected. A positive
  test true on $`D_h(w_1)`$ would hold on the increased word $`V`$,
  hence on $`D_h(w_0)`$.
* In upper mode $`w_0`$ is accepted and $`w_1`$ rejected. Such a
  test true on $`D_h(w_0)`$ would hold on $`V`$, hence on the
  larger $`D_h(w_1)`$.

The window translation of any proposed definition supplies some
$`h,m`$, proving the claimed obstruction. Monotonicity is necessary
for positive membership by syntax.

## What absence of witnesses gives at a fixed radius

Put

```math
r=4B,\qquad g=2n^2+4 .
```

A nonpadded radius-$`r`$ window is an edge from its length-$`2r`$
prefix to its length-$`2r`$ suffix. Read the center letters of
walks of such edges when acting on $`Q`$. Apply the letter comparison
of each mode to windows coordinatewise.

### A closed walk

Let $`E`$ be a nonempty closed walk from a vertex $`v`$, acting
idempotently on $`Q`$. Write $`A`$ for its set of edges. Let $`W`$
be any closed walk from $`v`$, possibly empty, each of whose edges
compares to **some** edge of $`A`$ in the chosen mode, with $`W`$
on the actual side. Assume $`p`$ reachable, $`pE=p`$, and set
$`q=pWE`$. If the chosen mode has no witness, then

```math
\begin{array}{c|ccc}
 \text{mode}&\text{equal}&\text{lower}&\text{upper}\\ \hline
 \text{conclusion}& p\simeq q & q\sqsubseteq p & p\sqsubseteq q .
 \end{array}
 \tag{1}
```


Indeed $`qE=q`$, so $`E`$ traces a closed walk on the pair $`(p,q)`$
in its component $`C`$. Every length-$`(2r+1)`$ factor of the center
sequence

```math
\cdots E E\,W\,E E\cdots
```

compares to a word readable inside $`C`$. By overlap such a factor
is exactly the window edge at its center. The matching edge of
$`A`$ occurs on $`E`$, so its underlying word occurs on repeated
turns of $`E`$ in $`C`$. Shorter factors inherit the comparison.

Choose $`a`$ with $`|E^a|\ge 10B`$ and split $`Z=E^a W E^a`$ into
chunks of lengths in $`[B,2B)`$ with the first and last of length
$`B`$, adding any remainder to an interior chunk. The actual run
takes $`p`$ to $`q`$. Adjacent pairs have length less than $`4B`$,
so each has the required walk in $`C`$. For the two exterior walks
follow the first and last $`B`$ steps of the surrounding $`E^a`$
turns, respectively starting and ending at $`(p,q)`$. Failure of
the indicated conclusion would give a witness. This proves (1).

### Two different guards

Consider valid encodings

```math
P_0\, I\, U\, J\, P_1,\qquad
                   P_0\, I\, V\, J\, P_1
```

at radius $`r`$, with $`I,J`$ each a product of at least $`g`$ passes
on the same nonempty nonpadded alphabet $`A`$. A pass uses only
$`A`$ and contains every member of $`A`$. Let $`V`$ be over $`A`$.
Require that each edge of $`U`$ compare to some member of $`A`$
in the chosen mode. Both middle lists may be empty.

Suppose there are no equal witnesses and no witnesses in the
chosen mode. Use the [two-guard selection](ordinary-radius.md#two-different-guards).
Briefly, in every other pass of $`I`$ take a cut before one
fixed edge of $`A`$. Two cuts have identical pairs of run states.
The intervening walk is closed at the initial vertex $`v`$ of
this edge, covers $`A`$ by the skipped pass, and returns both
runs to their respective states. Repeat in $`J`$ with the same
edge. Power the two walks separately to idempotent actions
$`E,F`$, for instance by exponent $`n!`$. These powers preserve
the respective states at the selected cuts.

Write $`p`$ for the common state at the first left cut and $`u,w`$
for the two walks from the second left to the first right cut.
Thus $`pE=p`$, and the states at the second right cut are
$`p u F,p w F`$. The walks $`u,w`$ are closed at $`v`$.
The first meets the chosen comparison on every edge, and $`w`$
uses only $`A`$.

Apply (1) for the guard $`E`$ to $`W=uF`$ and put $`q=p u F E`$.
We also have

```math
p u F \simeq p u F E w F = q w F
                         \tag{2}
```

by (1) in equal mode for the guard $`F`$, reachable state $`p u F`$
and walk $`E w`$. This use of equality needs only the clean walk
$`w`$ to finish the insertion. Since reading $`w F`$ preserves the
continuation preorder, (1) and (2) give

```math
\begin{array}{c|ccc}
 \text{mode}&\text{equal}&\text{lower}&\text{upper}\\ \hline
 \text{conclusion}& p u F\simeq p w F &
 p u F\sqsubseteq p w F & p w F\sqsubseteq p u F .
 \end{array}
```

The remaining suffix is common, so these relations give the
corresponding implications on acceptance.

### Applying the two earlier tests

In equal mode this is precisely the replacement property used
in the [conversion to an ordinary definition](ordinary-radius.md#from-replacements-to-an-ordinary-definition).
It yields ordinary membership from absence of equal witnesses.

For positive membership, suppose the language is monotone and
there are no lower or upper witnesses. We have both implications
in the [bounded test](successor-membership.md#a-bounded-test)
at the displayed $`r,g`$ with **$`D=1`$**. Indeed the single-edge
comparisons suffice, and the guards themselves already lie in
$`A`$. The earlier formulas for $`D,g`$ serve the necessity proof there.
The [sufficiency proof](successor-membership.md#sufficiency-of-the-two-tests)
works unchanged with these new parameters. To specify the
dependence, its buffered decompositions take $`g+5`$ passes on
each side. Two innermost passes can go to a zone and a further
one can absorb the $`r`$-position adjustment. The remaining
guards have at least $`g`$ passes. Its local verification asks
only for comparisons of factors of at most $`D+2r`$ underlying
positions to check the tests. It uses no lower bound on $`D`$
beyond positivity. Thus the same proof gives a positive test
on windows of radius

```math
R=100(D+2r+1)=100(2r+2).
```

This proves the criterion and the radius bound.

## Space bounds

Nonmembership on a deterministic input is in NL. Monotonicity
failure is [pair reachability](order.md#membership-and-separation)
with comparable letters. The complexity for monotonicity alone
is given by [IKM25, Proposition 31](../references.md#sources).
To seek a path witness guess the mode and $`p,q`$. Check
reachability of $`p`$ and guess a suffix proving the required
state distinction, using ordinary reachability in $`Q`$ and $`Q^2`$.

Store the actual state, two vertices of $`C`$ and a length counter
capped at $`B`$. Start with actual state $`p`$, first vertex $`b`$,
second vertex arbitrary in $`C`$ and counter zero. Guess one step
on each of the three runs, respecting the two comparisons and
staying in $`C`$ for both walks. Increment the capped counter.
Whenever it reaches or remains at $`B`$ one may also do either
of the following.

* End the chunk, move the second vertex into the first slot,
  guess a new second vertex in $`C`$, and reset the counter.
* Finish if the actual state is $`q`$ and the second vertex is $`b`$.

These configurations are polynomially many, so a successful
path can be taken without repeated configurations. Each test
of membership in $`C`$ uses two guessed paths of length at most
$`n^2`$ to and from $`b`$. Thus all guesses use logarithmic space,
including counters for path lengths. Complementation in NL by
[Immerman's theorem](../references.md#sources) gives the desired
upper bounds for membership.

For a nondeterministic input simulate the deterministic procedure
on subsets, computing transitions as needed and taking epsilon
closures if the presentation allows empty moves. Storing a constant
number of subsets and counters polynomially bounded in the
number of subsets takes polynomial space. The
[configuration reachability argument](simultaneous-radius.md#decision-space-and-separator-rank)
by recursive halving gives the same space class deterministically,
which also permits complementation.

## Hardness under the promises

We need a source of hard instances with only finitely many
exceptional prefixes. Finiteness ensures ordinary definability
in the reduction for positive membership.

### Finite exceptions

Over a binary alphabet write $`H`$ for a finite language. Given
an automaton for its **complement**, deciding $`H=\varnothing`$
is NL-hard for deterministic input and PSPACE-hard for
nondeterministic input, even allowing only a singleton or the
empty set in the latter case.

For the deterministic assertion take a nondeterministic
logarithmic-space machine for the complement of any language
in NL, with at most two choices per step. On a given input
let $`N`$ be a polynomial bound on its number of configurations.
A reachable accepting configuration has a path of length at
most $`N`$. Let $`H`$ consist of length-$`N`$ strings specifying
accepting paths, allowing arbitrary padding of choices after
acceptance. A deterministic automaton stores the current
configuration and step up to $`N`$, using a dead state for
invalid choices. It checks for an accepting outcome at exactly
that length. Complement its final states. This construction
outputs the table in logarithmic space by enumerating the
configurations, counters and bits. Thus $`H`$ is empty exactly
on the original yes instances.

For the nondeterministic assertion take a deterministic
polynomial-space halting machine for the complement of any
language in PSPACE. Fix a single tape, with a polynomial
bound on its used cells. Equivalently one can keep a fixed
number of tapes on tracks and scan them for each step.
Encode an accepting history by nonempty rows of fixed polynomial
width separated by a fresh symbol. A row lists all cells
with the current state marked at the unique head. The first
row must be the exact initial configuration. Only the last
row may be halting and it must be accepting. Require consecutive
rows to follow the machine transition. Determinism gives at
most one such history for the input.

A polynomial-size nondeterministic automaton accepts exactly
the failures of these requirements. Row format, head counts
capped at two, halting conditions and the initial row are
checked with a column counter and finite control. For a
transition failure guess a row with a successor and a column.
Read the triple around this column, using fixed boundary
symbols, and compare the predicted symbol with the same
column in the next row. The prediction is local since only
the head writes and moves by at most one step. A step leaving
the tape is detected at the boundary. Counters up to the
row width and the chosen column suffice. Take the union of
these checks. Use distinct fixed-length binary codes for
the finite row alphabet and separator, accepting malformed
codes as well. The binary automaton is constructible in
polynomial time and rejects exactly the valid accepting
history, if present. Again $`H`$ is empty exactly on yes instances.

### Attaching a fixed suffix language

Use five symbols $`a_0,a_1,\delta,d_0,d_1`$, ordered by equality
and the one strict comparison $`d_0<d_1`$. Write $`a(w),d(t)`$
for the two respective encodings of binary strings. Given a
fixed monotone regular binary language $`X`$, let $`K`$ contain
all words over these five symbols **except**

```math
a(w)\,\delta\, d(t),
                     \qquad w\in H,\quad t\notin X .
```

This language is monotone. Increases preserve the form of the
word and the prefix, and can only increase the binary suffix.
An automaton for $`K`$ accepts words outside the displayed format,
or within it tests $`w\notin H`$ or $`t\in X`$. This uses the given
automaton and fixed finite control, with deterministic or
nondeterministic input as appropriate. In particular no
determinization of the history check is used.

If $`X`$ is ordinary two-variable definable, so is $`K`$. There
are finitely many exceptional prefixes $`a(w)\delta`$. Each
can be tested by fixed shifts from the first position. For
a fixed such prefix the remaining positions form a suffix
specified by a fixed minimum number of predecessors. Require
that suffix to use only data symbols and relativize the
ordinary definition of $`X`$ to it. Successor on a suffix is
the original successor. Ordinary Boolean operations give $`K`$.
No formula size bound is needed.

### Returning to one predicate

As in the [one-bit covering code](covering-center.md#keeping-the-covered-language-positive-with-one-bit),
encode a letter by a block starting with three ones. Use

```math
1110\, b_1 0\, b_2 0\, b_3 0\,
                            b_4 0\, b_5 0 .
```

Exactly one of the first four bits $`b_1,\ldots,b_4`$ is set,
selecting respectively $`a_0,a_1,\delta`$ or data. The bit $`b_5`$
is one exactly for $`d_1`$. Denote the code by $`c`$ and the block
length by $`\ell=14`$. Three consecutive ones occur in a code
word precisely at block starts.

Use a positive error test $`E`$ for any of these events.

* Two starts of three ones have distance in $`[1,\ell-1]`$.
* At such a start a one occurs in a forced zero slot, meaning
  an offset in $`\{3,5,7,9,11,13\}`$ counting from zero.
* At such a start two of the four tag bits are set, or one of
  the first three is set together with $`b_5`$.

Let $`G`$ require every position to belong to an interval of
length $`\ell`$ beginning with three ones and with at least one
tag bit set. These are positive two-variable tests by fixed
shifts. Outside $`E`$, the intervals in $`G`$ are identical or
disjoint, so $`G`$ holds exactly on valid codes, including the
empty code.

Output the binary language

```math
E\ \cup\ c(K).
```

This transformation uses fixed finite control for the code
and errors, and preserves the size and reduction bounds.
It preserves monotonicity. Indeed errors persist, and any
increase of a valid code that escapes $`E`$ can only change
$`d_0`$ to $`d_1`$ in some blocks. It preserves ordinary
definability. First use the [window translation](successor-membership.md#window-encoding)
on the original alphabet to replace successor by unary tests
of letters and padding at fixed offsets, with order alone
between quantified positions. On valid codes restrict quantifiers
to block starts. For an offset $`j`$, move $`j\ell`$ positions
from the start by repeated unary shifts. Test whether that
position exists and, if so, read the exact code there by unary
shifts. Thus the translation needs no binary formula for
distance $`\ell`$ with both variables free.

If $`H=\varnothing`$ the output is $`E\cup G`$, hence positive.
If $`w\in H`$, its restriction to the words

```math
c(a(w)\delta)\,c(d(t))
```

tests exactly $`t\in X`$. Any ordinary or positive two-variable
definition of the output pulls back to one of $`X`$ in the
same fragment. For detail, in each quantifier split positions
into the finitely many fixed prefix positions and the $`\ell`$
possible offsets in a data block. Use disjunction and existential
quantification, or conjunction and universal quantification,
respectively. In a data block keep that variable for the
corresponding position of $`t`$. A bit test becomes a constant
or the original bit predicate. Order and equality use the
block positions and fixed offsets. Successor is either internal
to a block, across adjacent blocks, internal to the prefix,
or from its last position to the first data block. These and
their structural complements use just comparisons, successor,
its complement and the first-position test and its complement.
Unary structural tests can bind the other variable locally.
Truth and falsity are available also on the empty input, for
instance by $`\forall x\,(x\le x)`$ and $`\exists x\,(x<x)`$.
Thus the translation preserves positivity, including when
$`t`$ is empty.

For positive membership take the fixed
[monotone ordinary counterexample](successor.md) as $`X`$. This
gives the simultaneous promises, with positive definability
exactly for empty $`H`$. For ordinary membership take instead
the binary language of even lengths. It is monotone and has
no ordinary definition. For fixed radius and rank the window
encodings of sufficiently long constant words agree to that
rank, by the middle-factor lemma on their constant interiors.
Even and odd lengths both occur there. This proves ordinary
hardness under monotonicity. Extra predicates can be ignored
and set to false in any proposed definition. This completes
the theorem. $`\square`$

## Comparison with the ordinary algebraic criterion

For ordinary membership one can obtain the space upper bound
independently from [Place and Segoufin, Theorem 3, equation
(1)](../references.md#sources). In the syntactic semigroup
of nonempty words their criterion is

```math
H=H t H,\qquad H=(e s e t e)^\omega,
               \qquad e^2=e .
```

The empty word can be treated separately, and its acceptance
does not affect comparisons of nonempty words in contexts.

Here are details of the small-space reduction of this identity.
Failure is equivalent to reachable distinguishable states
$`p,q`$ and nonempty words $`e,s',t`$ with $`e`$ acting idempotently
on $`Q`$ such that, writing $`Z=e s' e t e`$,

```math
pZ=p,\qquad qZ=q,\qquad p t Z=q .
                       \tag{3}
```

Indeed, lift a violating substitution to nonempty words,
powering the representative of $`e`$ to exponent $`n!`$ so it acts
idempotently without changing its syntactic value. Use
$`Z=(e s e t e)^{n!}`$, which has the indicated form by absorbing
everything between the initial $`e`$ and final $`e t e`$ into $`s'`$.
Its action is idempotent. From a distinguishing left context
reaching a state $`d`$ take $`p=d Z`$, $`q=p t Z`$. The distinguishing
right context separates these, and (3) holds. Conversely (3)
still holds on replacing $`Z`$ by any positive power. Using an
idempotent power and contexts reaching $`p`$ and distinguishing
$`p,q`$ gives failure of the criterion.

Guess the states at all factor boundaries in the three runs
(3). Each common word is checked by simultaneous reachability
for constantly many transitions, requiring a nonempty path.
For $`e`$ include also the requirement that it fix each guessed
end state of an $`e`$ factor. These extra constraints are
necessary for idempotence and suffice since any word satisfying
them can then be raised to exponent $`n!`$ without changing the
recorded actions. This is another NL test of ordinary failure.

The use of simultaneous runs for idempotent variables is
related to [Fleischer and Jack, Theorem 5.1](../references.md#sources).
Their restricted identities exclude a variable shared inside
and outside an $`\omega`$ power. Here the shared $`t`$ in the
displayed ordinary identity is handled by (3). For order alone
[Henriksson and Kufleitner, Propositions 1, 6 and 7](../references.md#sources)
give a pattern test for $`\mathbf{DA}`$, NL pattern detection
and a general NL hardness result. The path proof above also
handles the directed comparisons of the positive successor
tests.

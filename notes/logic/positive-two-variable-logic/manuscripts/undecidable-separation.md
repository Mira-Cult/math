# Undecidability of positive two-variable separation with successor

[Membership with successor](successor-membership.md) is decidable.
Even for two inputs one can [test separation](bounded-separation.md)
when one language is contained in a bounded expression. We now allow
two arbitrary regular languages. We first use a fixed finite alphabet,
then [reduce to one predicate](#a-reduction-to-one-predicate).
The [consequences](#consequences) include completeness and versions with
one fixed language.

**Theorem.** There is a fixed finite predicate set $`P`$ for which the
following problem is undecidable. Given two regular word languages
$`X,Y`$ over $`2^P`$, does a predicate-positive two-variable sentence
with order, successor and their structural complements contain $`X`$
and avoid $`Y`$?

This is a positivity-sensitive result. Place and Zeitoun prove that
ordinary $`\mathrm{FO}^2(<,+1)`$ separation is decidable (STACS 2015,
[Corollary 5](https://drops.dagstuhl.de/opus/volltexte/2015/4949/pdf/49.pdf#page=7)).
Their theorem allows negated unary predicates, whereas the separators here
do not; the successor complement remains structural in both signatures.

The reduction uses a fixed deterministic universal one-tape machine.
Inputs for it are the varying instance. The two regular languages
will be separable exactly on halting inputs. We use the
[one-sided machine model and simulation theorem](../references.md#sources)
of Barak, Definition 7.1 and Theorems 9.1 and 9.6.

Here is the idea. Successive portions of two words should describe
alternating configurations and machine steps, each step checked by
a finite automaton reading two configurations side by side. At bounded
logical rank we can make independent insertions in the two words,
so a long computation lets us arrange these comparisons without
making the physical words comparable. To rule out spurious comparisons
on a halted run, use a three-phase counter with opposite directions
on the two sides. Any configuration first appearing on both sides of
an overlap would force equality of the two phase increments.
The resulting constraint propagates the known initial configuration
as far as the first halting state.

## The window criterion

Use radius-$`r`$ centered windows $`D_r`$ with padding incomparable to
every real letter, so comparable windows have identical padding
patterns. For any fixed $`r`$ this is a finite ordered alphabet, represented
by the unary predicates for the bits at the offsets and the predicates
for inside and outside. The criterion we use is that there is **no**
separator precisely if for every $`r,m\ge1`$ there are $`x\in X,y\in Y`$
and formal words $`F,G`$ of radius-$`r`$ labels with

```math
D_r(x)\equiv_m F\ \le\ G\equiv_m D_r(y).                     \tag{1}
```

Here $`\equiv_m`$ is ordinary two-variable rank equivalence with order
alone, and $`\le`$ is pointwise inclusion at equal length. Witnesses
transfer every positive test of rank $`m`$ on windows, and every
positive successor test is such a test for some radius and rank.
Conversely a failure of (1) gives a positive order-only separator
of the two unions of ordinary rank classes, by the [order-only
criterion](order.md#membership-and-separation). The
[window translation](successor-membership.md#window-encoding)
supplies the two formula translations. Rank one detects any
individual window in ordinary logic. Formal window words need not
have consistent overlaps.

## Machine and packets

Use a one-sided tape, with a left move at cell zero leaving the
head there. The fixed machine simulates an encoded machine and input
step by step and halts exactly when that machine does. Its transition
function is total outside a designated halting state. To implement
a halt direction, write the indicated symbol and enter the halting
state with no motion. Write configurations as finite strings
through the last nonblank or the head, whichever is farther right.
Mark the head cell with the state. The resulting valid encodings form
a regular language. A packet payload is

```math
c=a^t\,:\,\text{configuration}\,\$ ,
```

using distinct clock, divider and end symbols, $`t\ge 0`$. The partial
deterministic operation $`f`$ takes one machine step and adds two clock
symbols. It is undefined at a halting configuration. The initial
payload $`c_0`$ has clock zero.

The convolutions $`(c,f(c))`$, padded at the right in the shorter
component by a special symbol $`\bot`$, form an effective regular
language. Indeed for the machine step without clocks one checks valid
configurations and guesses one of finitely many rules, checking the
head change, motion, and equality away from the one or two affected
cells in parallel. Missing end cells are read as blanks. The two
canonical tape lengths differ by at most one. The clocks are checked
in parallel to the first divider, followed by the extra two clock
symbols on the second track. A two-symbol delay on the first tape
track then suffices for the same comparison, including the end
symbols. These checks exclude halting sources. Both payloads have
the same clock parity.

A lower packet consists of a header followed by the cells of one
payload. An upper packet consists of a header followed by the columns
of such a convolution, through the longer payload. The source and
target projections are respectively the first and second components.
Each header has a phase in $`\mathbb Z/3\mathbb Z`$. Different occurrences
of a packet in a word may have different phases.

## The two regular languages

Each normal stage has an index in $`\mathbb Z/3\mathbb Z`$ on all
its letters. There are separate lower and upper alphabets. Each
upper stage also carries a constant parity bit on all its letters,
verified against the clocks of every one of its packets. A normal
stage consists of packets with arbitrary ordinary gap letters $`e`$
before, between and after packets. It may also have special gap
letters $`s`$ in those gaps, subject to **at least two packet headers
earlier and at least two later in the same stage** for each $`s`$.
Require at least four packets per stage. In a lower stage the phases
of successive packets increase by one modulo three. In an upper
stage they decrease by one modulo three. The initial phase of each
stage is free.

Write $`A_i`$ for a lower normal stage of index $`i`$ and $`B_j`$ for an
upper one of index $`j`$. For stage subscripts, display ordinary
integers and store only their residues modulo three. Lower words are

```math
A_0\,u_0\,A_1\,u_1\cdots u_{p-2}\,A_{p-1}\,\widehat u_{p-1}\,D_X ,
 \qquad p\ge1 .
```

A switch $`u_i`$ goes to the next normal stage and $`\widehat u_i`$ goes
to the terminal dummy stage $`D_X`$. The latter is a nonempty string
of copies of a new lower dummy letter. In the very first stage all
payloads must equal $`c_0`$. This is a condition just at the start,
not at later returns to residue zero.

Upper words are

```math
D_Y\,v_0\,B_1\,v_1\cdots v_{q-1}\,B_q,\qquad q\ge1 ,
```

where $`D_Y`$ is a nonempty string of copies of a new upper dummy
letter. The $`v_j`$ are upper switches. The two languages are regular.
The only condition varying with the input is the prescribed payload
in the first lower stage.

## Allowed comparisons

The following list gives all possible lower-to-upper comparisons of
letters. To realize the finite bipartite relation by bit sets,
give each lower letter a distinct singleton bit, and each upper letter
the set of its lower neighbors' bits together with its own distinct
private bit. Thus inclusion has precisely the required meaning.

* An upper switch $`v_j`$ matches only a lower special gap $`s`$ in
  index $`j`$. A lower switch $`u_i`$ matches only an upper special
  gap $`s`$ in index $`i+1`$. The same holds for $`\widehat u_i`$, with
  the additional requirement that the upper stage bit be odd.
  Switches never match each other.
* The upper dummy matches all normal lower letters of index zero.
  The lower dummy matches all normal upper letters with odd stage
  bit. These dummy rules do not allow any switch.
* For two normal letters of indices $`i,j`$ require $`j=i`$ or $`j=i+1`$.
  In the first case use the **target** projection of the upper
  stage, and in the second use its **source** projection. Headers
  match headers of equal phase. A lower payload cell matches an
  upper column with the same projected symbol. Lower gaps $`e,s`$
  match upper gaps $`e,s`$ and columns with projection $`\bot`$.
  These cases are exhaustive.

## Halting implies separation

Suppose the run stops after $`H`$ steps, so the actual payloads are
$`c_0,\ldots,c_H`$ and $`f(c_H)`$ is undefined. Choose $`r`$ greater than
every one of their lengths. Choose $`m=10(H+5)`$, and suppose (1) holds.

We will inspect only the first $`H+2`$ switches on each side, or all
switches if there are fewer. Split successively at the first switch
remaining, using the predicate for a switch at the center of a
window. [First-occurrence splitting](separation.md#approximating-ordinary-rank-equivalence)
for a quantifier-free unary test costs
one rank, and a spare rank identifies the cut letter. The successive
stages in the inspected part of each formal row therefore agree with
their physical counterparts through rank at least six. If switches
run out early this fact is detected too. In particular all center
symbols in these formal stages have their prescribed kinds, tags and
constant stage bits. Every formal header letter is an actual window
of a header in this very physical stage. The special-gap condition
still holds, since testing the existence of two earlier and two later
headers at every special gap costs at most three ranks. The first
lower stage still has only initial payloads at its headers.

In the common line the switches encountered must alternate

```math
v_0,\ u_0,\ v_1,\ u_1,\ v_2,\ u_2,\ldots                        \tag{2}
```

with the possibility of a final $`\widehat u_i`$ instead of $`u_i`$.
Indeed a lower switch cannot occur opposite the upper dummy.
After $`v_i`$ the normal indices are $`i,i+1`$, so the next upper switch
would require a lower special gap of the wrong index. After ordinary
$`u_i`$ the indices are both $`i+1`$, so the next lower switch would
require an upper special gap of the wrong index. The lower word
must eventually have a terminal switch, and if fewer than the
inspected number of lower switches exist, its last one is known
to be terminal. Thus a necessary next switch cannot simply be
omitted in this inspected prefix. No comparison allows simultaneous
switches.

Consider an open interval between successive switches in (2) before
the terminal dummy. Call it a normal overlap. It starts when the
younger of its two normal stages begins and ends when the older exits.
It contains at least two headers on each side. At its start a switch
was matched by $`s`$ on the older side, which has at least two headers
left before it exits. Headers in an overlap are synchronized exactly.

On a header window of the lower stage read as color its next $`r`$
payload symbols, stopping at the first end symbol if sooner. On an
upper header window use the corresponding projected payload in this
overlap, with the same stopping rule. These are finite unary
classifications of window labels. At each paired header the colors
agree. Indeed in the two physical windows the respective payloads
start right after the headers and the comparison forces equality
of every cell until the first end symbol or the truncation. In
particular an end symbol appearing within range is simultaneous.
This argument uses only single pairs of windows, never consistency
of successive formal windows.

**Propagation.** Every color in a normal overlap occurred earlier
in the older stage, using on that stage the very same projection
as in this overlap.

To prove it, take the first paired header of that color in the
overlap. If there were no earlier occurrence in the older stage,
it would be the first of its color in each of the two stages.
Split each stage at its first header of the specified color, a
unary test in ordinary logic. The exact phase there and the phases
at the nearest previous and next headers, whenever present in the
stage, agree with the respective physical ones. This follows by
a further first or last header cut in the remaining factors.
At least one adjacent header exists in the overlap, and it is
the corresponding neighbor in both stages by synchronization.
Thus the phases at the selected pair agree, and so do those at
its neighbor, although between the two pairs they change by $`+1`$
on one side and $`-1`$ on the other. This is impossible modulo three
in either direction, proving propagation.

In the overlap after $`v_0`$ all lower headers have payload $`c_0`$.
More generally assume that in the overlap after $`v_i`$ the lower
payloads are all $`c_i`$. Their full end symbols are within radius.
Thus every upper header there comes from a genuine packet with source
$`c_i`$, since the two colors agree. If $`i=H`$ this is impossible.
Otherwise each such packet has target $`c_{i+1}`$ by determinism,
and the upper stage bit is even. Consequently the next lower switch
cannot be terminal.

After that ordinary $`u_i`$, apply propagation with target projection
in the older upper stage $`B_{i+1}`$. Its earlier headers are all in
the preceding overlap, so their target colors are exactly
$`c_{i+1}`$. Thus all lower headers in this overlap have payload
$`c_{i+1}`$. After the next $`v_{i+1}`$ apply propagation in the older
lower stage $`A_{i+1}`$, whose earlier headers are exactly in the
overlap just considered. This supplies the induction hypothesis
at $`i+1`$. All these steps are within the announced inspected prefix,
up to $`v_H`$ and its following lower switch. We obtain the contradiction
at $`i=H`$. Thus (1) fails, as required.

## Nonhalting implies nonseparation

Fix arbitrarily $`r,m\ge1`$ and choose $`N`$ with $`2(N-1)>2r+2`$.
Use $`p=q=N`$ stages on the two sides. In $`A_i`$ use only packets
with payload $`c_i`$, for $`0\le i<N`$. In $`B_j`$, for $`1\le j<N`$,
use the packet with source $`c_{j-1}`$ and target $`c_j`$. For $`B_N`$
use instead the same last machine step with one extra clock symbol
in both $`c_{N-1}`$ and $`c_N`$. This is a genuine transition, and
$`B_N`$ now has odd bit. Payloads are uniform inside each stage,
and the phases still cycle.

We describe actual words with a selected central cut in each normal
stage. Fix $`L>10r+10`$. Isolate every packet and every special gap
letter by at least $`L`$ ordinary gap letters on both sides, including
at stage ends. In each normal stage use many repetitions of a cycle
of three packets following the required phase order, then a special
gap letter, with these spacers throughout. Append one more cycle
of packets without a special gap, so all special gaps have at least
two headers later. Use a cut inside a spacer between two cycles
with at least $`2r`$ ordinary gaps on either side and at least $`m+2`$
complete cycles with special gaps on either side.

For a normal stage let $`\Lambda`$ be the set of all radius-$`r`$
windows of the following patterns with ordinary gap tails indefinitely
in both directions: a single packet of its specified payload in
any of the three phases, a single special gap, or just ordinary gaps.
Include the stage index and the stage bit where applicable. Each
of the two sides of the central cut has, adjacent to the cut, $`m`$
full passes over $`\Lambda`$ in its actual $`D_r`$ word. Indeed interior
complete cycles with half-spacers on each side contain all these
labels, and all windows between those cycles and the cut belong
to the same alphabet. Consequently one may insert at the cut
**any formal sequence** on $`\Lambda`$ preserving ordinary rank
$`m`$, by the [middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence). The cuts for distinct stages
have disjoint witnessing passes, so the insertions preserve rank
$`m`$ in the full words by concatenation.

Write $`A_i^L,A_i^R`$ for the actual words of windows at the stage
positions left and right of its cut, and similarly $`B_j^L,B_j^R`$.
Switches below denote their actual window labels too. Choose the
upper dummy length $`|A_0^L|+2r`$, and the lower dummy length
$`|B_N^R|+2r`$. The lengths of the stage parts do not depend on
these choices.

Make the two formal words by the following alignment in order.

* Pair $`A_0^L`$ with the first $`|A_0^L|`$ upper dummy positions.
* For $`i=0,\ldots,N-1`$ in succession perform both of the following
  alignments.
  1. Opposite a formal insertion at the cut of $`A_i`$, use
     $`B_i^R\,v_i\,B_{i+1}^L`$ in the upper row. At $`i=0`$ use the
     last $`2r`$ upper dummy positions in place of $`B_0^R`$.
  2. Opposite a formal insertion at the cut of $`B_{i+1}`$, use
     $`A_i^R\,u_i\,A_{i+1}^L`$ in the lower row. At $`i=N-1`$ use
     $`\widehat u_{N-1}`$ and the first $`2r`$ lower dummy positions
     in place of $`u_i`$ and $`A_{i+1}^L`$.
* Pair $`B_N^R`$ with the remaining $`|B_N^R|`$ lower dummy positions.

These instructions retain all physical labels in order and add only
insertions at the stated cuts. The first and last alignments compare
correctly by the dummy rules, including equal padding at the ends.
The extra $`2r`$ dummy positions keep these comparisons away from a
switch.

We check that every requested insertion is possible, choosing a
label independently at each position. In an insertion opposite a
switch and its neighboring stage parts, a compared window can meet
at most one switch, packet or special gap, by the spacers. A window
meeting a switch is matched by putting a special gap at the correct
offset in an otherwise ordinary gap window of the inserting stage.
On both sides of the switch the normal indices allow the comparisons,
or the corresponding dummy rule applies. The final lower switch is
matched in the odd stage $`B_N`$. A window with an isolated special gap
or just ordinary gaps can use a window of ordinary gaps, also at the
dummy portions.

For packet windows, project the upper packet to source or target
according to the indices, reading any $`\bot`$ as an ordinary gap.
With the ordinary gap tails this is exactly the single lower packet
pattern of the required phase and payload, except for the source
of $`B_N`$. The phase can always be chosen in the inserting stage.
Thus every upper label meeting the packet admits a lower label from
the inserting alphabet, and every lower label meeting the packet
admits an upper one in the reverse kind of insertion. For the latter
direction, take an occurrence at the corresponding offset in the
projected pattern and use the upper columns at that occurrence.
The exception only changes a run of $`2(N-1)`$ consecutive clock
symbols to one longer by one. The sets of radius-$`r`$ factors of the
two single-packet patterns, with their gap tails, are identical because
no such factor sees both ends of this run, and factors lying inside
it are constant. This gives both required comparisons there as well.

We now have (1) for the arbitrary $`r,m`$, proving nonseparation.
The effective mapping from machine input to the two regular
languages proves the claim. $`\square`$

## A reduction to one predicate

For every finite set of $`d`$ predicates, encode a letter with membership
bits $`b_1,\ldots,b_d`$ by the binary block

```math
1110\,b_1 0\, b_2 0\cdots b_d 0
```

of length $`L=4+2d`$. Extend to words by concatenation, including the
empty word. Regular languages are effectively taken to regular
languages. For every two languages, separation by positive two-variable
logic with order, successor and structural complements is equivalent
before and after this encoding.

In one direction, start with a positive separator before encoding.
Use the window translation to write it as a positive order-only
sentence over some radius of windows. On coded words a block start
is recognized by the positive unary test $`D`$ for three consecutive
ones starting here. There are no other triples of consecutive ones.
The complementary domain of nonstarts on coded words also has a
positive unary test, the disjunction over $`i=1,\ldots,L-1`$ of the
existence of a position $`i`$ steps back satisfying $`D`$. Restrict
existential quantification to starts by conjunction with $`D`$,
and universal quantification by disjoining the nonstart test.
Order comparisons at starts are unchanged. The inside and outside
predicates at window offset $`k`$ are tested at displacement $`kL`$,
and bit $`j`$ there is tested by the corresponding fixed shift to its
block and then to its bit position. Use strong steps for accessing
the bit and the positive structural boundary tests for absence.
All these unary tests use just two variable names by local rebinding.
Thus the translated sentence separates the coded words. Its behavior
on other binary words is immaterial.

Conversely, pull a positive binary separator back to the original
words. Represent each variable by an original word position and an
offset in $`\{0,\ldots,L-1\}`$. Expand each quantification by a
disjunction over the offsets for an existential quantifier and a
conjunction for a universal one, binding the same variable name for
the original position. A bit at a fixed offset becomes a constant
or an original positive predicate. For fixed offsets comparison
is lexicographic, reducing order and equality to structural tests on
original positions or constants. A successor comparison is equality
of original positions for offsets $`i,i+1`$, successor of original
positions for offsets $`L-1,0`$, and false otherwise. Its complement
is expressed by the complementary structural cases. This translation
preserves positivity and the two-variable restriction, also on
empty words. This proves the equivalence.

It follows that undecidability for the two-language separation problem
holds with a single predicate and hence for every fixed nonempty
predicate set. Indeed one can fix all additional bits to zero on both
input languages and replace their tests by false on pullback.

## Consequences

Use finite words, including the empty word, over $`2^P`$, for a fixed
nonempty finite predicate set $`P`$. A separator is a two-variable
sentence with order, successor and the complementary structural
relations, positive in the predicates from $`P`$, true on $`X`$ and false
on $`Y`$. Write $`x\preceq y`$ for letterwise inclusion at equal length.
Here “ordinary” allows both signs of the predicates from $`P`$.

**Corollary.** Existence of a separator is complete for the recursively enumerable languages under computable many-one reductions. This holds even with
a single predicate. Hardness still holds under each of the following
promises, considered separately.

1. $`X,Y`$ are disjoint regular languages, $`X`$ is upward closed and $`Y`$
   is downward closed under $`\preceq`$.
2. $`X,Y`$ are ordinary two-variable languages with order and successor,
   with no pair $`x\in X,y\in Y`$ satisfying $`x\preceq y`$. In fact the
   constructed inputs here are recognizable by finite local conditions
   on endpoints and bounded factors.

No simultaneous assertion of the two promises is needed.

**Proof.** Enumerate the positive sentences. For each, its regular
language is effective by finite-automaton constructions for marked
variables, Boolean operations and projection. Regular inclusion and
disjointness test whether it separates the given inputs, proving
recursive enumerability. The machine reduction takes halting instances
to yes-instances and nonhalting instances to no-instances. Halting is
recursively enumerable complete, since any recursively enumerable
language has a machine halting exactly on its members. The one-predicate
coding preserves the answer. With additional predicates one may set
the extra bits to zero in all input letters and recover separators
by replacing their tests by false.

The machine instances have no comparable pair, even in the nonhalting
case. Indeed if two physical words compare, the first upper switch
$`v_0`$ must occur before the first lower switch. The next switch is
the first lower switch, which may be terminal. The lower $`s`$ opposite
$`v_0`$ guarantees at least two headers between these switches. Each
header there must meet an upper header of the same phase, which is
impossible at consecutive headers since their phases change in
opposite directions modulo three. The binary block coding preserves
and reflects pointwise comparisons. Equal coded lengths force equal
original lengths, and corresponding blocks compare exactly when the
original letters compare.

For the first promise take $`\mathord{\uparrow}X`$ and
$`\mathord{\downarrow}Y`$ of the resulting pair. Both are regular
by guessing a comparable original letter at each position. They are
disjoint by transitivity and absence of a comparable pair. Every
positive sentence is monotone under $`\preceq`$, so it separates these
closures exactly when it separates the two original languages.

For the second promise we give a general transformation of two regular
languages. Add disjoint fresh bit sets $`L,R`$, indexing respectively
the transitions of automata without silent moves recognizing $`X,Y`$.
On the lower side decorate each position by the singleton in $`L`$
for the transition used by a chosen accepting run, and give it no
bits from $`R`$. On the upper side include all of $`L`$ and the singleton
in $`R`$ for the chosen transition of an accepting run. Keep the
original letter on each side. This includes every possible accepting
decoration and retains the empty word exactly on a side accepting it.

The decorated languages are ordinary two-variable languages with
successor. Check the respective transition and letter at each
position, the initial and final states at the ends, and consistency
of states at each pair of neighboring positions. All are local tests.
The absence of comparable pairs persists by projection. Old positive
separators ignore the fresh bits. Conversely let $`\sigma`$ be the
letter map adding all bits of $`L`$ and none of $`R`$. Each $`x\in X`$
has a lower decoration below $`\sigma(x)`$, and each $`y\in Y`$ has an
upper decoration above $`\sigma(y)`$. Thus by monotonicity a positive
separator of the decorated languages restricts along $`\sigma`$ to
one for the original inputs, replacing added predicates by constants.

Apply the binary block coding after this decoration to return to one
predicate. It preserves the separation answer and the absence of
comparable pairs. It also preserves the local input tests just given.
In ordinary logic require the first position of a nonempty word to
start a block. At every occurrence of $`111`$ require a complete valid
block with that start, with the word ending at that block end or a
new $`111`$ starting immediately afterward. The blocks have fixed
length and their format prevents extra occurrences of $`111`$. This
forces exact parsing. The endpoint tests, valid transition tests and
checks between adjacent blocks inspect only bounded offsets at block
starts. All these ordinary tests use only two variables by successive
one-step shifts and local rebinding. Treat emptiness separately.
This proves the second promise and the corollary. $`\square`$

## Fixing either input

Use a fixed universal one-tape machine which on valid encodings
$`\langle M,w\rangle`$ simulates $`M`$ on $`w`$, halting if and only
if the simulated computation halts. The machine alphabet, all stage
types, all allowed comparisons, and the upper automaton are then
independent of the instance. The only varying constraint is that
the first lower stage have its packets equal to the prescribed
initial payload $`c_0`$. The binary coding has fixed block length.
So hardness, also after taking the upward and downward closures,
holds with a single fixed upper input.

The ordinary local variant admits the same refinement. Decorate
using the fixed lower automaton that drops the prescribed-payload
constraint but remembers by a flag whether it is still in the very
first stage. On the decorated lower words impose the extra test that
each header in the flagged stage is followed by the $`|c_0|`$ cells
of $`c_0`$, including its end symbol. This is a finite local condition
of varying radius, expressible by fixed offsets for each instance.
The resulting projections are exactly the original lower languages
and the monotone section argument is unchanged. All transition
decoration bits and the binary code now stay fixed. The ordinary
local upper language stays fixed as well.

One may instead fix the lower input by swapping the two languages
and complementing every letter bit. Negating truth along with
complementing the bits and pushing negations to atoms preserves
positivity and exchanges the roles of the two languages.

## No computable radius bound

Even if a separator exists, no computable function of the input
size bounds the least radius at which order-only positive separation
works on the two window languages. Such a function would decide
separation by the [order-only algorithm](separation.md#decision)
on finitely many effective window images. This also applies with
either fixed side in each promise above. Nor is there a computable
bound on the least separator rank. For given finite signature, two
variables and rank, one can effectively enumerate a finite list
covering all positive formulas up to equivalence. Start with the atoms
and, at each rank, close the atoms and the quantified formulas from
the preceding rank under conjunction and disjunction using disjunctive
normal forms.

For the original pair before binary coding there is a direct lower
bound in terms of running time. If the run halts after $`H\ge4`$ steps,
every radius $`1\le r\le H-3`$ still admits (1) for every $`m`$. Indeed
the nonhalting construction uses only $`N=r+3`$ actual transitions,
and it never needs a successor of $`c_N`$. Thus even the least successful
window radius on these yes-instances is at least $`H-2`$.

## No unary predicate

If $`P`$ is empty, every length has just one word. At any fixed radius $`r`$
all sufficiently long words have the same first and last $`r`$ window
labels and a constant window label between them. The middle-factor
lemma makes all sufficiently long such words equivalent at each fixed
ordinary order-only rank. By the window translation every definable
language is finite or cofinite. Conversely any exact length and its
complement are definable by order alone, using chains and their duals.
Thus the two languages are separable exactly when they are disjoint
and at least one is finite, an effective test for regular inputs.

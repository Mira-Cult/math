# Positive successor separation under both ordinary and monotonicity promises

We treat the separation variant of [positive-fragment membership](../README.md#positive-fragment-membership).
Words are finite, over $`\Sigma=2^P`$ for a finite predicate set $`P`$.
Write $`\preceq`$ for inclusion of letters at each position of words
of equal length. Use order, successor and their structural complements.
Ordinary formulas allow either sign of the unary predicates. Positive
formulas use them only positively. In both cases there are just two
variable names.

**Theorem.** Given automata for two ordinary two-variable languages
$`X,Y`$, with $`X`$ upward closed and $`Y`$ downward closed under $`\preceq`$,
it is decidable whether a positive two-variable sentence holds on
all of $`X`$ and none of $`Y`$. A separator can be constructed when
one exists.

This includes the case of arbitrary regular inputs whose upward
and downward closures, respectively, are ordinary two-variable
languages. The closures are regular by guessing a comparable
original letter at each position, and preserve the question by
monotonicity. An intersection can be rejected immediately.
The [undecidability theorem](undecidable-separation.md#consequences)
applies with either of the two promises separately.

## Idea and proof structure

At a fixed window radius, failure of separation can be witnessed
by comparing two lists of windows. Each list agrees at high ordinary
order-only rank with an actual encoding. The compared lists may
have inconsistent overlaps. In each row one can replace a middle
list freely if enough full passes over the same alphabet occur on
either side. Call those passes its guards. The difficulty in moving
to a larger radius is that a guard of one row may itself have to
compare with the freely replaced portion of the other. These
requirements can propagate through arbitrarily many alternations,
as in the [machine reduction](undecidable-separation.md#nonhalting-implies-nonseparation).

The proof uses three auxiliary arguments.

1. For a bounded number of interacting alphabets, the
   [product lemma](simultaneous-transfer.md#several-simultaneous-comparisons)
   gives simultaneous comparison witnesses at every larger radius.
   It also keeps the local paths needed for prescribed comparisons.
2. In an [alternating chain](simultaneous-flat.md) of arbitrary length,
   monotonicity lets us introduce short switches between two comparable
   trajectories. Ordinary definability then lets us insert a common
   actual path between sufficiently many repetitions of these switches.
   At such a **reset** the two sides of the path can be given independent
   long-window guards. A finite Ramsey argument keeps the components
   between resets bounded.
3. A guard can contain smaller replacements. At an end of a chain
   we pass through a repeated paired segment of lower complexity.
   The [terminal lemma](simultaneous-terminal.md) joins an independently
   solved period of that segment to the required guard of the larger
   chain. The join uses witnesses for short switches in the original
   data. This allows fresh repetitions on leaving the solved periods
   and prevents any loss of the initial window radius with the nesting
   depth.

Below we extract chains and repeated segments from one finite
expression for the fixed-radius witnesses. We prove that the
periodic inputs to the terminal lemma can always be supplied by
induction on the nesting depth of powers in that expression.

## The radius test

Fix $`r,k\ge1`$ so membership of both inputs is tested on $`D_r`$ by
ordinary order-only two-variable sentences of rank at most $`k`$.
Under the promise one may find formulas by enumeration and regular
equality and apply the [window translation](successor-membership.md#window-encoding).
Write $`\Gamma`$ for the alphabet of $`D_r`$ labels, with the bit and
padding tests there. Use the [edge interpretation](simultaneous-flat.md#words-walks-and-comparisons)
and choose a joint finite recognizing monoid on $`\Gamma`$.

Take $`R`$ from the [parameter choice](simultaneous-flat.md#parameters-and-simultaneous-alphabets)
there. In particular the bound on the number of vertices in a chain
component is $`4N+10`$, where $`N`$ is the block size of the
[Ramsey step](simultaneous-flat.md#cutting-a-long-chain).
Let $`L`$ be the bound on the marker neighborhoods and $`B`$ the lower
bound on chunk length. These numbers depend only on the ordinary
data and are chosen before the construction below. A radius-$`R`$
observation means a $`D_R`$ label on a $`\Gamma`$ word.

Apply [order-only positive separation](separation.md#decision) to

```math
D_R(D_r(X)),\qquad D_R(D_r(Y)).
```

These are regular for fixed radii. A separator pulls back by fixed
shifts. Suppose there is none. It suffices to prove that for
**every** $`h,m\ge1`$ there are $`x\in X,y\in Y`$ and two formal
lists $`F,G`$ of radius-$`h`$ observations satisfying

```math
D_h(D_r(x))\equiv_m F\ \preceq\ G\equiv_m D_h(D_r(y)).
          \tag{1}
```

Here $`\equiv_m`$ denotes ordinary order-only two-variable rank
equivalence. Indeed, any positive successor test is a positive
order-only test at some radius by the window translation, and can
use the underlying letters at the centers of the $`\Gamma`$ labels.
Formula (1) transfers such a test from $`x`$ to $`y`$. By projection
we may assume $`h\ge L+r+1`$.

We first choose the finite expression, independently of $`h,m`$.
For a fixed target $`h,m`$ we can use larger target radii recursively
at smaller depths, with $`m`$ unchanged. Repetition counts in the
expression may then be taken arbitrarily large. Neither these
counts nor the recursive targets enter the radius test.

## A finite expression of powers

Use the [synchronized graph](separation.md#one-finite-graph-for-all-thresholds)
of the order-only algorithm on the two observation languages.
Each row emits an actual observation path and a formal word.
The two formal words are read in lockstep, comparing their letters
pointwise. The graph path, including silent steps, gives a common
linear order of events.

A **frame** on one row is an invocation of the second alternative
of the [rank relation](separation.md#approximating-ordinary-rank-equivalence)
on an alphabet $`T`$. It comprises a left guard, a free pair of words
on $`T`$ called the hole, and a right guard. Each guard has its own
counter, ticked once per full pass and checked against a threshold
$`q`$ on finishing the guard. Each pass lists all the members of $`T`$
by actual and formal copies, with intervening recursive subfactors.
A descendant frame lies in one pass. No descendant lies in a hole.
All letters of a frame on either path belong to its $`T`$. Only
holes can emit on one row without copying the actual observation to
its formal word. The first alternative of the rank relation may be
used freely. We retain the finite stack information in the control,
including entry and exit of frames, possible because of strict
subalphabet recursion.

There is a fixed finite expression of graph walks using concatenation
and positive powers of returning walks which gives a successful path
for every $`q`$ by setting all exponents to $`q`$. Indeed take a successful
path at the fixed threshold of the [simultaneous pumping lemma](separation.md#pumping-all-checks-at-once)
and use its decomposition tree. The repeated blocks chosen in that
proof depend only on the original path and the fixed head tests.
Only the numbers of repetitions depend on $`q`$. Each power returns
to the same graph vertex, including active flags and stack information.
This remains true if one subsequently instantiates separate powers
by different positive counts. The physical input checks and all
comparisons remain valid. We only use the numerical checks to find
the repeated portions that will supply guards.

### Choosing a place in each guard

A power is eligible for a guard invocation if it is inside the
invocation, its body ticks that guard's counter, and the body contains
neither a start nor a finish of that counter. Every guard has an
eligible power in all sufficiently large equal-$`q`$ unrollings.
Indeed, let $`f`$ be the number of leaves of the finite expression
and $`d`$ its power depth. In the interval between a counter start
and its matching finish, any power having a separator of that counter
in every copy contributes parts of at most two copies. Any intersected
power with no separator is wholly included. Unless eligible, it
contributes no ticks. Recursing on the at most two partial copies
at each step gives at most $`2^d f`$ ticks in the absence of an
eligible power, impossible for $`q>2^d f`$.

We use a convenient notation for unrolling a power. Display its
copies in the order $`\omega+\omega^*`$, a sequence numbered from
the beginning and a reverse sequence numbered from the end, with
a **gap** between the two sequences. This describes a place for
inserting many whole copies in a finite path. The following local
rules specify its meaning. In particular we will not split a frame
merely because it happened to straddle a numerical midpoint.

* At the boundary of consecutive copies the same active flags
  recur. If the body has a separator for a given counter, an
  invocation in the repeating interior meets at most two consecutive
  copies. Otherwise an invocation can persist unchanged through
  the whole power. The same dichotomy applies to a frame, by its
  entry and exit events.
* For each guard choose the first of the outermost eligible powers,
  meaning those contained in no other eligible power for this guard.
  Mark its gap. To find the choice in an invocation, descend past
  a power containing separators only through the at most two
  relevant partial copies. A whole productive power is used
  without consulting its children, and a whole separator-free
  power without a tick cannot help. This is a finite search.

* A fixed invocation specified by finitely many indices from the
  two ends occurs in every sufficiently long equal unrolling, so
  the preceding existence argument applies. Decisions for recurring
  invocations internal to one or two successive copies repeat
  identically away from the ends. A guard persisting through a
  power has no chosen gap strictly inside that power. If it ticks
  there, the whole power is eligible.
* At most one guard per row can choose a given gap. An ancestor
  guard cannot complete a pass inside an unbroken descendant
  invocation. Conversely no descendant frame persists through
  a power in which the ancestor ticks. In particular a descendant
  confined to one pass cannot straddle the ancestor's chosen
  gap. Such descendants recur in the copies on either side.

The actual and formal alphabets on a selecting row in one full
period at its chosen gap are both exactly $`T`$. Indeed all its
letters are in $`T`$, and between consecutive ticks there is a full
pass even if the pass crosses a copy boundary. The actual observation
path over the period is closed. Thus $`T`$ is strongly connected
in its overlap graph and all its observations are nonpadded, by
repetition in a valid actual encoding.

## Obtaining the alternating chains

Associate to each frame the interval between its two marked gaps.
All of its actual and formal observations there belong to its
alphabet. On one row these intervals are nested or disjoint.
A descendant frame in an ancestor pass lies wholly between the
ancestor's two chosen gaps or wholly outside that interval, by
the preceding rules. Keep the outermost intervals on each row.
These are disjoint. Every hole on that row lies inside a retained
interval, and elsewhere that row copies literally.

When two endpoints use the same gap, order the guard sites there
as follows.

* An ending precedes a beginning.
* Of two beginnings put the interval ending earlier first. Of two
  ends put the interval beginning earlier first.
* For identical endpoint pairs choose the same arbitrary order
  at both ends.

These orders use well-separated parts of a long repetition. Both
selecting rows have whole passes throughout this period and their
alphabets cover one another. In particular if both intervals begin
there, the later guard can be exposed against the first suspension.
The reverse applies at two ends.

If an entire interval is strictly inside an opposite interval,
discard the inner one and expose its actual path against the
surrounding suspension. Every letter of the inner alphabet occurs
in its formal passes within the outer interval, so compares to
some member of the outer alphabet. This covers all the actual
observations in the discarded interval, including any smaller
frames it subsumed. Its container cannot itself be discarded,
by disjointness on the opposite row. A discarded interval contains
no surviving endpoint.

Thus when neither row is suspended, both move literally. When just
one is suspended, all actual observations on the other row compare
with some members of the suspension alphabet. This follows from
the original comparisons at copied positions and the preceding
argument for discarded intervals. When both rows are suspended we
can omit the formal portions altogether, keeping the two actual
paths separately. The new formal lists are allowed to have lengths
different from the old ones.

In a finite list of remaining intervals, each connected component
of intersections is an alternating chain. No interval contains
another and same-row intervals are disjoint. Hence every intersection
is a strict crossing. At such a crossing the earlier interval's
right guard lies inside the later suspension, and the later one's
left guard lies inside the earlier suspension. Whole formal passes
are available there, so the two alphabets cover one another in both
directions. Every interval has at most one neighbor at each end.

This gives the [middle columns of the finite certificate](simultaneous-flat.md#a-finite-certificate).
For example, while interval $`i`$ is suspended, the moving path
includes the exposed right guard of $`i-1`$ and the exposed left
guard of $`i+1`$ when present. Between $`i`$ and $`i+1`$ omit the part
with both suspensions active. There is no need for the two physical
paths to have matching lengths there. At each free endpoint of a
chain we will use a terminal operation, as follows.

## Repetitions near the endpoints

We describe the induction on powers before giving the details of
joining the pieces. Near a gap the **persistent** frames occupy
the entire repeating portion of that power. All other frames,
sufficiently far from the ends, recur within at most two successive
copies. Consider separately each side of the gap, which we call a
tail of copies.

1. Suppose an interval of a persistent frame suspends a row on this
   tail. All its local descendants on that side are already included.
   On the opposite row a recurring local interval is either inside
   the suspension, hence can be exposed in full, or is on a row
   which is also suspended. Thus only original repetitions are
   needed here. In particular at an internal crossing we can take
   arbitrarily many complete actual passes for the selected guard
   against the opposite suspension.
2. Suppose neither row is so suspended. The recurring local frames
   are exactly the repeated invocations of the body read circularly.
   A guard of an outside frame may be open. Its ticks are ignored
   in this circular problem. An original hole cannot stay open
   through a whole period, since it would give a persistent
   suspension. The actual and formal observation alphabets agree
   separately on each row of this period. Indeed copied letters
   agree, and any noncopied letter in a hole also occurs in that
   frame's full passes, within the repeating layout. This includes
   invocations straddling two copies. At a selecting gap both
   output alphabets are nonempty and cover one another by the
   formal comparison. The actual observation paths are closed
   by the returning graph walk.

An exposed end of a chain with a tail of the second kind uses
the repeated paired body of that tail. Solve it as a circular problem
at smaller depth and apply the [terminal lemma](simultaneous-terminal.md#periodic-input-to-the-step)
in the direction of the suspension. On the selecting row the
observation alphabet is exactly its $`T`$. If both requests begin
in the same direction, this handles the first one. Place the second
guard farther inward against the newly suspended row. This realizes
the crossing in the chosen order.

There is a further case at an ending and a beginning using the
same gap. **Both original tails can have a persistent suspension.**
Insert an extra middle stretch of complete paired periods between
the ordered requests. Both persistent invocations are in productive
guards throughout the body. Neither is in an original hole, and
an enclosing persistent interval cannot already suspend either
row, since the endpoints were retained as outermost. Treat both
guard layers as passive in that stretch. The circular problem of
case 2 applies to its recurring frames. Use the two mirrored
terminal operations outward from a common stretch of untouched
solved periods.

### Finite meaning of the layout

A power not used by a surviving endpoint can be reduced to finitely
many copies. The persistent suspensions do not change across its gap.
Keep at least four boundary copies on each side and all finitely
specified contacts. No persisting invocation has a chosen guard
strictly inside this power. An invocation in the interior either
persists or uses the local rule in one or two successive copies.
The same rule therefore applies at any newly adjacent pair of
complete copies. If there is a persistent suspension we use raw
motions there as in case 1. Otherwise retain finitely many whole
repetitions for local processing.

At a selected gap we also keep finite outer portions of the
repetition on either side, called **shoulders**. Where the tail is
free of persistent suspensions, the shoulder extends into the
repeated part up to a suitable common cut of the circular solution,
as specified below. The retained copies are processed with their
neighbors. In particular a local frame extending into the body
from outside a power retains its own chosen sites.

This is a finite recursion on the expression. At each power the
retained boundary copies and the body used for a circular problem
have strictly smaller power depth. Inside a repeated body the active
invocations are the local ones. Any persistent layers have already
been dealt with. All relevant contacts between successive copies
are retained. The two-tail notation amounts to choosing finite
indices from either end, then filling the middle with as many
copies as needed for the chosen operations. In particular no
numerical midpoint is required to be a valid cut in two unfinished
frames. The number of copies of an unused power or of a retained
subpower does not affect the observation alphabets of its complete
body. The original path still connects the required graph vertices.

## The circular induction

For a repeating body with both rows free of persistent suspensions
we must construct the [periodic input](simultaneous-terminal.md#periodic-input-to-the-step)
of the terminal lemma. Write $`T,U`$ for its two original observation
alphabets, $`A,B_0`$ for their projected edge sets. Fix a target
radius $`H\ge L+r+1`$ and rank $`m`$. Read the body on a periodic
unrolling, allowing a whole group of turns to become one period
of the solution. There is no need for one turn on either actual
path to have the same length as its new formal counterpart.

The assertions to be maintained are the following.

* The formal periods compare at radius $`H`$ and come from the
  actual periods by the indicated rank-$`m`$ changes between full
  passes. There is a paired common cut outside those changes and
  their formal guards.
* The ordinary operations preserving actual membership have their
  full witnesses. On each actual row separately they can be stopped
  at an unchanged vertex and phase of the original periodic path.

* Each original edge of $`A`$ or $`B_0`$ has a sample with comparing
  actual $`H`$ observations and a comparing original $`R`$ pair in
  $`T,U`$ agreeing on the central $`L`$ neighborhood. Any new edge
  outside $`A\cup B_0`$ is from paired short interfaces present
  on both actual rows with original twin-cut witnesses.

The induction is on the depth of the repeating body. We first fix
how to cut the periodic comparison, and then verify the physical
realization and the last two assertions. At depth zero no local
frame can have its required unbounded counts. More generally there
are three cases.

**Literal period.** With no local intervals, both rows move literally
throughout and compare on the whole period. Repetition already gives
the required solution. Use enough turns to leave arbitrarily long
matching material at the common cut. The original comparing trajectories
provide the samples.

**A terminal in the period.** If a terminal site occurs in the
circular layout, use the common cut of the untouched smaller-depth
solution on its outward side, before its altered portions.
Retain enough such copies about the cut to leave all new formal
guard regions clear of it. When the terminal is shared by opposed
requests use the untouched central periods between the operations.
The smaller-depth solution exists by induction. This also deals
with recurring local intervals on the free side of that terminal.
The terminal operation needs the $`\Lambda`$ of the adjacent chain
only after the common cut has been chosen.

**A cycle of crossings.** Otherwise, if there are remaining intervals,
they form a repeated chain of mutual crossings. On unrolling the circle
on a line, an endpoint not covered by an opposite interval would
give a terminal. An ending and a beginning at the same gap would
give two opposed requests and again a terminal. Thus every site is
internal, and its repeating portion uses only raw motions as in
case 1 of the endpoint analysis. The pattern is finite in one turn
after the reductions of unselected powers. This reasoning includes
two intervals meeting twice on the circle. They alternate on its
unrolling.

In this last case partition the links into consecutive blocks of
length $`N`$, using a period which is a common multiple of the previous
number of links and $`N`$. Use the same color choices at corresponding
links of the old period and the same Ramsey choices at corresponding
blocks of the longer period. There is a reset strictly inside each
block. A common cut is available in the interior of one
[reset path](simultaneous-flat.md#a-reset), between its two $`\Lambda`$
guards. Fix a vertex in $`K_e`$ and a closed walk through the vertex.
Prescribe arbitrarily long repetitions of that walk on either
side of the cut. The tours prescribed by the two $`\Lambda`$ alphabets
on opposite sides can be connected to the fixed part independently
by walks in $`K_e`$. In particular no transfer or formal guard
condition passes through this cut.

## Joining a period to a finite piece

On the outward side of a selected gap keep the shoulder of the
body unrolled repeatedly. Its local intervals are processed
together with the rest of the surrounding layout. Sufficiently
far into this shoulder they are exactly the periodic ones, since
any nonpersistent invocation crosses at most one copy boundary.
End the shoulder at the chosen common cut in that repeated part.
Continue with the solved periods beyond it. The three types of
common cut have the following joining rules.

* At a literal cut leave long alignments of untouched copies on
  both sides. Synchronized pumping on the literal part of the
  shoulder may stop there. Pointwise comparison of the actual
  paths holds through these copies and hence for every observation
  seeing the cut.
* At a terminal cut make the connection in identical untouched
  smaller-depth solutions on both sides. Request the larger of
  the radii needed in these solutions, projecting to the smaller
  one when required. Projection preserves the formal changes since
  it sends full passes to full passes. The terminal lemma uses
  just the two supports of the common periodic solution for its
  outer alterations. The inward transfer conditions are handled by
  fresh pumping of the original paths. The joining rule recurses
  at smaller depth for reaching the common cut of this solution.

* At a prescribed reset keep at least two complete $`N`$-link
  blocks of periodic crossings on either side, with the same block
  placement and choices as in the circular solution. In particular
  the full block certifying the reset is present in the combined
  actual paths. Its ordinary $`k`$-pass argument uses only the edge
  sets between the marked cuts. The pumpings and guard insertions
  preserve those sets. The entry and exit marker pairs are at
  opposite ends of the same reset and can use different target
  radii. At the joint cut keep the same prescribed walk with
  buffers longer on either side than twice the larger target radius
  plus $`2r`$. The ordinary replacement uses the full unsplit block.
  The formal changes need no guard through this cut. Divide the
  remaining crossing chains independently into $`N`$-link blocks.
  Even allowing a short block at each end of such a chain next
  to the fixed blocks, a component has size at most $`4N+10`$.

The rules can be used from the right as well. On the inward side
of a terminal there is an enclosing suspension and one does not
have to join two circular comparisons. After the last switch in the
terminal lemma the two physical paths independently continue in
their original periods with the specified pumping. The formal
comparison exposes only the moving row against the suspension.
Retain many complete original periods there before leaving the site.
This includes the case of a further request in the same direction.

### Order of choices

To see that the construction has no circular parameter dependence,
first choose the endpoint layout, the common sections for the joins
and the blocks witnessing the mandatory resets. A common section
in a smaller-depth solution is chosen by the same rule there.
Its identity is either a literal portion, another smaller-depth
common section, or a prescribed reset with the indicated short
edge data. The choices do not require any target $`\Lambda`$.

Choose larger target radii for all smaller-depth calls with the
margins of the terminal lemma. Where the same solution is used in
a join take a common larger radius for it. Only a finite depth
and finitely many target requests at each retained piece enter
these choices. Identical turns can be used for any number of
repetitions. Take sufficiently many copies at the selected sites
for the shoulders, untouched groups and other operations. The
ordinary graph vertices on either side of the powers and the
alphabets of complete turns are unchanged. Unrollings at separate
sites need not have the same length.

The remaining open chains are finite. Apply the block rule to them,
then the product construction to the bounded components and the
terminal operations to their ends. Inside a reset the connecting
walk in $`K_e`$ can be lengthened freely. Inside an untouched periodic
portion the number of complete copies at a common cut can be
increased freely. Neither requires the $`\Lambda`$ alphabets on the
two sides to agree. Thus the choice of counts needed for any given
guards can always be realized. The only recursively increased window
radii are the auxiliary targets. The original observations at radius
$`R`$ have not been shortened along this recursion.

## Actual paths and formal changes

We give the realization details common to the circular step and the
finite linear layout.

At each site we can reserve arbitrarily many complete passes of its
own $`T`$. Keep the spare portions of the bands from the
[alternating chain proof](simultaneous-flat.md#positions-to-protect)
and arbitrarily many further passes as needed. At an internal crossing
the whole exposed site lies in the opposite suspension. If two sites
came from the same repeated body, use successive well-separated
stretches as specified in the endpoint order. The actual part of
a suspension and the exposed portion opposite it can both be taken
longer than the threshold $`g`$ used for the chain. Indeed each
internal exposed site gives arbitrarily many complete passes.
At the ends the terminal construction gives arbitrarily many
original periods on the inward side.

Apply the alternating chain proof on its middle columns, including
the simultaneous pumping, activation at nonreset links, full lists
and reset paths. Each $`H_i`$ uses only its own $`T_i`$. The exposed
$`E_i`$ observations have the required comparisons with $`T_i`$ by
the interval argument. Use the [terminal operation](simultaneous-terminal.md#order-of-the-operations)
for the free guards, in place of the literal end columns. It gives
the required $`\Lambda_i`$ passes on its inward side and the actual
comparisons for the outward transition. Leave whole original
periods between its ordinary alterations and the first interior
link. There is no use inside a circular solution of the separate
construction for literal end columns of the finite certificate.

Here are the synchronization details at the boundaries of these
instructions.

* A portion moving against one suspension uses the single comparison
  requirement per adjacent pair of chunks in the chain proof,
  together with any requirements in its own $`T`$ portions. These
  remain the requirements through the original periods at the
  inward side of a terminal. Its switch is within a prescribed
  marker pair buffered by the long repetitions on both sides.
  It uses no more records than a reset.
* In a literal portion the two paths can be pumped at common cuts
  or kept entirely unchanged. A connection at the outward side of a
  terminal uses the long untouched matching portion or the smaller-depth
  joining rule. Whole bands and extra copies can be left between
  the points requiring synchronization. Thus there is no demand to
  synchronize a chunk with two different physical portions. At a
  reset the two prescribed marker pairs are distinct and the
  intervening actual path can be replaced.
* At a word end the literal portion is allowed to retain its
  padding unchanged. All repeated sites are nonpadded, as are the
  comparing observations on one-sided exposures. If the entire
  linear layout has no frame, the original actual paths compare
  pointwise already.

For membership, first use the original graph paths with their
recognition checks. Each repetition introduced for the observations
preserves the monoid product of the corresponding physical chunk.
Isolated changes move letters only in their allowed direction.
Every ordinary replacement has its full $`k`$-pass witnesses. At
a crossing these use the entire Ramsey block, disjoint from the
alterations in terminal regions. Within a terminal, first make the
smaller-period ordinary changes up to the independent stops, then
the alterations and the ordinary replacement on the common path
as proved there.

For the formal comparison, use the actual observations on exposed
portions and the individual comparisons from the $`\Lambda_i`$
on suspended portions. Apply the [formal changes of the chain](simultaneous-flat.md#the-formal-comparison).
At terminals use the formal changes of the terminal lemma. An
enclosing replacement on guards supplied by untouched copies
of a smaller-period solution is made first, then the changes
in the retained copies. The earlier changes do not reach inside
the guard regions used later. On a single row the changes along
an alternating chain have disjoint guard regions. Thus the
[middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence)
give the required rank equivalences.

## Stopping on each actual row

For the circular induction there remain the stopping and sample
conditions. The common cut for the formal comparison was chosen
above. To stop the ordinary operations independently use cuts
corresponding to the original phase of the repeated graph walk
on each row. A preserved radius-$`r`$ vertex at that phase allows
continuation in the original path. The cut must be off all ordinary
operations and their $`k`$-pass witnesses on that row.

* In a literal period take any unchanged cut.
* When there is a terminal, use spare original periods on its
  inward side, after the last group of ordinary alterations or,
  for the reversed orientation, before the first. There are
  arbitrarily many copies on both actual rows there before the
  next site. They are outside the reset witnessing blocks, which
  involve only internal links. Use an unchanged chunk boundary
  on each row.

* When the whole circle is an alternating chain, use a spare
  link at the end of a block, outside the Ramsey-selected
  intervals on either side. Only the middle $`N-4`$ links of each
  block were used in the Ramsey choice. The local alterations
  and guard insertions on the spare link are confined to the
  interiors of the separate bands. Keep whole unused chunks
  for stopping cuts.

Use the same sufficiently long original repeated expression up to
the later of the two actual stops. After passing the last paired
common cut used for ordinary copies, the intervening suspension
in the terminal lemma allows different lengths to the two stops.
Never truncate an ordinary proof at a formal common cut. In
particular a reset through that cut continues to use its full
witnessing block.

## Preserving the samples

Consider the original projected supports $`A,B_0`$ of the circular
problem. Any additional edge outside $`A\cup B_0`$ came from a mixed
interface or the use of such interfaces in a common path.
Indeed the product insertions stay inside the original edge
alphabets, and concatenating walks at an equal radius-$`r`$ vertex
needs no new edge.

At a crossing all interfaces come from comparable original pairs
at twin cuts. The excursions at an activated link put the entire
interfaces on both actual rows. At a reset the common path visits
each entire interface in both directions of switching. At a terminal
the smaller-depth witnesses are also original witnesses for the
present period, since the whole body used there occurs on the original
unfolding. The [two preparations](simultaneous-terminal.md#two-preparations-of-the-same-ordinary-alphabet)
preserve those interface types and give the same property for all
new ones. In particular the witness neighborhood stays at the
original radius at every level.

For each original projected edge on its own row we need a comparing
pair of **actual** $`H`$ observations with unchanged central $`L`$
neighborhoods of an originally comparing pair at radius $`R`$.
The two centers may occur at different phases. We detail the
choices, which are made before the corresponding pumping.

1. Inside a repeated body used for a terminal, untouched solved
   copies give a sample for each of its original projected edges.
   This is the smaller-depth assertion, projected to $`H`$ if
   necessary. Retain enough copies for the whole neighborhood.
2. A position inside a suspended interval has an original observation
   in that interval's $`T`$. Use its occurrence in a full guard pass.
   A terminal guard is covered by the first case. At an internal
   crossing choose an untouched part of the exposed band. Even at a
   reset one can use spare passes in the portion retained before
   entry on one row or after exit on the other. Leave complete
   chunks and spare passes between the sample and every edit.
3. Other original positions are exposed. A position at a changed
   site can be replaced by another occurrence in its unchanged
   passes. If a position away from the repeated bands is the
   only occurrence, keep that position itself. All changes
   inside the bands can be separated from their ends by
   arbitrarily many complete copies or passes.

At a literal position the original comparing trajectories supply the
sample by using common cuts away from its central neighborhood.
When the position moves against a suspended row, prescribe the
two chunks of length $`B`$ on either side of its center as for an
activation. For their comparison use the lift of the observation
**at that exact center**. Pump at their far ends. The two expanded
chunks then cover the whole radius-$`H`$ observation. The lift from
the product occurs physically in the full $`\Lambda`$ passes of
the suspended row. Its center and the moving one have the required
paired central neighborhoods.

For the spacing, group more turns into a single period if needed.
There are at most $`2|\Gamma|`$ sample requests. Place at most one new
marker per turn and keep spare turns between markers. This preserves
the same Ramsey block placements and the same protected common cuts.
A marker needed near a fixed boundary deep in a repeated site has
another occurrence far from it. A position outside all such sites
is separated from their interior cuts by the spare copies. Thus
the two prescribed chunks do not conflict with the fixed cuts.
The choices can differ from turn to turn while the combined longer
period repeats exactly. The unchanged common neighborhoods for
joining are retained. This proves the sample assertion.

The periodic solution with all the stated properties is now
established by induction. The free endpoints of the finite linear
layout therefore have the required terminal operations. The actual
paths and formal changes constructed above give (1) at every target
radius and rank. This proves the theorem. A positive answer yields
an order-only separator at the test radius, for instance by
enumeration and regular containment tests, and then a successor
separator by fixed shifts. $`\square`$

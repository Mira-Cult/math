# Successor separation with an ordinary monotone language on one side

We strengthen the [separation theorem](simultaneous.md) for
[positive-fragment membership](../README.md#positive-fragment-membership). Use finite words over
$`\Sigma=2^P`$ for a finite predicate set $`P`$, two variables, order,
successor and their structural complements. Positive formulas use
unary predicates only positively. Ordinary formulas allow both
signs. Write $`\preceq`$ for pointwise inclusion at equal length.

**Theorem.** Given regular languages $`X,Y`$, one can decide whether
there is a positive sentence true on $`X`$ and false on $`Y`$, and
construct one when it exists, under either of the following promises.

* $`X`$ is ordinary and upward closed.
* $`Y`$ is ordinary and downward closed.

Consequently it suffices that at least one of $`\uparrow X`$ and
$`\downarrow Y`$ is ordinary. These are effective regular languages,
ordinary definability is decidable by the
[ordinary membership test](successor-membership.md#window-encoding), and the
replacement preserves the question by monotonicity.

We prove the first case. Interchanging the inputs and complementing
every bit gives the second case, since simultaneous negation of truth
and complementation of all predicate bits preserves positivity after
pushing negations down to the atoms.

## Why the proof needs new cuts

The [two-sided proof](simultaneous.md#idea-and-proof-structure)
uses alternating intervals of suspension. On a suspended row we
may change a formal list of observations between two groups of full
passes over its alphabet. At large observation radii, the alphabets
for consecutive suspensions must provide comparisons for one another.
To limit how many alphabets must be chosen simultaneously, the
two-sided proof replaces parts of both actual paths by a common walk.

Here we keep a run of the given upper automaton throughout. We can
repeat loops on that run and insert other loops respecting the run
states. Replacing an arbitrary portion of the upper path by a
lower path could destroy acceptance. Three changes account for
this restriction.

1. Treat the two guards of an upper suspension as separate paths
   carrying run states. Require equality of their projected lists
   of possible observations, with the states omitted. This lets us
   insert all required observations on both sides by genuine loops.
2. Split selected upper suspensions into two short suspensions.
   Between them the lower path follows the upper one. This requires
   an ordinary membership argument on the lower row alone and
   removes the equality constraint between the two guards.
3. At either free end of a chain arrange for the first suspension
   seen from outside to be on the upper row. Thus the same choice
   of which path follows which works at the ends as well.

We use the [finite expression](simultaneous.md#a-finite-expression-of-powers),
[interval layout](simultaneous.md#obtaining-the-alternating-chains)
and [induction on repeated bodies](simultaneous.md#the-circular-induction)
from the two-sided proof. We give the changes to the construction
and verify the induction with the modified assertions.

## The test and the repeated sites

Use the [walk notation](simultaneous-flat.md#words-walks-and-comparisons).
Fix $`r,k\ge1`$ for the ordinary definition of $`X`$ on the window
alphabet $`\Gamma`$ of $`D_r`$, and a finite recognizing morphism
$`\mu:\Gamma^*\to M`$ for $`X`$ on valid encodings. Choose a
deterministic finite automaton with state set $`Q`$ testing $`Y`$ on
the same encodings, for example by reading the center bits.
A nonpadded edge of $`\Gamma`$ goes between vertices of
$`\mathcal V=\Sigma^{2r}`$. On the upper row we can decorate it
with the states of the run before and after the edge. This gives
an edge on $`\mathcal V\times Q`$. All comparisons and all logical
tests on observations ignore the states.

Take the radius $`R`$ specified [below](#bounds-and-products), before
any choice of target radius or rank. Test [positive order-only
separation](separation.md#decision) of

```math
D_R(D_r(X)),\qquad D_R(D_r(Y)).
```

A separator is effective, for example by enumeration and regular
containment tests, and pulls back by fixed shifts. On failure we construct
for every $`h,m\ge1`$ witnesses

```math
D_h(D_r(x))\equiv_m F\ \preceq\ G\equiv_m D_h(D_r(y)),
 \qquad x\in X,\quad y\in Y ,
```

where $`\equiv_m`$ is ordinary order-only two-variable rank equivalence.
As in the [radius test](simultaneous.md#the-radius-test) this proves
nonseparability, and we can assume $`h\ge L+r+1`$ by projection.
Here $`L`$ is the twin-cut bound of the
[short switch construction](simultaneous-flat.md#making-short-transitions-available).

Include the run state in the graph of the finite expression, updating
it on the center edge of each actual upper observation. The graph
construction and pumping use only regularity. Every returning power
therefore also returns to the same run state.

Keep the outermost suspension intervals, order shared sites, and
expose strictly contained opposite intervals as in the interval
layout. At a chosen site the selecting row has a complete pass over
its nonpadded radius-$`R`$ observation alphabet $`T_i`$ in each repeated
turn, read circularly. We write $`A_i`$ for the set of center edges
of $`T_i`$. All observations in the interval belong to $`T_i`$, and
the actual observations exposed against it have comparisons from
$`T_i`$. Neighboring alphabets cover one another in both directions.

Use the [analysis of endpoints](simultaneous.md#repetitions-near-the-endpoints).
In particular, a free end uses a repeated paired body to be solved
at smaller depth. Its two original observation alphabets cover one
another, and its actual paths are closed, on the upper row also in
the run state. A common gap used for an ending and a beginning has
an extra middle stretch of this kind with both productive guard
layers passive. These conclusions use the observation paths,
formal comparison and counters only.

### Adding an upper interval at a free end

When the first request seen from outside is an upper one, leave
the order unchanged. Suppose it is a lower request. Write $`T,U`$
for the lower and upper observation alphabets of the repeated body
there. The requested lower alphabet is $`T`$. Add a short upper
suspension with alphabet $`U`$, crossing the beginning of the lower
suspension. In order from the outside use the following events.

1. Supply a free upper guard and start the added upper suspension.
2. Expose the lower guard against this suspension, then start the
   lower suspension.
3. End the added upper suspension and expose its other guard
   against the lower suspension.

Continue with the original requests. In particular a second beginning
in the same direction has its own upper guard beyond these events.
Use disjoint stretches of as many complete original turns as needed,
with the construction read from the other end for an ending. Every
actual observation of the added interval and its guards belongs to
$`U`$, and the exposed lower observations compare with $`U`$ since
they belong to $`T`$. This addition requires no extra frame in the
initial graph. It specifies another possible formal change between
full passes in the new comparison.

Thus both ends of every open chain are upper intervals. The chain
can be a single upper interval. A circular chain with every site
covered by a crossing is unchanged.

### Two versions of the upper alphabet

Write $`H_i`$ for the physical part of suspension $`i`$, with the
reserved bands $`I_i,J_i`$ just before and just after it. Write $`E_i`$
for the portion moving against it. Use the
[column convention](simultaneous-flat.md#a-finite-certificate),
with free ends supplied by the repeated bodies. All bands can
have arbitrarily many passes. An interior upper interval $`j`$ has
the following arrangement, where $`i`$ and $`\ell`$ are its lower
neighbors and $`Z`$ can be empty.

```math
\begin{array}{c|c|c|c}
 &i&j&\ell\\ \hline
 X&H_i&E_j=J_i\,Z\,I_\ell&H_\ell\\
 Y&E_i=\cdots I_j&H_j&E_\ell=J_j\cdots
\end{array}
```


For each upper $`j`$ take the original repeated turns supplying
$`I_j`$ and $`J_j`$ separately. Read each with its returning run on a
two-sided repetition. Let $`T_j^-,T_j^+`$ be the sets of **decorated**
length-$`(2R+1)`$ walks there, respectively. Both are strongly
connected in the overlap graph. Their projections onto undecorated
walks are both exactly $`T_j`$, by the full passes. This includes the
two ends of an added upper interval. Place the bands deep enough
in these repetitions to realize the indicated decorated observations
at every center. Leave as many additional copies as needed on both
sides. Only undecorated membership in $`T_j`$ is asserted in the
intervening $`H_j`$.

The powers within a turn here have some finite unrolling, identical
for copies of this turn. At any join requiring the same original
phase we use the same unrolling. The bounds defining the test radius below
are independent of the length of a turn, the period of the run and
the sizes of the observation alphabets.

## Selecting upper intervals for a reset

For every link use the comparing pairs and twin cuts of the
[short switch construction](simultaneous-flat.md#making-short-transitions-available).
Their center edges cover the two incident edge sets. Let $`K_e`$ be
the union of these sets and the two directions of all the resulting
interfaces. Activate the link **on the lower band only**, by the
three isolated excursions for each pair. Use its outer half, farther
from its own $`H`$. Thus the lower band contains the full $`K_e`$,
including each entire mixed interface in both directions of switching.
Keep untouched passes on the original alphabet. All changes of
underlying letters here are upward.

For an interior upper $`j`$ put

```math
K_j^-=K_{(i,j)},\qquad K_j^+=K_{(j,\ell)}.
```

Mark a cut just after $`J_i`$ in $`E_j`$ on the lower row. Color $`j`$
by $`A_i,A_j,A_\ell,K_j^-,K_j^+`$. Color a pair of interior upper
indices in increasing order by the two individual colors and by
the sets of lower edges between their marks, both **before** and
**after** the indicated activations. The sets before activation
will be used for preserving samples. There are at most
$`2^{12|\Gamma|}`$ pair colors.

Choose $`N`$ large enough to find $`4k+11`$ indices with constant pair
color among the middle $`N-4`$ interior upper indices of any block
of $`N`$. This is effective by the
[finite Ramsey argument](simultaneous-flat.md#cutting-a-long-chain).
Split the interior upper indices into such blocks and a possible
short remainder. Use the median selected index $`j`$ in each full
block for a reset. Keep the activations even at this index.

Denote the common intervening set after activation by $`C_X`$.
It contains $`K_j^-\cup K_j^+`$, since a stretch spanning three
selected indices contains both full activated bands of the middle
one. The entire lower $`E_j`$ is between the preceding and following
selected marks. All its edges belong to $`C_X`$ and it has at least
$`k`$ full $`C_X`$ passes on each side in the block. Use the intervals
between consecutive selections, omitting those incident to $`j`$.
Consequently we may replace a lower factor inside $`E_j`$ by any
valid walk over $`K_j^-\cup K_j^+`$ with matching end vertices,
by the ordinary middle-factor lemma. This will be done after
pumping, activation and insertion of guards, which preserve the
indicated sets.

## Bounds and products

Use one coordinate for each lower suspension, with the graph on
$`A_i`$ and the original $`T_i`$. Use two coordinates $`j^-,j^+`$ for
each upper suspension, with the decorated graphs of their center
edges and the sets $`T_j^-,T_j^+`$. Use both arrows on every retained
adjacency and impose the following relations.

* Compare the lower coordinate to the incident upper coordinate
  by inclusion, forgetting the run states. Thus a lower neighbor
  to the left of $`j`$ uses $`j^-`$ and one to its right uses $`j^+`$.
* Between $`j^-`$ and $`j^+`$ require equality of undecorated edges,
  except at a reset $`j`$, where we omit this adjacency.

All remaining adjacencies have mutual coverage on the original
observations. For equality this follows from the identical
projections onto $`T_j`$. Every component is a path. In a circular
chain use a multiple of the original period partitioned into full
blocks with a reset in each, so the same conclusion holds on its
unrolling.

Use the generous bound $`100N+100`$ on the number of coordinates
per component. Indeed even allowing one short block at either end
of a chain between prescribed blocks in a periodic join, two
successive reset locations have at most $`4N+2`$ upper indices
between them. The same bound applies up to a free end. There are
at most two coordinates per upper index and at most one intervening
lower index between successive upper indices.

Take

```math
W=(|\mathcal V||Q|)^{100N+100},\qquad D=d(W),
```

with $`d`$ from the [product lemma](simultaneous-transfer.md#projected-factors-of-walks).
Choose integers $`B,R`$ with

```math
\begin{split}
 B&>10^4(1+|\Gamma|)(1+r+L)
       \big(1+(1+|\mathcal V||Q||M|W^{12})^2\big),\\
 R&>D+100B+10 .
 \end{split}
```

This specifies the test radius entirely from the input data.
In particular it uses no depth bound for the finite expression.

Apply the [mutual case of the product lemma](simultaneous-transfer.md#several-simultaneous-comparisons)
on each path. For target radius $`h`$ this gives strongly connected
alphabets $`\Lambda_i`$ on lower coordinates and decorated alphabets
$`\Lambda_j^-,\Lambda_j^+`$ on upper coordinates, consisting of
length-$`(2h+1)`$ walks. Each compatible original tuple survives in
a two-sided product walk after the trimming by $`D`$, and any
specified single observation or compatible pair on a retained
adjacency can be extended to such a tuple. Write
$`\overline\Lambda_j^-,\overline\Lambda_j^+`$ for the two
projections forgetting states. At every upper index away from a
reset these are **equal** by mutual coverage along the equality
adjacency. They will give the single alphabet of that suspension.
At a reset the two projected alphabets can be unrelated.

## Preparing the paths

We specify the physical operating rules before describing a reset.
As in [simultaneous pumping](simultaneous-flat.md#pumping-the-two-paths),
use chunks of length in $`[B,2B)`$, reserving two chunks of length
$`B`$ meeting at each prescribed marker. Pump the chunks away from
the marker, retaining its central $`L`$ neighborhood. Place markers,
guard insertions and band boundaries with the spare passes and
whole chunks used there. We can take arbitrarily many extra
repetitions at each site. We do not use the construction for
literal end columns.

On an adjacent pair of chunks take the following requirements
where applicable, each represented by a subwalk in a product
graph. As usual the trimmed part of an original observation at a
center in the pair covers both chunks, whose total length is less
than $`4B`$. For each requirement take just one center in the relevant
part of the pair.

* At lower centers in $`I_i H_i J_i`$ use the observation in $`T_i`$.
  In an upper band use its true decorated observation in the
  corresponding $`T_j^-`$ or $`T_j^+`$.
* In $`H_j`$ between upper bands away from a reset, lift a true
  **plain** observation to any decorated observation in $`T_j^-`$
  with that projection. Its run states may differ from the actual
  ones. This gives the required projected membership in the
  common alphabet after pumping. We will keep the actual run
  separately throughout.
* For portions exposed against another suspension, use a comparison
  from its original alphabet. For an upper suspension choose the
  decorated lift on the incident side, either side when equality
  is present. At a reset use the left side for $`J_i`$ and the right
  side for $`I_\ell`$. The intervening $`Z`$ will be removed, with
  no comparison required there.
* At an activation or sample marker, use the specified pair at
  that center for the two chunks meeting there. A prescribed
  splice between the rows uses a pair of such markers, pumped
  jointly. At an upper marker in a band always take its actual
  decoration. Inclusion ignores all decorations, so this choice
  does not restrict the lower partner.

At a reset we need upper membership only in the two bands.
A long original stretch deep in
the subsequently common portion can be kept entirely untouched,
outside all required upper guards and with buffers longer than
$`2h+2r`$ on either side. Require band membership only up to the
ends of the designated guards there, and pump at least two extra
chunks beyond those ends. Thus all observations needed from a
product are still covered by expanded adjacent pairs.

At a cut record the actual vertex, the lower $`\mu`$ prefix product
in its chunk or the true upper run state there, and all needed
product vertices. Twelve product vertices per chunk suffice.
On each adjacent pair at most two own reservations meet it,
with at most a further plain requirement for $`H_j`$, and at most
two opposite comparisons even if both sides of a reset are
considered. A marker specifies the relevant choices. There are
two adjacent pairs per chunk. For synchronized chunks use both
records. The displayed bound on $`B`$ is the
[simultaneous cut estimate](simultaneous-flat.md#simultaneous-cuts)
with these larger records. Use the same spacing and synchronization,
pairing the two chunks on the two sides of each splice separately.
This leaves more available cuts than records. Repeat a piece
between equal records to $`10(h+r+1)`$ copies in total.

This preserves all lower chunk products and the entire upper
run outside the pumped pieces. Every recorded requirement still
has an extension in its product. Therefore the required
$`h`$-observations have the stated memberships and comparisons,
including the actual decorated membership in the upper bands.
The lower activations, made now, all retain their comparisons
to the opposite projected alphabets. An observation seeing an
alteration lies in the two expanded marker chunks, where the
alteration is upward toward that very upper trajectory.

Install lower guards of $`m`$ full passes on $`\Lambda_i`$ in the
inner halves of $`I_i,J_i`$ by the
[closed walk insertion](simultaneous-flat.md#installing-full-lists),
with $`k`$ full $`A_i`$ passes on each side. For the upper guards
make the same closed walk insertion **on the decorated alphabet**
$`\Lambda_j^-`$ or $`\Lambda_j^+`$, based at an existing decorated
$`h`$ observation there. The resulting list overlaps, including
the states, so the inserted center edges form a returning portion
of the run. All previous $`h`$ observations are retained and the
projected insertion gives $`m`$ full passes on the desired alphabet.
Its comparison on an exposed band follows from the incident
product. This upper insertion needs no ordinary rank hypothesis
on $`Y`$.

The lower edge sets between marks used to choose resets remain
as specified. Repetition keeps the old edge sets. Activations
occur in protected neighborhoods with the prescribed contexts.
Insertions over $`A_i`$ are within bands already containing full
passes over $`A_i`$. These operations can all be kept clear of the
marks. Away from resets and free ends this completes the
construction. Each original $`H`$ is replaced formally by labels
witnessing the comparisons on the opposite $`E`$, with guards on
each side as in the [formal comparison](simultaneous-flat.md#the-formal-comparison).

## A reset through the upper path

Use the three-column display above. The lower $`H_i,H_\ell`$ retain
their endpoints. Make two short upper suspensions, the first
entirely in $`I_j`$ and the second entirely in $`J_j`$. Before pumping mark two cuts
$`a,p^-`$ in this order in $`I_j`$, and $`p^+,b`$ in this order in
$`J_j`$. The first suspension goes from $`a`$ to $`p^-`$ and the
second from $`p^+`$ to $`b`$. Their alphabets are
$`\overline\Lambda_j^-`$ and $`\overline\Lambda_j^+`$ respectively.
Provide the first with its upper guards before $`a`$ and after
$`p^-`$ within $`I_j`$ and the second with its guards before $`p^+`$
and after $`b`$ within $`J_j`$. The guard insertions just proved
apply in these four places.

Before pumping mark a lower cut $`q^-`$ in $`J_i`$ after its $`\Lambda_i`$ guard
and the activation, and a lower cut $`q^+`$ in $`I_\ell`$ before
the activation and its $`\Lambda_\ell`$ guard. For $`q^-,p^-`$
use one of the comparing original pairs of the left link
and the corresponding cuts at one of its twin contexts. Use
the analogous right link data for $`q^+,p^+`$. These are fresh
occurrences in complete passes. Each splice pair is pumped
jointly as specified above. The guards, activations, splices
and band ends can all be separated by many complete chunks.

Replace the lower underlying path from $`q^-`$ to $`q^+`$ by the
upper path from $`p^-`$ to $`p^+`$. The upper path itself is unchanged.
The recomputed radius-$`r`$ edges near entry are in $`K_j^-`$, those
near exit are in $`K_j^+`$, and the common interior uses only $`A_j`$
since the entire intervening upper path is over $`A_j`$. Thus even
with the $`r`$ affected centers to either side the replacement is
inside $`E_j`$ over $`C_X`$ with unchanged end vertices. The full
$`C_X`$ passes in the Ramsey block justify it on $`X`$.

Read the formal comparison in the following order.

| Lower row | Upper row |
| --- | --- |
| Suspend on $`\Lambda_i`$ | Expose through the cut $`a`$ |
| Expose up to $`q^-`$ | Suspend from $`a`$ to $`p^-`$ |
| Follow the upper path | Expose from $`p^-`$ to $`p^+`$ |
| Expose from $`q^+`$ to the end of $`I_\ell`$ | Suspend from $`p^+`$ to $`b`$ |
| Suspend on $`\Lambda_\ell`$ | Expose from $`b`$ onward |

At entry the two expanded marker trajectories compare before
the switch and agree after it. This holds throughout the support
of every observation meeting the switch, including the underlying
radius-$`r`$ margins. Hence the newly altered lower observations
before entry are below members of $`\overline\Lambda_j^-`$ on the
actual upper marker trajectory. The directly compared observations
just after entry also compare. The reversed argument at exit uses
$`\overline\Lambda_j^+`$. These checks include all changes to
observations near the cuts. The projected upper alphabet need
never be transported from $`I_j`$ to $`J_j`$.

The two new upper suspensions and their guards cover only portions
of their own bands, so all their actual observations are in their
respective projected alphabets. In the common portion, after the
first right guard and before leaving the original left site, we can
retain arbitrarily many unchanged upper turns. These will supply a
common cut with a fixed run phase for the circular induction.

## A free upper guard

We give the terminal construction for a request pointing to the
right. Read it in reverse order for a request pointing to the left,
using the same run with reversed edges for that description. Loops
in the reversed description also give valid loops when read forward.

Use the [periodic input convention](simultaneous-terminal.md#periodic-input-to-the-step).
Let $`T,U`$ be the original lower and upper observation alphabets,
$`A,B_0`$ their projected edge sets. The upper row is the one to
suspend. Write $`\Lambda`$ for the decorated alphabet of the upper
coordinate at this site and $`\overline\Lambda`$ for its projection.
The original upper turns supply exactly its original decorated
input walks. Our aim is to provide $`m`$ full passes of
$`\overline\Lambda`$ with only labels of this alphabet between them
and the inward part of the upper suspension.

### Periodic hypotheses

Suppose the smaller-depth problem has been solved at rank $`m`$
and radius $`H>10(h+L+r+1)`$. Let $`C,D_0`$ be its actual periodic
walks on the lower and upper rows. We use $`D_0`$ here to distinguish
the upper walk from the trimming bound $`D`$. The required induction
hypotheses are the following.

* At a paired common cut outside all formal changes and their
  guards the periods concatenate, with the indicated comparisons
  of formal lists at radius $`H`$ and rank-$`m`$ changes between
  full passes. We can reach this cut from a finite shoulder.
* There are independent stopping cuts on the two actual paths.
  We may stop the actual operations and continue in the original
  turn at the corresponding phase and the same radius-$`r`$ vertex,
  also the same run state on the upper row. All lower ordinary
  witnesses remain complete. The upper operations use only valid
  run paths returning to the prescribed state.
* The edge set of $`D_0`$ is exactly $`B_0`$. The edge set of $`C`$
  contains $`A`$ and is contained in $`A\cup B_0\cup J`$. Here $`J`$
  consists of interfaces occurring in full on **the lower path**,
  in both directions of switching, witnessed by comparing original
  pairs in $`T,U`$ with twin cuts in their central $`L`$ neighborhoods.
* For every edge of $`A`$ and every edge of $`B_0`$ there is a
  [sample](simultaneous.md#preserving-the-samples) on its own
  row, a pair of comparing actual radius-$`H`$ observations of
  $`C,D_0`$ with that center edge on the given row. In the central
  $`L`$ neighborhood the pair agrees with a comparing original
  pair in $`T,U`$. The sample locations may be at different phases.

We prove the terminal step under these hypotheses before verifying
them by induction.

### Preparing the lower row twice

Write $`M_X,M_Y`$ for the sets of plain radius-$`h`$ observations
in $`C,D_0`$. They cover each other, since the formal changes
preserve the alphabet at radius $`H`$ by the guards, and projection
preserves full passes and comparisons. At each sample take twin
cuts on either side of its center. The unchanged central
neighborhood gives the same cuts in an original witnessing pair.
Let $`J'`$ comprise the interfaces in both directions for these
contexts. Put

```math
K=A\cup B_0\cup J\cup J'.
```

Prepare $`k`$ full $`K`$ passes twice on the lower row.

1. On solved copies of $`C`$ use the three isolated upward excursions
   at each sample toward the corresponding $`D_0`$ trajectory.
   Untouched copies supply $`A,J`$, and the excursions supply $`B_0,J'`$.
   The altered radius-$`h`$ observations are below members of $`M_Y`$.
   Indeed the sample at radius $`H`$ includes the entire support of any
   observation seeing a change, with the extra $`r`$ letters at both
   ends. Use the sample on $`D_0`$ shifted by the same offset. Other
   observations use coverage by $`M_Y`$.
2. Farther on, after stopping in the original lower turns, use
   the same three upward excursions from the original sample
   witnesses in $`T`$ toward their partners in $`U`$. Add the short
   excursions between twin cuts for each interface context in $`J`$,
   using its original witness. The result supplies $`B_0,J,J'`$,
   with $`A`$ supplied by untouched passes. Every altered
   radius-$`h`$ observation is below a member of $`\overline\Lambda`$.
   On the two chunks meeting each marker use its specified original
   upper partner lifted to the decorated input of $`\Lambda`$ and
   extended to the product. Pump jointly with that product walk
   away from the marker. All other exposed lower observations
   of the original turns use the same pumping rule with any
   available comparison from $`U`$.

Both preparations stay over $`K`$ and use only upward changes.
The second is independent of the pumping choices at radius $`H`$.
Use as many intervening untouched turns as needed to keep all
changes isolated.

### Passing to the requested alphabet

Use the following schedule.

| Lower row | Upper row |
| --- | --- |
| Untouched solved copies | Untouched solved copies |
| Expose the first preparation | Suspend on $`M_Y`$ |
| Follow the upper path | Continue on $`D_0`$, stop and supply the new guard |
| Expose the second preparation | Begin the requested suspension on $`\overline\Lambda`$ |

After the untouched copies start the $`M_Y`$ suspension at a common
cut. Expose the actual lower $`C`$ trajectory with the first
preparation, omitting the internal formal changes there. After
the $`k`$ full passes use fresh copies to enter the common portion.
At one sample switch the lower row from $`C`$ to $`D_0`$ at a chosen
twin cut. End the upper suspension at the corresponding cut of
$`D_0`$. The actual upper path continues unchanged. Before this
switch its trajectory at the sample bounds the altered lower
observations from above by $`M_Y`$ observations. From the switch
on the actual observations compare, since the trajectories agree
after the switch and compare on the required margins before it.

Keep enough further common copies of $`D_0`$ for $`m`$ full right
passes of $`M_Y`$ with clearance greater than $`2h+2r`$. Stop the
ordinary operations on the upper path at its own stopping cut.
Continue in the original upper path, with the state-preserving
pumping for $`\Lambda`$. Remain on this path long enough to reach
the part with decorated $`h`$ observations in $`\Lambda`$. Supply
$`m`$ full passes there by the decorated closed walk insertion.
The lower row follows this whole path. The join at the stop needs
only equality of the radius-$`r`$ vertex and the correct upper run
state, since its entire observed neighborhood is common.

Leave the common path at a fresh occurrence of an original
sample pair. Use a twin cut, switching back to the original lower
trajectory there and starting the requested upper suspension.
The upper path itself stays on its $`\Lambda`$ trajectory. For
this pair pump the two actual markers together with the product
on the actual decorated upper observation. Consequently the
observations on the common side compare, and on the other side
the altered lower observations are below members of
$`\overline\Lambda`$. The second preparation and the further
exposed lower path have the required comparisons with this
same alphabet. All upper observations from the new passes to
the inward side belong to it. This realizes the free guard.

### Actual and formal justifications

Use the same original unfolding through the later of the two
independent stops, fitting all prescribed occurrences by extra
copies. Before making the common portion, the lower path follows
the solved periods through its own stop, then continues in the
original turns with product-preserving pumping. All lower
operations up to the stop have their full witnesses. After the
two preparations the entire stretch between them belongs to $`K`$,
including the stop at equal vertices. The desired common portion
uses $`B_0`$ with interfaces in $`J'`$ at the switches. The substitution
including their radius-$`r`$ margins is therefore over $`K`$ between
$`k`$ full $`K`$ passes on both sides. The ordinary middle-factor
lemma preserves membership on $`X`$. On $`Y`$ every step has
preserved the prescribed run. The positions of the two stops
need not be paired in the formal comparison.

Make the $`M_Y`$ formal replacement first. Its left passes are in
untouched copies of $`D_0`$ and its right passes in the common
portion. Perform the smaller-depth formal changes in retained
copies, where their guards are intact. The new
$`\overline\Lambda`$ passes for the enclosing suspension are
disjoint from these changes. All smaller-depth samples survive
in untouched copies. The new interfaces in $`J'`$ have original
witnesses and occur on the lower path in both directions of
switching. This proves the terminal step.

## Circular induction and joining

We now verify the [periodic hypotheses](#periodic-hypotheses) on
the depth of a repeating body, with any required target radius
$`H\ge L+r+1`$ and rank $`m`$. In applying the path construction
above to such a body use $`H`$ as its target, asking for still
larger targets only at smaller depth. All original observations
stay at radius $`R`$.

Use the [finite layout](simultaneous.md#finite-meaning-of-the-layout)
and its [three circular cases](simultaneous.md#the-circular-induction).
The additional upper intervals only use separate parts of the
already selected repetitions. Their free ends use exactly the
smaller-depth body called for at the original free ends.

* A literal period supplies its own common cut, with matching
  trajectories to any distance. In particular this covers depth
  zero. No local frame at depth zero could have the required
  unbounded counts.
* When there is a terminal, choose the common cut in untouched
  copies of its smaller-depth solution on the outside, using the
  inductive hypothesis. At opposed requests choose the cut in the
  common middle stretch of untouched solved periods. Apply the
  terminal step outward in each direction in that case. The
  two operations may have different inward alphabet requests.
* Otherwise the remaining intervals form a circular chain of
  crossings. Group enough turns into a period to partition the
  upper indices into complete blocks of size $`N`$. Prescribe a
  reset in each block, repeating the choices periodically.
  Use the common cut of one reset after the first right upper
  guard, in the untouched original turns specified at the end of
  [the reset construction](#a-reset-through-the-upper-path).
  Its identity can be fixed in advance by the original site
  and the phase of the upper returning turn. It needs no
  $`\Lambda`$ choices.

For joining a shoulder to a period use the
[joining rules](simultaneous.md#joining-a-period-to-a-finite-piece).
The literal and smaller-terminal rules are unchanged. At a prescribed
reset keep at least two complete matching blocks of periodic crossings
on either side, now counting interior upper indices. At the cut in
the untouched upper turns keep the same phase, run state and copies
on both sides with buffers longer than twice the larger target radius
plus $`2r`$. The lower row follows them. No product constraint passes
through the cut. The two upper suspension alphabets on either side
can therefore be chosen independently at different target radii.
The lower ordinary substitution uses the full unsplit witnessing
block. Its colors use only the projected short edge sets and the
activation data, unchanged by the different pumping choices.
Partition any additional open chains independently into full
blocks with short remainders as allowed in the product bound.

For precision about choices, fix first the common sections for
these joins and all mandatory reset blocks. The original projected
alphabets of complete turns are independent of repetitions of
subpowers. The two sets of lower edges between marks used for
coloring are likewise independent of such repetitions whenever the
intervening layout is fixed. Choose matching original turns at
the prescribed joins and take larger target radii for calls at
smaller depth. Use the maximum at any join of untouched solutions
and project the observations as needed. Reserve enough copies to
realize the finite layout, its separate guard sites and all
required markers. Choose products on the resulting bounded
components, using the actual original decorated site alphabets.
Increasing the number of repeats of a fixed site turn for passes
or buffers does not change its decorated alphabet. In particular
all selections of marker occurrences within a site and the number
of passes there can be made after choosing the products. A
smaller-depth solution is used at a terminal only through its
periodic hypotheses. Fresh pumping in the original turns handles
the inward product request.

For the two stopping cuts use
[the independent stopping argument](simultaneous.md#stopping-on-each-actual-row).
In a terminal use spare original turns inward of its alterations.
In a circular chain of crossings use a spare upper index at a block
end, outside all Ramsey witness intervals, with spare chunks in the
corresponding bands. These cuts are off every actual alteration
and its witnesses on the corresponding row. The run state on the
upper row agrees at an unchanged cut with the original one, since
every upper insertion or repetition preserved the run endpoints.
Only the lower ordinary proof can straddle the paired common cut,
and we retain it up to its own stopping cut.

### Interfaces and samples

The edge support of the upper solution lies in $`B_0`$, since all
insertions are over the corresponding original edge sets.
Repetitions and insertions preserve all original upper edge types,
also within smaller-depth calls by induction. The lower solution
uses only $`A\cup B_0`$ and mixed interfaces. At a link the full
interfaces are realized by the lower activation even at a reset.
The lower splice at that reset retains the activations on both
sides. At a terminal the smaller-depth interfaces and all new ones
have the stated witnesses and occur on the lower row. Each
smaller-depth witnessing pair is an original pair in the larger
period, since its repeated body appears there. This verifies the
interface requirement, subject to recovering samples for all
original edges.

One extra point is necessary for these samples. A reset can remove
a whole stretch of the original exposed lower path, including $`Z`$
in the three-column display. But every original lower edge there
occurred between the marks just before and after the median
selection. By the **before-activation** part of the pair color
it occurs also between two consecutive selected marks away from
the median. That interval is retained. If such an occurrence is
in an activation or other altered part of a band, another occurrence
is available in untouched full passes of that band. Thus each
original lower edge has an occurrence available outside the
deleted stretches.

Now use the [sample placements](simultaneous.md#preserving-the-samples)
with the following details.

1. Original edges in a body used for a terminal have samples in
   untouched copies of its solved period, by induction. For a
   suspended interval use its guard passes, themselves sampled
   by the first case for a terminal or by the next step for an
   exposed band. In particular upper
   edges from $`H_j`$ at a reset have representatives in the exposed
   prefix of $`I_j`$ before $`a`$, or suffix of $`J_j`$ after $`b`$.
   These stretches can include arbitrarily many spare passes.
   On the lower bands use spare passes before $`q^-`$ and after
   $`q^+`$ respectively.
2. Other exposed occurrences can be protected at their own centers.
   In the literal case use the original comparing trajectories.
   Against a suspension use the prescribed original comparison
   at the exact center, extending to a product tuple on the two
   chunks there. The original upper member can always be taken
   with the desired decoration, actual if it is the moving center
   in a band. The expanded comparison supplies the full target
   observation. Its partner occurs physically in the full passes
   on the suspended side, including for an upper partner by the
   decorated insertion. The central $`L`$ neighborhoods were
   protected.
3. Group more complete turns into a period for spacing, using at
   most one new sample marker per turn with spare turns between.
   Keep all prescribed reset blocks and common cuts. Near a
   band boundary an original observation from the repeated site
   can be taken farther inside its spare passes. Away from the
   sites use the retained position itself, keeping the site
   alterations sufficiently far from their ends. This is the
   same spacing argument as for the two-sided samples.

This proves in particular that $`C`$ contains $`A`$. The periodic
hypotheses now follow by induction.

## Completion of the decision procedure

Apply the same construction on the finite expression, using the
periodic solutions just proved for all free ends. Padded word ends
are left literal. On the lower path first perform the product
pumping and ordinary insertions in the bands, with the activations
separated from the insertion witnesses. Perform the lower reset
substitutions with their disjoint full witnessing blocks. At a
terminal perform the ordinary operations in the smaller copies up
to the independent stops before the two lower preparations and
the terminal substitution. Keep spare original turns between
these operations and any interior link. These steps preserve
membership on $`X`$ by the indicated products, upward changes and
ordinary $`k`$-pass arguments. The upper path has an accepting run
throughout.

Use the formal lists from the exposed parts, the specified
suspensions and the directly compared parts of the common paths.
The two short upper suspensions at a reset have disjoint guards.
Every other interior suspension has its full passes by the product
insertions. At the free ends use the order of formal changes in
the terminal step. An enclosing change on untouched copies precedes
the retained internal changes, whose own guards remain available.
Thus the [middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence)
prove the required ordinary rank-$`m`$ equivalences. The formal
lists compare at every center. This completes the proof of the
theorem. $`\square`$

## If the two conditions are on different inputs

For every fixed nonempty predicate set, separation is still
recursively enumerable complete under the promise that $`X`$ is
upward closed and $`Y`$ ordinary, even with no comparable pair.
The same holds with the roles dualized, and one can fix either
input in each version.

Indeed start with the [ordinary local hard instances](undecidable-separation.md#consequences)
after the binary coding, using the [fixed-input versions](undecidable-separation.md#fixing-either-input)
as desired. Take only the upward closure of $`X`$. This preserves
the answer by monotonicity, regularity by letterwise guessing,
and the absence of comparable pairs by transitivity. The upper
language remains ordinary. Either fixed side stays fixed. The
dual version follows by swapping and complementing bits as above.
Recursive enumerability is unchanged.

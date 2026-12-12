# Alternating sequences of guarded replacements

This is the part of the [separation proof](simultaneous.md)
for [positive-fragment membership](../README.md#positive-fragment-membership) in which the two rows alternate.
A single replacement can be justified by putting sufficiently many
copies of all its possible labels on either side. Here the same copies
have a second job. Each must compare with a label allowed at the
neighboring replacement on the opposite row. The
[product lemma](simultaneous-transfer.md#several-simultaneous-comparisons)
handles boundedly many such constraints. The main point of this
argument is to break an arbitrarily long sequence into bounded pieces.

## Words, walks and comparisons

Let $`\Sigma=2^P`$ with $`P`$ finite. Suppose $`X,Y\subseteq\Sigma^*`$
are ordinary two-variable languages with order and successor,
$`X`$ upward closed and $`Y`$ downward closed for pointwise inclusion
at equal length. Use the [window encoding](successor-membership.md#window-encoding)
with $`r,k\ge1`$ such that both languages are tested on $`D_r`$ by
ordinary order-only sentences of rank at most $`k`$. Write $`\Gamma`$
for the alphabet of these encodings. Choose a morphism
$`\mu:\Gamma^*\to M`$ to a finite monoid testing both languages on
valid encodings. For example use a joint transition monoid.

The nonpadded letters of $`\Gamma`$ are edges on the vertices
$`\mathcal V=\Sigma^{2r}`$, from the length-$`2r`$ prefix to the
length-$`2r`$ suffix. Internal paths can be changed between equal
vertices. A cut in a word of underlying $`\Sigma`$ letters also
specifies a cut between centers in its $`\Gamma`$ encoding. If one
switches underlying trajectories at a cut, the edges at the $`r`$
centers on either side may have to be recomputed. A splice at equal
vertices already respects the overlaps.

Except when underlying letters are specified, a position or factor
below refers to a $`\Gamma`$ word. An **observation** at radius $`R`$
is a centered $`D_R`$ label of this word. Use the same convention for
any target radius $`h`$. A nonpadded observation contains only nonpadded
edges. Comparisons throughout are from the lower row $`X`$ to the
upper row $`Y`$, with padding comparable only to itself.

A full pass on an alphabet is a word over it containing every member.
We use two consequences of the [middle-factor and concatenation
lemmas](separation.md#approximating-ordinary-rank-equivalence).
Between $`k`$ full passes on either side one can replace an arbitrary
middle over the same alphabet of edges by another such middle,
respecting walk endpoints. This preserves ordinary membership in
context. At radius $`h`$, between $`m`$ full passes over an alphabet
of $`h`$-labels one can likewise replace a middle list by any list over
that alphabet, preserving ordinary order-only rank $`m`$. Here one
can use formal lists with inconsistent overlaps. When using the
second operation we say the row is *suspended* on the specified
alphabet, with the two groups of passes as its guards. The other row
can expose a physical portion of any length if each of its labels
has a comparison from the suspension alphabet.

## A finite certificate

**Proposition.** There are computable $`R,g`$, depending only on the
ordinary data above, for which the following certificate implies
absence of a predicate-positive two-variable separator with successor.
The number of middle columns of the certificate is unrestricted.

Use two actual encodings $`D_r(x),D_r(y)`$ with $`x\in X,y\in Y`$.
Factor them into columns in the following order, with $`n\ge1`$
middle columns.

```math
\begin{array}{c|c|cccccc|c}
       & &1&2&3&4&5&\cdots&\\ \hline
 X & P_X & H_1&E_2&H_3&E_4&H_5&\cdots&S_X\\
 Y & P_Y & E_1&H_2&E_3&H_4&E_5&\cdots&S_Y
\end{array}
```

Either row can start with $`H_1`$, using the corresponding interchange
in the display. Only the two end columns require equal lengths on
the two rows. Require pointwise comparison there of the radius-$`R`$
observations.

Immediately before and after $`H_i`$ on its own row reserve factors
$`I_i,J_i`$ from the neighboring columns. Within an $`E`$ column having
both a reserved prefix and a reserved suffix these are disjoint.
All $`H_i,E_i`$ have length at least $`g`$. Each end column has at least
$`g`$ positions outside its reservation. For every $`i`$ specify a
nonempty alphabet $`T_i`$ of nonpadded radius-$`R`$ observations.

* All observations centered in $`I_i H_i J_i`$ belong to $`T_i`$.
  Each of $`I_i,J_i`$ is a product of at least $`g`$ full passes on
  $`T_i`$ when read as a list of observations.
* Every observation centered in $`E_i`$ compares with some member of
  $`T_i`$. The choice can depend on the center.

The intended formal change replaces $`H_i`$ by labels comparing with
$`E_i`$. This explains why their lengths need not match. Already at
radius $`R`$, neighboring alphabets $`T_i,T_{i+1}`$ cover one another
in both directions of the [product lemma](simultaneous-transfer.md#several-simultaneous-comparisons).
Indeed $`J_i`$ occurs in $`E_{i+1}`$ and $`I_{i+1}`$ in $`E_i`$, and each
contains a full pass. In either direction use the relation comparing
the lower label to the upper.

The certificate is effectively recognizable for fixed $`R,g`$. Use a
finite graph guessing successive alphabets and reading the actual
observation paths. The two middle factors of a column may be read
independently. The end columns are read in lockstep. Reserve the
indicated prefixes and suffixes by finite control guessing one
column ahead. Full passes, membership and comparisons are all
regular checks.

We prove the proposition by producing, for arbitrary $`h,m\ge1`$,
two new actual encodings of words in the same languages and two
comparable formal lists of radius-$`h`$ labels, each equivalent at
ordinary order-only rank $`m`$ to the corresponding list of actual
observations. This suffices by the
[window criterion](undecidable-separation.md#the-window-criterion).
The proof of the [main theorem](simultaneous.md) uses the construction
with [different end guards](simultaneous-terminal.md).

## Making short transitions available

Write $`A_i`$ for the edge alphabet of the centers of $`T_i`$. Two
consecutive full passes show that both $`T_i`$ in its overlap graph
and $`A_i`$ on its incident vertices are strongly connected. Every
member of $`T_i`$ is a walk over $`A_i`$. Indeed extend it by following
a closed traversal in the overlap graph of $`T_i`$. The centers on
this two-sided traversal recover every edge of the member.

For a link $`e=(i,j)`$, $`j=i+1`$, choose at most $`|A_i|+|A_j|`$ pairs
of comparing observations $`a\in T_i,b\in T_j`$ whose central edges
cover both $`A_i`$ and $`A_j`$. On either side of the center of each pair
choose two cuts with identical paired contexts. A context records
$`2r`$ underlying letters on either side of the cut on both paths.
Each chosen cut is at distance greater than $`4r`$ from the center,
and the two cuts on a side are more than $`4r`$ apart. We call them
twin cuts. All cuts and their contexts fit in a neighborhood of
radius

```math
L=(4r+1)(|\Sigma|^{8r}+3)+10r
```

by considering more than $`|\Sigma|^{8r}`$ equally spaced candidates
on each side. We will have $`R>L`$.

For each chosen context take the two possible switches of underlying
letters, from $`a`$ to $`b`$ or from $`b`$ to $`a`$. An interface consists of
the radius-$`r`$ edges meeting such a switch. Add all these interfaces
to $`A_i\cup A_j`$ to obtain $`K_e`$. It is strongly connected, since
the switches join the two strongly connected alphabets in both
directions. Color the link by the orientation of its two rows and
the three edge sets $`A_i,A_j,K_e`$. There are only finitely many
colors independently of $`R`$.

We can create a full $`K_e`$ pass in either incident band $`J_i,I_j`$
by isolated changes toward the other row. For a chosen pair take
three separate occurrences of $`a`$ in $`J_i`$.

1. In the first occurrence change the underlying interval between
   the left twin cuts to the letters of $`b`$. This uses both directions
   of the interface in that context, by equality of the paired
   contexts.
2. In the second do the same with the right twin cuts.
3. In the third change the interval between a left and a right cut.
   This exhibits the central edge of $`b`$.

Do this for all the pairs, leaving untouched full passes to retain
$`A_i`$. On $`I_j`$ use the reversed instructions starting at occurrences
of $`b`$. These operations give the whole of both interfaces in their
correct order, and produce no edges outside $`K_e`$. We call this
**activating** the link. The individual letters are only raised on
the lower row or lowered on the upper row. Hence membership of the
underlying words in $`X,Y`$ persists. We will keep the central
neighborhoods of these operations unchanged during pumping.

## Cutting a long chain

Mark a cut for $`e`$ on the $`i`$ row just before $`J_i`$, and on the
$`j`$ row just after $`I_j`$. On each row these cuts are in increasing
order of the links. Split the two bands of each link by number of
passes. The inner half is nearer to its own $`H`$ and the outer
half farther away. Reserve the outer halves for activation.

Temporarily imagine one activation of every link, leaving untouched
passes of its original alphabets. Color any pair of links $`e<f`$
by their individual colors and by the two sets of edges occurring
on the two rows between the corresponding marked cuts, with these
activations. All color counts have fixed bounds in terms of
$`\Gamma`$. The data here need only be **sets** of edges on each row.

Choose a block length $`N`$ large enough that inside the middle
$`N-4`$ links of any such block one can find $`4k+11`$ links with all
pairs of the same color. This is effective. With $`c`$ pair colors,
repeatedly take the first element of a pool and retain a largest
class of outgoing colors from it in the remaining pool. A large
enough pool gives $`c(4k+11)+1`$ choices, each having a constant
color to all later choices. Keep $`4k+11`$ with that color in common.
The two spare links at either end of the original block will allow
cuts away from the ordinary argument.

The selected links have a common individual color. Write $`K`$ for
their common $`K_e`$ and $`C_X,C_Y`$ for the common intervening edge
sets. Both $`C_X`$ and $`C_Y`$ contain $`K`$. Indeed an interval spanning
three selections has a whole intervening activation on either row.
The selections have the same orientation, so their marked cuts
leave both activation bands of the middle selection strictly between
the outer cuts.

Use the median selection for a **reset**. There will be no activation
of this particular link. We will replace part of both paths there by
an actual common walk. The ordinary membership justification is already
available. On either side of the two reset bands there are $`k`$ full
passes of the respective $`C_X,C_Y`$, with only edges of the same set
between them, confined to this block. Use the intervals between
consecutive selections away from the median, discarding the intervals
incident to it. Omitting the activation cannot add an edge because
the original edge sets were still present in untouched full passes.
These observations persist if the other operations inside the block
leave the corresponding edge sets unchanged. The replacement itself
will use only $`K`$.

Partition the sequence of links into disjoint blocks of size $`N`$
and a possible short remainder. Use one reset per full block.
Removing these links gives components of size at most $`2N+1`$.
We use the looser bound $`4N+10`$ to accommodate prescribed blocks
when [joining periods](simultaneous.md#joining-a-period-to-a-finite-piece).

## Parameters and simultaneous alphabets

Write

```math
W=|\mathcal V|^{4N+10},\qquad D=d(W)
```

with $`d`$ from the [projected factors lemma](simultaneous-transfer.md#projected-factors-of-walks).
Take integers $`B,R`$ satisfying

```math
\begin{split}
 B&>10^4(1+|\Gamma|)(1+r+L)
                  \big(1+(1+|\mathcal V||M|W^6)^2\big),\\
 R&>D+100B+10 .
 \end{split}
```

These deliberately loose bounds include the extra spacing for
[periodic samples](simultaneous.md#preserving-the-samples).
Choose $`g`$ sufficiently large for the finite allocations below,
which depend only on the displayed constants, the alphabets and $`k`$.
In particular $`R,g`$ have been chosen before $`h,m`$.

Apply the product lemma to each remaining component, with both
arrows between neighbors and the graph on $`A_i`$ at vertex $`i`$.
Use the $`T_i`$ as sets of walks of length $`2R+1`$. The product
has at most $`W`$ vertices. Thus the central part of any compatible
tuple, dropping $`D`$ edges at either end, lies on a two-sided walk
in the chosen product subgraph. Every single observation in a $`T_i`$
or specified compatible pair across a retained link extends to such
a tuple by successive choices along the chain.

Fix $`h,m\ge1`$. Write $`\Lambda_i`$ for the set of projected
length-$`(2h+1)`$ factors at $`i`$ from the two-sided walks in that
component's subgraph. Each $`\Lambda_i`$ is strongly connected in
the overlap graph. Neighboring $`\Lambda`$ alphabets across a
retained link cover each other in both directions, since the
same product walk supplies the comparisons. No comparison
between the two $`\Lambda`$ alphabets incident to a reset is
assumed.

## Pumping the two paths

We call a factor of length in $`[B,2B)`$ a chunk. We lengthen each
chunk by repeating a piece. The point of the product subgraphs is
that a simultaneous repetition at a repeated product vertex leaves
a walk that still extends both ways in that subgraph.

### Positions to protect

For each nonreset link prescribe isolated occurrences for the
activation operations in both outer bands. At a reset prescribe two
occurrences in each inner band in increasing order, using the same
comparing pair $`a,b`$ from its selected list for all four. They will
be the two splices. Use distinct passes, with $`20B+10`$ untouched
passes on either side of each prescription inside the band. Keep
at least $`4k+40B+10`$ further complete passes at both ends of each inner
band. The number of prescribed occurrences per band is at most
$`6|\Gamma|+2`$.

For the two end bands $`I_1,J_n`$ we will use the following extra
reservation, given at $`I_1`$ when the first row is $`X`$. Choose on
$`I_1`$ many successive groups of full passes such that the set of
edges on the opposite $`Y`$ interval is the same $`B_0`$ in each group.
All these edges are nonpadded by the end comparisons. Use the finite
Ramsey argument on pairs of cuts between full passes, coloring by
the $`Y`$ edge support between them. Use only every $`(20B+10)`$th
cut as candidate and keep the groups away from the ends by the
same number of passes. Require at least

```math
4(2k+3)|\Sigma|^{16r}+10
```

groups. Reserve the corresponding cuts on both rows. Do the same
at the other end using its own opposite support. These conditions
and the finite spacing requirements above specify computable
sufficient lower bounds on $`g`$. Choose $`g`$ above all of them,
also greater than $`100B`$.

### Partitions and comparisons

Partition the physical paths into chunks, keeping all column
boundaries. Use chunks of length $`B`$ at either end of each column.
At each prescribed occurrence require two chunks of length $`B`$
meeting at the cut just before its center. Spacing leaves at least
$`B`$ in each intervening gap, so division of the remainders is possible.
Use identical partitions in the two $`P`$ factors and likewise in the
two $`S`$ factors. Synchronize the corresponding chunks in these columns
and also the first chunk on either side after $`P`$ and the last before
$`S`$. At the two reset marker pairs synchronize respective left chunks
and respective right chunks of the matching occurrences. No chunk has
two partners.

For each pair of consecutive chunks on a physical path collect the
following requirements.

* If it meets $`I_i H_i J_i`$, take the observation at any such
  position and extend it to a tuple in the $`i`$ component. The
  central portion covers the entire pair because the length is less
  than $`4B`$. Record the corresponding product subwalk on the pair.
  Include this for both indices if the pair meets two reservations.
* If it meets $`E_i`$, choose a comparing $`T_i`$ member at any such
  center and extend it to a tuple in its component. Record that
  product subwalk as well. Its coordinate $`i`$ compares with the
  entire physical pair.
* At an activation marker use the prescribed comparing observations
  for the two chunks meeting there. They extend to a common tuple
  since this link was retained. At a reset marker use $`a,b`$ for the
  two requirements, on the appropriate rows, extending them
  separately in the two components. For instance, in $`J_i`$ use
  $`a`$ as actual and $`b`$ as its comparison, with the roles reversed
  in $`I_j`$.

There are at most two requirements of the first kind and one of the
second per pair. The comparisons at pairs meeting $`P`$ or $`S`$ follow
directly from the corresponding observations in the end column.
Both chunks of each such pair are synchronized.

### Simultaneous cuts

At a cut of a chunk record its actual vertex, the $`\mu`$ product from
the beginning of the chunk, and the product vertices of the requirements
from either adjacent chunk pair. There are at most six product vertices
per chunk. For synchronized chunks take both records together.

Use only the outer half of a prescribed chunk, away from its marker.
At a word end exclude all padded edges. Keep each repetition on one
side of all reserved-band boundaries and distinguished end-group cuts.
A chunk can meet at most the two inner ends of adjoining reservations
or a single other such cut, by spacing. For synchronized chunks split
at the combined list of at most four cuts and use a longest remaining
interval. The prescribed chunks are clear of these boundaries. Even
with the additional avoidance of $`2|\Gamma|`$ neighborhoods of radius
$`L`$ on each row, the bound on $`B`$ leaves more than
$`(1+|\mathcal V||M|W^6)^2`$ candidate cuts whenever this avoidance is
needed away from prescribed markers. Thus two cuts have the same
record. Repeat the nonempty piece between them to $`10(h+r+1)`$ copies
in total, using the same cuts in a synchronized pair of chunks.

These are closed walks in all recorded graphs. The actual $`\mu`$
products are unchanged by equality of the prefix products. Every
expanded chunk has length greater than $`2h`$, and the edge alphabets
between the marked cuts and between the reserved group cuts are
unchanged.

Every radius-$`h`$ label centered in $`I_i H_i J_i`$ now belongs to
$`\Lambda_i`$. Its support is contained in a single expanded adjacent
pair or in one chunk of such a pair. The original pair meets the
original indicated interval, and the recorded product subwalk with
its repetitions still extends in both directions. A label centered
in $`E_i`$ likewise compares with some $`\Lambda_i`$ label. At the end
columns the actual radius-$`h`$ observations compare. These statements
include centers immediately adjacent to the column boundaries.

Activate all nonreset links as prescribed. Every changed radius-$`r`$
edge is in a marker neighborhood left unchanged by pumping. A
radius-$`h`$ observation meeting one of the changes stays inside the
two prescribed chunks because of the long repeated pieces on both
sides. Its comparison to the opposite $`\Lambda`$ persists. Indeed
the change is toward the very trajectory recorded for that pair.
No inner guard band is affected even within radius $`h`$. The outer
bands now exhibit exactly the edge supports used in selecting
the resets.

## Installing full lists

On each retained link $`e=(i,j)`$ install $`m`$ full passes on $`\Lambda_i`$
in the inner half of $`J_i`$, and $`m`$ on $`\Lambda_j`$ in the inner half
of $`I_j`$. Here are the details for the first insertion. Choose a cut
with $`k`$ full $`A_i`$ passes on either side in this inner band and with
complete expanded chunks separating it from the outer activation band
and $`H_i`$. The spare passes suffice. At an existing radius-$`h`$ letter
there, insert a closed walk in the overlap graph of $`\Lambda_i`$, based
at that very letter, visiting every member, repeated sufficiently often
to give the required passes.

Consecutive labels of the resulting list still overlap as required.
Reading centers gives the new $`\Gamma`$ word and recovers exactly that
list of $`h`$-observations, keeping the old ones. This is an actual
$`\Gamma`$ walk since $`h\ge1`$ and all the inserted labels are walks.
The insertion uses only $`A_i`$, so the middle-factor lemma with $`k`$
passes preserves ordinary membership. Its new labels in $`E_j`$ have
comparisons from $`\Lambda_j`$ by mutual coverage. The second insertion
works the same way. These insertions leave the edge sets between the
Ramsey cuts unchanged since each band already contained full passes
of its original edges.

### Literal end columns

At $`I_1`$ the two actual rows must still compare. Use the previously
reserved groups, taking $`X`$ to be the row containing $`I_1`$. On the
opposing $`Y`$ interval choose many disjoint stretches, each consisting
of the middle group of three with boundaries taken well inside the
first and third, leaving another whole group untouched between
candidates. The interior of each stretch contains an $`A_1`$ pass on
$`X`$ even after allowing for the radius-$`r`$ margins. At most
$`|\Sigma|^{16r}`$ ordered pairs of the two paired boundary contexts
are possible, with $`2r`$ letters per side, row and boundary.
The group count therefore gives $`2k+2`$ stretches
with identical context data at their corresponding cuts.

Lower $`Y`$ on these stretches to the actual $`X`$ letters. This preserves
membership by downward closure and keeps pointwise comparison.
If $`K_0`$ consists of $`B_0\cup A_1`$ and the interfaces at the two
boundaries, there are $`k`$ full $`K_0`$ passes on either side of a
central chosen stretch, with all intervening edges in $`K_0`$.
The unchanged groups supply the whole $`B_0`$.

On $`X`$ insert the desired $`\Lambda_1`$ walk well inside this central
stretch, as above, using $`k`$ surrounding $`A_1`$ passes. Use the same
insertion on $`Y`$ in the common part. It is valid on $`Y`$ as well,
and the surrounding $`K_0`$ passes justify it there. This gives the
first guard with all actual comparisons retained. The changes are
farther than $`h+r`$ from the ends of the column by the spare expanded
chunks. The other end is treated in the same fashion, raising
instead when the modifying row is $`X`$.

Only this paragraph on literal end columns is replaced when using
the [repeated terminal construction](simultaneous-terminal.md).

## A reset

Take a link $`e=(i,j)`$ selected for a reset. Call the $`i`$ row first.
We write the proof with $`X`$ first and $`a\le b`$. With the other
orientation reverse the comparisons.

The two marker pairs, in order, are in $`J_i`$ on $`X`$ and $`I_j`$ on
$`Y`$, with observations $`a,b`$ before pumping. No change beyond
the prescribed paired pumping has been made there. In both pairs
use the matching cuts at one fixed twin context. The earlier pair
of cuts is the entry and the later the exit. Between the cuts on
each row substitute a common underlying path.

* At entry follow the first row, so $`X`$ continues unchanged and
  $`Y`$ switches from $`b`$ to $`a`$.
* Before exit follow the second row, so $`Y`$ continues unchanged
  and $`X`$ switches from $`b`$ to $`a`$ at exit.

The recomputed edges meeting the two joins are in $`K_e`$ by its
construction. We specify the common portion in more detail.

First copy the expanded $`X`$ trajectory after the entry cut for
more than $`2h+2r`$ positions, keeping within the region whose
$`h`$-labels lie in $`\Lambda_i`$. Continue through the overlap graph
of $`\Lambda_i`$ for $`m`$ full passes and then at least $`h+2r`$ more
edges. This can start at the copied $`h`$-label because the graph
is strongly connected. At the other end use the reverse instruction
with the expanded $`Y`$ trajectory before exit and $`\Lambda_j`$.
The repeated pieces on the two sides of each marker leave enough
room for these copied trajectories, including their observed margins.

Join the free inner ends by a $`\Gamma`$ walk over $`K_e`$, using its
strong connectivity and keeping the buffers of both sets of passes.
Take a detour through every edge and every **entire interface path**
of the selected pairs in both directions of switching. If desired,
pass through a specified vertex with arbitrarily long repetitions
of a fixed nonempty closed walk on either side of it. There are no
constraints on any transfer alphabet at this interior vertex.

All the new edges on the two paths belong to $`K_e`$. On each row
the operation is confined to the two reset bands together with the
radius-$`r`$ changes at the cuts, still inside those bands. The full
passes on $`C_X,C_Y`$ established in the Ramsey block, with $`K_e`$
contained in both, show by the middle-factor lemma that membership
is unchanged. The witnessing blocks of distinct resets are disjoint.

Here is how to use the reset in the formal words. End the suspension
on the first row just before the entry cut, and begin the suspension
on the second row at the exit cut. This extends the first hidden
portion from $`H_i`$ into $`J_i`$, and the second one from $`H_j`$ back
into $`I_j`$. The first row now has its right guard on $`\Lambda_i`$
inside the initial common portion. All its labels through that guard
after $`H_i`$ lie in $`\Lambda_i`$, since it follows its old trajectory
and then the $`\Lambda_i`$ graph. The reverse holds on the second row
for the left guard of $`H_j`$.

Between entry and exit compare the actual $`h`$-labels. They agree
away from the cuts. Near a cut the two trajectories compare at every
required offset, including the extra $`r`$ underlying letters, by the
synchronously pumped marker pair and the common continuation.

On the exposed $`Y`$ portion before entry, only centers within $`h+r`$
of entry can have changed labels. They are above the corresponding
unspliced $`X`$ labels in $`\Lambda_i`$ by those same paired chunks.
On the exposed $`X`$ portion after exit the altered labels likewise
lie below the corresponding $`Y`$ labels in $`\Lambda_j`$. All other
comparisons with the exposed portions persist. Thus no transfer
between $`\Lambda_i`$ and $`\Lambda_j`$ was necessary.

## The formal comparison

Keep the original endpoints of each $`H_i`$ except where the reset
rule has moved them. On each row replace the list of observations in
each such interval by a list comparing with the opposite exposed
portion of $`E_i`$, choosing the $`\Lambda_i`$ witnesses separately
at its centers. Use the full exposed portion between the indicated
cuts, shortened as specified at a reset. It need not have the length
of the old physical interval. Keep the actual labels on the end
columns and the directly compared portions of the reset paths.

These lists compare everywhere. Each replacement is between $`m`$
full passes on $`\Lambda_i`$, and every old and new label from the
left passes through the right passes belongs to $`\Lambda_i`$. The
guard regions of distinct replacements on one row are disjoint.
The middle-factor lemma and concatenation therefore preserve ordinary
order-only rank $`m`$ on each row. This proves the proposition.
$`\square`$

# A common radius for positive comparisons on a forest

This concerns [positive-fragment membership](../README.md#positive-fragment-membership) with order, successor
and their structural complements. Write $`\mathcal C`$ for the positive
two-variable languages over $`\Sigma=2^P`$, $`P`$ finite. As in the
[Horn argument](horn.md), write $`x\le_{r,m} y`$ when every positive
two-variable order-only sentence of rank at most $`m`$ true on
$`D_r(x)`$ holds on $`D_r(y)`$. Padding carries the inside and outside
predicates of the [window encoding](successor-membership.md#window-encoding).

Let a finite directed graph have a regular language $`L_v`$ at each
vertex. Mark some vertices bounded, meaning
$`L_v\subseteq w_1^*\cdots w_s^*`$ for fixed nonempty words that
may depend on the vertex. We require **at least one bounded endpoint
on each edge**. No bound on degrees or on the number of directions
at one vertex is assumed.

**Theorem.** There is a computable $`R\ge1`$ such that the following
are equivalent.

* For every $`m\ge1`$ one can choose $`x_v\in L_v`$ simultaneously
  with $`x_u\le_{R,m} x_v`$ on every edge $`u\to v`$.
* For every $`h,m\ge1`$ one can choose $`x_v\in L_v`$ simultaneously
  with $`x_u\le_{h,m} x_v`$ on every edge $`u\to v`$.

For an oriented forest these conditions are decidable. Once $`R`$ is
known this follows by the
[tree synchronization and rank comparison](horn.md#checking-all-ranks),
using the vertex languages as guards and the actual edge directions.
For several components the choices are independent. We use only
the radius conclusion for graphs with undirected cycles.

## Covering and systems of implications

For a regular $`L`$ and regular $`Y_1,\ldots,Y_t`$, existence of a
finite cover of $`L`$ by members of $`\mathcal C`$, each disjoint from
at least one $`Y_i`$, is decidable if **$`L`$ is bounded or all the
$`Y_i`$ are bounded**. Use the star with center $`L`$ pointing to
the $`Y_i`$. At fixed $`h,m`$, the largest upward set for
$`\le_{h,m}`$ avoiding $`Y_i`$ consists of words not below any member
of $`Y_i`$. These upward sets are definable by the
[finite-class argument](horn.md#small-trees-of-implications).
Thus a simultaneous choice witnesses failure of covering by
upward sets at this pair of parameters. A finite cover has a
common radius and rank by the window translation, so absence of
a cover is exactly the second condition of the theorem.

More generally consider the [Horn systems](horn.md) with
unknowns in the unrestricted class $`\mathcal C`$, also allowing
the uniformly complemented variant. Suppose no unbounded guard
on a rule concluding $`K_i`$ can occur immediately below an
unbounded guard on a rule using $`K_i`$ as premise in a pruned
derivation tree. Then solvability is decidable. There are only
finitely many such trees to inspect. For any $`h,m`$, failure at
those parameters has one of these trees as a witness. The
comparisons only get stronger as $`h,m`$ increase, by projection
of windows. Hence failure at every pair is witnessed by a
**single** tree shape with rules fixed, by passing to an
unbounded subsequence of $`h=m`$. Apply the theorem to each tree,
reversing edges in the complemented case. These algorithms are
constructive in the positive case by enumeration. Boundedness
of a regular guard is decidable, for instance by the
[single-tape test](mapped-gap.md#special-cases).

## Preparing the graph

We prove the nontrivial implication. Subdivide any edge joining
two marked vertices by a new vertex carrying $`\Sigma^*`$, retaining
the direction. This preserves feasibility at every pair of parameters
by reflexivity and transitivity. Ignore isolated vertices after
checking nonemptiness, as empty languages are immediately decisive.
Thus we have stars about unmarked centers. A bounded vertex can
be a leaf of several stars. The center word will be shared exactly
within each star. For a bounded vertex its different occurrences
will yield words agreeing to the target rank on target windows.
Such words can be interchanged in all comparisons.

For each bounded vertex partition the exponent tuples of the
witnessing expression into finitely many products by fixing the
recognizing monoid image of each factor. Those tuples whose
product accepts give a finite union of expressions, each a list
of constant words and independent powers of fixed words. Indeed
the powers of each monoid element are eventually periodic, so
each exponent can be restricted to a singleton or an arithmetic
progression, splitting off its initial exponent. Remove empty
constant words. Membership in any remaining expression is preserved
by increasing the independent exponents. A bounding expression
can be found by regular inclusion and enumeration.

Fix the finite data for all these expressions together. We use the
[proof for one bounded input](bounded-separation.md) and specify
the changes needed for simultaneous witnesses. Two points need
care. The same physical center word can have different formal
comparisons on different edges. And preserving membership on
separate leaves would by itself give no agreement when a leaf
belongs to two stars.

Let $`e\ge1`$ be the total number of edges after subdivision,
$`s\ge1`$ an upper bound on the total number of factors in a choice
of one expression per leaf **occurrence**, and $`M_0`$ the maximum
size of a finite recognizing monoid for a center language, choosing
one per center. Use a common multiple $`\ell\ge1`$ of the lengths
of the constant words and the words being powered, taking one
if there are none.

Set $`c=1+\ell M_0^{1+2e}`$. Start with $`a_0\ge\ell`$ at least every
constant word length, and for $`0\le i\le s`$ put

```math
B_i=32(s+e+1)(a_i+c),\qquad a_{i+1}=100 B_i,\qquad
 R=1000 B_s+\ell .
```

Here $`R`$ is chosen just once. Given physical leaf words with chosen
factorizations, counting a shared leaf once per occurrence, some
interval $`(a_i,a_{i+1})`$ is free of all factor lengths. Use that
$`i`$ and put

```math
a=a_i,\quad B=B_i,\quad d=4B,\quad M=10d.
```

Each factor is short of length at most $`a`$, or long of length at
least $`100B`$. Only variable factors can be long. We will leave all
short factors unchanged. Every long factor will acquire many
additional copies of its word. Use the same factorization at all
occurrences of a leaf.

Fix the target $`h,m\ge1`$. An expansion now repeats a nonempty piece
using $`4(h+m+1)+1`$ copies in total. This is at least the multiplicity
used for one bounded input, and supplies extra copies for comparing
the long factors. Use raw chunks of length in $`[B,2B)`$. Permitted
cuts in a center chunk have the same residue modulo $`\ell`$ and
equal prefix products in its recognizing monoid. These are precisely
the one-input requirements with trivial product tests on leaves.
Use the [alphabet $`\Lambda(T)`$](bounded-separation.md#permitted-expansions-of-the-upper-row)
of all length-$`(2h+1)`$ factors of expanded pairs of successive raw
chunks starting at the center of a member of $`T`$, with these cuts
and multiplicity. All pairs fit since $`R>4B`$. We have
$`|\Lambda(T)|\le|\Sigma|^{2h+1}`$ for unpadded $`T`$.

## Common physical decompositions

Let $`C=2R(s+1)`$ and use an integer $`q`$ larger than

```math
100(e+s+1)(C+a_s+1)+m|\Sigma|^{2h+1}+m\ell+4h .
```

This bounds all pass requirements below for every choice of scale.
Take an ordinary order-only rank $`f`$ sufficient for the
[buffered decompositions](successor-membership.md#buffered-decompositions)
on the radius-$`R`$ alphabet with $`q`$ passes, using the maximum
over possible $`M`$. Include also the bound $`C+2q(2M+\ell)+4`$
for the [periodic decompositions](bounded-separation.md#preparing-the-two-rows).
The first condition of the theorem at a sufficiently large positive
rank supplies simultaneous physical words. On **each edge**, the
two encodings have formal companions respectively ordinary
rank-$`f`$ equivalent to them, with the companions comparable
pointwise in the indicated direction. Indeed take a positive
rank at least the ranks of separators of every pair of ordinary
rank-$`f`$ classes with no ordered representatives, as in the
[Horn rank comparison](horn.md#checking-all-ranks). Formal words
may differ between edges. By rank one their labels come from the
actual encodings.

Now choose the factorizations and the scale above. Regard a star
center as the upper row on each incident edge. For edges pointing
away from the center, complement all underlying letter bits on
both rows, preserving padding. This reverses the comparison and
acts by a permutation of window labels, preserving ordinary rank
equivalence. Measure all center products and choose all center
expansions in the **original** alphabet, transporting labels
through this permutation as needed. In particular, the physical
center word is the same for all comparisons before the permutation.

Use the same physical buffered decomposition of the center for
all its companions. This is possible since all the cuts at
each node in the cited proof are determined on the physical
word by deterministic first or last choices, with one fixed
enumeration. Success or failure of the cuts and the corresponding
companion cuts follow by the same rank splitting lemma, separately
on each edge. The recursive factors on the physical side therefore
agree as well. On each leaf use the periodic decomposition with
the phases of its factor words. Outside the $`C`$ possible exceptional
positions at endpoints and joins, every run of periodic windows
follows a single phase since overlap determines an $`\ell`$-periodic
continuation. There are at most $`C+1`$ periodic nodes, with no nesting.

Use [zone selection](successor-membership.md#selecting-disjoint-zones)
simultaneously on this star. Start an elected center zone with the
hole and $`e+2`$ innermost full passes on each side. Recurse in the
remaining passes. Use the ordinary two innermost passes at a leaf.
On any edge where two intersecting zones have neither alphabet
covered, release one pass at each of the two intersecting ends
as in that proof. The center release, and election in its released
pass, take place **on every edge of this star**, using the common
physical tree. The leaf release concerns just its own edge.

For completeness, in an offending intersection the zones must
strictly cross, since a complete formal pass inside the other
zone gives coverage. On that line, if the old intervals are
$`[a',b']`$ and $`[c',d']`$ with $`a'<c'\le b'<d'`$, the shortened
ends lie strictly before $`c'`$ and strictly after $`b'`$,
respectively. Later zones on a given side can only shrink or
occur inside earlier ones. Thus any later opposite zone crossing
the shortened first end must lie to the left of $`[c',d']`$ and
entirely within the original $`[a',b']`$. Its pass gives coverage
by the unchanged first alphabet. The other end is symmetric.
Consequently each end can cause a release only once per incident
edge, even if the other edges shrink it further. There are
finitely many syntax nodes. Every zone retains a full pass at
both ends, with at least $`q-e-2`$ full exterior passes on each
side. The copied buffers and separation of same-row zones are
unchanged.

Construct the two [edited rows](successor-membership.md#constructing-two-comparable-edited-words)
on each edge separately. Off its own zones the original physical
row is retained. Thus all edited center rows have **the same
exterior intervals**, indexed by the physical center, although
the edited zone lengths can differ. On each edge we have the
[one-input local comparisons](bounded-separation.md#preparing-the-two-rows)
for factors of length at most $`d`$. A pair of consecutive chunks
that meets an edited center zone lies below a witness pair read
from its center alphabet. At a leaf zone the pair lies above
a periodic witness pair. Each statement includes pairs across
the boundary. Only retained end passes, coverage at intersections
and copied buffers were used there. In particular all zones
and gaps between them on the same row still have length at
least $`M`$ on both the actual and edited rows.

## Common expansions

Reserve $`m`$ complete lists of $`\Lambda(T)`$ in the physical
exterior passes on either side of each center zone, as in the
[single-edge reservations](bounded-separation.md#reserving-upper-guard-occurrences).
Use one listed position per pass, a pair of raw chunks starting
there and prescribed permitted expansions. The same reservations
are used on every incident edge. Each listed position is in
the shared exterior, with the cited buffer clearances from
all center zones, endpoints and other reservations, including
in nested nodes. Thus each reserved pair, of length less than
$`d`$, has gaps of at least $`B`$ to the next pair and to the nearest
center zone boundary or word end.

When choosing a pair skip the pass if on **any** incident edge
the pair crosses a leaf zone or periodic node endpoint, crosses a
leaf factor boundary on the leaf exterior, or includes an exterior
position of a short leaf factor. These cuts and positions together
number at most $`4e(C+1)+2s+sa`$ on the incident edited lines.
Possible pairs in different passes of one guard are disjoint
since their starting positions are between the pass buffers.
Thus this bound suffices for skipped passes in the guard and is
covered by $`q`$ even after keeping the zone passes. Each chosen
pair on each edge falls either within an edited leaf zone or in
the retained exterior of one long factor.

If some physical word has length below $`B`$, all words in its
connected component have that length. Indeed take $`f>2B`$ as well,
so the rank equivalences copy such a word exactly and the formal
comparison propagates length. The actual comparisons then hold
letter by letter, which suffices at every radius and rank.
Leave those components unchanged. Elsewhere every edited line
has length at least $`B`$, since any present zone has length at
least $`M`$.

Partition the common center exterior into chunks, honoring all
reservations. Partition each edited center zone independently
on each edge. As in the
[simultaneous expansion](bounded-separation.md#simultaneous-expansion),
every intervening length is either zero or at least $`B`$, so one
may add a final remainder to the preceding chunk. For each pair
of successive chunks meeting a center zone on a given edge,
fix its witnessing raw pair on that edge. Reserved chunks do
not participate since they are far from center zones. Each
chunk participates in at most two comparisons per edge.

Use prescribed expansions in the reservations. For every other
chunk, take the following steps. In a common exterior chunk we
use all incident edges, and inside an edited center zone only
its own edge.

1. Find $`c`$ consecutive positions containing no short leaf
   exterior position and crossing no leaf factor boundary on
   the exterior or leaf zone or periodic node endpoint, in
   any row under consideration. On each row a chunk meets
   at most one zone boundary and two periodic node boundaries
   by spacing. Cutting at these and at the exterior factor
   boundaries leaves at most $`1+3e+2s`$ pieces. Each piece
   on each row lies in a leaf zone or in a single exterior
   factor. Discard those touching short exterior factors.
   At most $`sa`$ positions are discarded. The definition of
   $`B`$ now suffices.
2. At the cuts immediately before these positions record the
   residue modulo $`\ell`$ and at most $`1+2e`$ center monoid
   products from chunk starts. Include the edited center chunk
   itself and all its participating witness chunks, using the
   original center alphabet. There are at most $`c-1`$ records,
   so choose two equal ones. These cuts are permitted simultaneously
   on the chunk and on all those witnesses.
3. Expand at the same cuts on both edited rows of every
   participating edge. The repeated piece has length divisible
   by $`\ell`$. Thus it preserves all comparisons to leaf periodic
   factors. Comparisons to center witnesses are preserved by
   their permitted expansions. On each edge the two expanded
   edited rows remain comparable, since all duplications are
   simultaneous there.

On the physical center make these identical expansions throughout
the shared exterior. Partition each old physical zone into chunks
and expand them independently at permitted cuts, just once for
the star. The center monoid product is preserved. All physical
center chunks have received permitted expansions.

On each occurrence of a physical leaf reproduce all its edited
expansions outside its zones. By construction these change only
long factors and each adds whole periods in one factor, even
when the repeated piece starts away from phase zero. No expansion
straddles a periodic node endpoint. We also make the following
independent choice **inside** old physical leaf zones. In each
long factor that has received no expansion, repeat an interval
of $`\ell`$ consecutive positions entirely in this factor and
one such zone, with the stated multiplicity. Such an interval
exists. Otherwise the long factor could touch a zone in fewer
than $`\ell`$ positions only at either end, since each zone has
length at least $`M>\ell`$. Its exterior part would have length
at least $`100B-2\ell`$, hence would contain a full raw chunk on
the edited line, which was expanded there. This is a contradiction.
These extra repetitions preserve the node periods everywhere
and all the leaf words remain in their chosen expressions.

## Verifying the comparisons

On each edge the physical and edited expansions now coincide on
their respective exteriors. Each exterior gap between successive
zones on the same side contains a full expanded chunk, as do the
initial and final exteriors when there is a zone. The
[formal changes at the target radius](bounded-separation.md#formal-changes-at-the-target-radius)
apply with the following details.

* Enlarge each zone on each row by $`h`$ positions into its
  exterior on each side. Off these enlarged intervals the two
  descriptions on that row have identical radius-$`h`$ labels.
  Every label in an enlarged edited zone is supported in at most
  two neighboring expanded chunks. Extend to a pair if necessary.
  The raw pair meets the edited zone, since no duplicated piece
  straddles its boundary. Use the expanded comparison on the pair
  to select a formal label in $`\Lambda(T)`$ above the edited
  center label, or a periodic label below the edited leaf label.
  Hence replacing the enlarged physical zones by the selected
  lists gives two formal words in the required order.
* On a physical leaf every old periodic node remains periodic,
  including throughout its enlarged zone. The guards still give
  at least $`m`$ passes over all the periodic labels after losing
  $`h`$ positions at each end, by the bound on $`q`$.
* In a physical center node the reserved pairs give the required
  $`m`$ lists on each side of its enlarged zone. Every label between
  these lists belongs to $`\Lambda(T)`$ since all expansions of
  center chunks are permitted and the relevant raw pairs stay
  inside the node by buffer clearance. This includes pairs in
  unchanged descendants' physical regions with their prescribed
  or free expansions. Work ancestor before descendant, so earlier
  formal changes leave these guards intact. The exterior buffers
  contain entire expanded chunks.

The [middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence)
therefore give ordinary rank-$`m`$ equivalence between each formal
word and the corresponding physical radius-$`h`$ encoding. Restoring
the original alphabet on reversed edges yields the required positive
comparison along each edge with the common expanded center.

Finally all expanded occurrences of a given leaf agree through
ordinary rank $`m`$ on these windows. Short factors are unchanged,
and every long factor has at least $`4(h+m+1)`$ copies of its
word. In each long factor set aside the first and last $`h+1`$
copies. The windows in the intervening middle are a power of
a fixed sequence of periodic windows with at least $`2m`$ copies.
All windows outside these middles are identical in the corresponding
pieces. In particular a window centered in a set-aside stretch can
see into the middle, but sees the same periodic continuation since
the end phase is fixed. It cannot see through the middle.
The same middle-factor and concatenation lemmas give the agreement.
Choose any one expanded occurrence as the physical word of this
leaf. All incident positive comparisons survive this substitution.
This proves the radius assertion and the theorem. $`\square`$

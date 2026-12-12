# Positive successor separation with one bounded regular input

We study a separation variant of the [successor positive-fragment membership](../README.md#positive-fragment-membership)
for two automata with a restriction on one input. The structural
predicates are order and successor together with their complements.

We use the [window translation](successor-membership.md#window-encoding),
[buffered decompositions](successor-membership.md#buffered-decompositions),
[zone selection](successor-membership.md#selecting-disjoint-zones),
[comparable edited words](successor-membership.md#constructing-two-comparable-edited-words)
and [local verification](successor-membership.md#local-verification).
We also use the [rank-closure criterion](order.md#membership-and-separation)
and [middle-factor and concatenation lemmas](separation.md#approximating-ordinary-rank-equivalence).
The membership theorem itself is not needed.

**Proposition.** For regular languages $`X,Y\subseteq(2^P)^*`$, with $`P`$
finite, positive $`\mathrm{FO}^2[<,\mathrm{succ}]`$ separation is decidable
if at least one language is bounded. Here bounded means containment in
$`w_1^*\cdots w_n^*`$ for fixed nonempty words $`w_i`$. The input may be
promised bounded on one side without giving the words, since the
containment is testable and the lists of words can be enumerated.

Suppose $`X`$ is bounded, with such a list and $`n\ge 1`$. The case of
bounded $`Y`$ reduces to this one by interchanging the two languages and
complementing the bits of every letter. Indeed complementing a formula's
truth value as well as the bits, and then pushing negations to atoms,
preserves the logic and positivity.

Write $`\mu_X,\mu_Y`$ for recognizing morphisms to finite monoids $`M_X,M_Y`$.
Let $`\mathcal P`$ consist of the two-sided periodic sequences given by the
$`w_i`$ and all their shifts. Put

```math
\ell=\operatorname{lcm}_i |w_i|,\quad
c=1+\ell\, |M_X|^{1+|\mathcal P|}|M_Y|^3,\quad
B=16c,\quad d=4B,\quad M=10d,\quad R=10M+\ell.
```

The algorithm [tests positive order-only separation](separation.md#decision) of $`D_R(X)`$ from
$`D_R(Y)`$. These are regular since fixed-radius windows are computed
with finite memory and delay. Use the padded window alphabet and order
defined above. A separator pulls back to the required
one by the window translation.

Suppose henceforth that the order-only test finds no separator. Fix
arbitrarily a target radius $`h\ge1`$ and a target order-only rank $`m\ge1`$.
We will produce $`\tilde x\in X`$, $`\tilde y\in Y`$ and two formal words
$`F\le G`$ of radius-$`h`$ labels such that

```math
D_h(\tilde x)\equiv_m F,\qquad D_h(\tilde y)\equiv_m G.
```

Here equivalence is ordinary order-only two-variable rank equivalence.
This excludes every positive successor separator by window translation.
All constants below can depend on $`h,m`$, except the displayed cutoff
and its ingredients.

## Permitted expansions of the upper row

A chunk has raw length in $`[B,2B)`$. An expansion repeats one nonempty
subword in place, using $`2h+1`$ copies in total. For an upper chunk $`v`$
call cuts $`a<b`$ permitted if

* $`a=b\bmod\ell`$,
* $`\mu_Y(v[0,a))=\mu_Y(v[0,b))`$,
* for each phase $`z\in\mathcal P`$,
  $`\mu_X(z[0,a))=\mu_X(z[0,b))`$.

Thus expanding at these cuts preserves the product of $`v`$ and the
product of any lower periodic chunk expanded at the same cuts.
The periodic chunk still follows its phase, including its continuation
to the right. A permitted choice exists by counting the possible records
at cuts. All expanded chunks have length at least $`2h+1`$.

For any upper node alphabet $`T`$ of nonpadded radius-$`R`$ windows, let
$`\Lambda(T)`$ be the following finite set of radius-$`h`$ labels.
Take a pair of consecutive raw chunks whose concatenation occurs
starting at the central position of some member of $`T`$ and proceeding
rightward. Expand each chunk at arbitrary permitted cuts. Include
every length-$`(2h+1)`$ factor of the resulting pair. The bound $`R>d`$
allows the whole raw pair to be read in one window.

Choose $`q`$ sufficiently large. For definiteness put

```math
C=2R(n+1),\qquad
 q=20+10(C+n+1)+m|\Sigma|^{2h+1}+m\ell+4h,\qquad\Sigma=2^P.
```

We will reserve $`m`$ copies of each label in $`\Lambda(T)`$ in each of two
guards at a node, using a separate pass per copy. The other terms fund
unused passes at finitely many cuts and long periodic guards.

## Preparing the two rows

Take ordinary rank-closure witnesses as in the buffered decomposition at a
sufficiently high rank $`f`$. Thus $`x\in X,y\in Y`$ have formal companions
$`X_0\le Y_0`$ equivalent at rank $`f`$ to $`D_R(x),D_R(y)`$ respectively.
On the upper row use the cited buffered decomposition with $`M,q`$.

The lower row admits a particularly simple decomposition. Fix a
factorization of $`x`$ in $`w_1^*\cdots w_n^*`$. Call a radius-$`R`$ letter
exceptional if it does not come from $`\mathcal P`$. There are at most
$`C`$ exceptional positions, since a window not touching an end or a
block join is periodic. Consecutive nonexceptional windows follow
a single periodic sequence, because overlap on $`2R\ge\ell`$ positions
determines an $`\ell`$-periodic continuation uniquely.

Split the lower pair at successive first exceptional letters, which
are copied in full, and agree on the cuts by the first-occurrence
splitting lemma with the unary test for the exceptional set. This
uses at most $`C`$ ranks in addition to a spare rank to test absence and
a spare rank to identify the letter. In each intervening nonexceptional
run, try to copy $`q(2M+\ell)`$ positions from either end by repeated
first and last cuts. If this would exhaust the run, copy it entirely.
Otherwise the middle pair is over the set $`T`$ of all phase windows of
the run's period, by rank-one alphabet agreement. Each copied end is
$`q`$ passes of length $`2M+\ell`$ with $`M`$ buffers and a listing of all
of $`T`$ between the buffers. Repeated occurrences in the middle
$`\ell`$ positions cause no problem. Mark one for each member of $`T`$.
Only the existence of the listings is used after decomposition.
Call just these long runs with a hole the *lower periodic nodes*.
The short, fully copied runs are excluded. There is at most one such
node per run, and no nested lower nodes.
For $`f`$ take the maximum of the upper decomposition bound and
$`C+2q(2M+\ell)+4`$.

Use zone selection, shortening and the construction of the two comparable
edited words from the cited proof on these rows. These parts depend
only on full passes with interior listings, copied buffers, and recursion
in proper factors. They apply unchanged to the fully copied lower
passes just described. Denote the edited words by $`x_*,y_*`$. They have
a common line of underlying letters, and $`x_*\preceq y_*`$. Off its own
zones each row retains its actual physical word. For a zone write $`H`$
for its old physical word and $`K`$ for the corresponding edited interval.
Every zone and every gap between two same-row zones has length at
least $`M`$, both before and after editing. The exterior at either end
of a zone includes buffers of length $`M`$. At least $`q-2`$ exterior
full passes remain on each side in its node.

In particular the two conclusions of local verification apply with
factor length $`d`$ in place of the $`m`$ there. Every factor of $`K`$ of
length at most $`d`$ compares to a physical factor of its node, with
the replacement above the old factor on the lower row and below the
old factor on the upper row. The corresponding first and last $`d`$
letters of $`K,H`$ compare in the same direction. Consequently the same
local comparison holds for factors spanning a zone boundary, using the
actual adjacent exterior and the corresponding end of $`H`$. In every
case the witness factor lies inside the node. For the lower row it is
periodic. For the upper row it can be read from the center rightward
in a member of $`T`$ at the witness's starting position. These observations
use only $`d<M<R`$ in this part of the cited proof.

If there are no zones then $`x\preceq y`$ already, which suffices. Otherwise
the rest of the construction uses the common line of $`x_*,y_*`$.

## Reserving upper guard occurrences

For each upper zone node on $`T`$, fix for each member of $`\Lambda(T)`$
a realizing member of $`T`$, two raw chunks, their permitted cuts and
the desired center in the expanded pair. On either side of the zone use
successive exterior passes to install $`m`$ consecutive lists of all these
realizations, a separate pass per entry. Use the listed occurrence of the
realizing member of $`T`$ in that pass. Prescribe the two chunks starting
at this very position, with their given expansions.

Here are the spacing and avoidance details. Every such listed position
lies outside all upper zones and has at least $`M`$ positions of clearance
from them and the word ends. For a descendant zone in a recursive
factor this follows from its exterior passes. For the current or an
ancestor zone it follows from the pass buffers. Distinct listed positions
used in different passes of a node are separated by at least $`2M`$.
For disjoint nodes use the buffers inside them. For nested nodes the
ancestor's listed position lies outside the descendant's node and the
descendant's listed position has at least $`M`$ clearance inside it.
These separations persist on the edited line, where upper positions
outside upper zones are retained in order, with all intervening upper
zones still of length at least $`M`$. Hence the prescribed pairs, each of
length at most $`d`$, have gaps of at least $`B`$ from each other, the word
ends and the upper zone boundaries.

On the edited line mark all lower zone endpoints and all endpoints of
their lower periodic nodes. Also mark the original block joins of $`x`$
that are outside lower zones. These all have unambiguous positions
since lower exterior intervals are retained verbatim. There are at most
$`4(C+1)+n`$ marked cuts. Skip a pass if its chosen pair would cross a
marked cut. During selection in any one guard, even the possible pairs
in the skipped passes are disjoint. Each marked cut therefore costs at
most one pass there. Our choice of $`q`$ more than covers these losses.
Thus each prescribed pair either lies inside a lower zone or occurs
on an actual lower interval of a single block, with no marked cut
in its interior. In the second case any prescribed upper expansion
preserves the corresponding lower product when copied at the same cuts.

## Simultaneous expansion

Partition the edited line into chunks, retaining the prescribed pairs
and cutting at each upper zone boundary. This is possible by the gaps
just proved and the lower bounds on upper zones and their exterior
gaps. Divide any remaining stretch of length at least $`B`$ into chunks
of length $`B`$ with a final remainder added to the last one.

For every pair of adjacent chunks meeting an upper edited zone, choose
a raw upper witness for the whole pair by the local comparison above.
It dominates the pair of edited upper chunks and starts at the center
of some member of the zone alphabet. No pair can meet two upper zones.
Use the corresponding cut to divide the witness into two raw chunks.
Each edited chunk participates in at most two such comparisons.
No prescribed chunk participates, since it is farther than $`2B`$ from
the upper zones. For each adjacent pair meeting a lower edited zone
we likewise have a periodic word below the lower pair, without any
need to synchronize these witnesses across different pairs.

For a prescribed chunk perform exactly its prescribed expansion,
repeating the same positions in both edited rows. For each free chunk
choose two cuts as follows. First select a contiguous interval of
$`c`$ positions avoiding in its interior all lower zone and lower
periodic node endpoints. This is possible since a chunk has length
at least $`16c`$ and less than $`2B`$. It meets at most one lower zone
boundary by spacing. It meets at most two lower periodic node boundaries,
since these nodes are disjoint and each contains a zone of length
at least $`M`$. There is no need to avoid block joins in this step.

At the $`c`$ cuts immediately before the $`c`$ selected positions record

* the cut index modulo $`\ell`$ and the $`\mu_X`$ prefix products in all
  phases from the start of the chunk,
* the $`\mu_Y`$ prefix products from the respective chunk starts in
  the edited upper chunk and in each of its at most two chosen upper
  witness chunks,
* the $`\mu_X`$ prefix product in the edited lower row measured from
  the start of the selected interval.

There are at most $`c-1`$ different records. Repeat the piece between
two equally recorded cuts in both edited rows, always using $`2h+1`$
copies in total. The same two cuts are permitted on the edited upper
chunk and on each of its chosen upper witness chunks. Thus in every
upper comparison the expanded pair is still below the corresponding
expanded witness, whose two expansions are permitted. In every lower
comparison the expanded pair is still above a periodic factor, since
every repeated piece has length divisible by $`\ell`$. The edited rows
remain comparable to each other. Denote their expansions by $`x',y'`$.

We now define the actual physical words $`\tilde x,\tilde y`$. On each
row perform the same repetitions as in the corresponding edited row
on the exterior of its own zones. Every repetition is wholly in an
exterior interval or wholly in an edited zone by the choices of cuts.
Keep the original physical lower zones unchanged. Within each original
physical upper zone independently partition its old word into chunks
and expand each at any permitted cuts. These are the only changes to
the physical words.

All physical upper chunk products are preserved. On the lower exterior
the products are preserved by the last record for free chunks and the
periodic products for prescribed chunks. More explicitly, each repeated
piece in a free exterior interval preserves the product of its selected
$`c`$ positions, wholly on that exterior. These selected intervals lie in
different chunks. In a prescribed exterior chunk the entire chunk
product is preserved. Thus $`\tilde x\in X,\tilde y\in Y`$. Each lower
periodic node still follows its old period throughout. Indeed no repeated
piece straddles the node's ends and the repetitions inside it add
multiples of $`\ell`$ positions. On either row the physical and edited
exteriors remain identical. Every exterior gap separating two zones
now has length greater than $`2h`$ since it originally contained several
whole chunks of the edited line. The same holds between the first or
last zone and the respective end of the word.

## Formal changes at the target radius

Take $`D_h(\tilde x),D_h(\tilde y)`$, and on each row enlarge each
physical zone by $`h`$ exterior positions at both ends. Match it with
the edited zone in $`x'`$ or $`y'`$ enlarged the same way. The enlarged
intervals remain disjoint on each row. Outside them the actual
radius-$`h`$ labels agree exactly with those of the corresponding
edited expansion. Within them we prescribe formal replacements.

For a lower node use the alphabet of all length-$`(2h+1)`$ factors of its
periodic sequence. For an upper node use $`\Lambda(T)`$. Every label
of the enlarged edited zone admits a comparison with a label of this
alphabet, below the edited label on the lower side and above it on
the upper side. In fact its support touches the edited zone and lies
in one expanded chunk or two consecutive ones. In the one-chunk case
include a neighboring chunk as well. The corresponding raw pair meets
the raw edited zone, because expansion is by repetitions confined to
one side of every zone endpoint. Use the expanded comparisons just
proved and restrict to the given support. For the upper side the
witness pair with its permitted expansions is exactly one of the
choices allowed in $`\Lambda(T)`$. Replace the enlarged physical zone
by the resulting list of formal labels, of the enlarged edited length.
With all replacements made, the two resulting words $`F,G`$ satisfy

```math
F\le D_h(x')\le D_h(y')\le G.
```


It remains to prove preservation of ordinary rank $`m`$ under these formal
changes. In each lower periodic node the old enlarged zone has on
both sides at least $`m`$ full passes over the stated periodic alphabet,
and all labels between them belong to it. Indeed each original exterior
has at least $`q-2`$ full copied passes of length $`2M+\ell`$, the period
has been preserved, and even discarding $`h`$ positions at either end
leaves at least $`m\ell`$ consecutive positions.

For an upper node the prescribed pairs give $`m`$ lists of all members
of $`\Lambda(T)`$ on each side of its enlarged zone. Each designated
label is physically present since its support lies entirely inside
its expanded pair. The lists are outside the enlarged zone because
there are entire expanded chunks in the clearance gaps. Every label
from the first of the left lists through the last of the right lists
also belongs to $`\Lambda(T)`$. Its support lies in at most two adjacent
expanded physical upper chunks, with the raw pair inside the node,
by the clearance of the outer listed positions from the node ends.
All expansions on this physical row were permitted, including in any
nested descendant and in the old zone itself. The first raw position
of the pair carries a radius-$`R`$ window from $`T`$, exactly as required.
Absorb the intervening labels into the full passes. The alphabet is
nonempty, since the node contains raw chunk pairs centered at members
of $`T`$ and permitted expansions exist.

Make the formal replacements in ancestor-before-descendant order on
each row. Earlier changes leave the indicated guard bands of the
current node unmodified. In the upper row an ancestor's enlarged
zone cannot reach into a descendant node, since the latter lies
in a recursive factor outside the ancestor zone with the enclosing
pass's buffer between them. The buffer contains full expanded chunks.
For disjoint nodes it suffices that each enlarged zone stays inside
its own node. Lower nodes are disjoint. Thus the middle-factor lemma,
and concatenation on the untouched outside context, show that every
step preserves rank $`m`$. This proves the required equivalences and
the proposition. $`\square`$

## Limit of this argument

The lower phase factors have two uses. They make every permitted
upper expansion compatible with each lower local witness, and guarantee
that all but boundedly many lower cuts admit predetermined upper
guard expansions without changing the physical lower product.
For two arbitrary inputs neither property has been justified.

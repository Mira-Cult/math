# Improving the preservation bound over every fixed alphabet

**Theorem.** Put $`s=2^{|P|}\ge2`$ and $`q\ge2`$. In the order-only
signature of [order-only preservation](../README.md#order-only-preservation), every monotone language
$`L`$ of ordinary two-variable rank at most $`q`$ has a positive two-variable
definition of rank

```math
O_s(q^{2s-1}).
```

For one predicate this gives the [sharp cubic order](binary-upper.md).
For more predicates a gap remains to the
[lower bound](alphabet-lower.md).

The [original product cover](order.md#a-cover-at-fixed-quantifier-rank)
gives $`O_s(q^{2s})`$. We will partition each product into $`O_s(q^{s-2})`$
segments over at most two letters each. To save one factor of $`q`$ it
suffices to spend $`O(q^3)`$ quantifiers per pair of segments. Unlike
the binary theorem, the strings outside these two segments may use
many other letters. We use membership of concatenations at the cuts
to control which comparisons matter inside the segments.

## Segment cover

Over a current alphabet $`D`$ of size at least three, cut off successive
shortest prefixes containing all of $`D`$, until the suffix omits a
letter. If there are at least $`2q`$ full blocks, keep their first $`q`$
and last $`q`$ and replace the intervening string by $`D^*`$. Also keep
the suffix after the final full block. Otherwise keep everything.
Split each retained full block into its prefix omitting one letter
and its last letter. Recurse on the smaller alphabets of the pieces
and the final suffix. Keep singletons, omit empty pieces. Every star
has retained nonempty pieces on both sides, so distinct stars stay
separated by marks.

Stop at alphabet size two or one. The number of remaining segments
is $`O_s(q^{s-2})`$ by induction. For a segment of at least $`4q`$ runs,
keep the first $`2q`$ runs as one segment and the last $`2q`$ runs as
another. Put a star on its two letters between them. In each segment
replace a constant run of length at least $`16q`$ by $`8q`$ copies on
each side of a star on the same letter. Keep shorter runs in full.
All these replacements preserve ordinary rank-$`q`$ truth by the
[middle-factor lemma and concatenation](separation.md#approximating-ordinary-rank-equivalence).
Each segment now has $`O(q)`$ runs and $`O(q^2)`$ marks. Its internal
gaps are empty except for the homogeneous stars. The covers are
finite. The empty word separates from any nonempty product, in
either direction, at rank one.

## A constraint at the cuts

Fix an accepted product $`U`$ and a rejected product $`V`$ with marks
$`a_1,\ldots,a_m`$ and $`b_1,\ldots,b_n`$, and gap alphabets $`A_i`$ and
$`B_j`$ as in the [product lemma](order.md#separating-two-products).
Use the alignment graph on cuts $`(x,y)`$, meaning that $`x`$ lower
and $`y`$ upper marks have been consumed. Set $`U_{\le x}`$ to be the
prefix product ending with $`A_x^*`$ and $`V_{>y}`$ the suffix product
beginning with $`B_y^*`$. Define

```math
F(x,y)=1 \quad\Longleftrightarrow\quad
 \forall \alpha\in U_{\le x}\ \exists\beta\in V_{>y}
                     \quad\alpha\beta\in L.
```

Thus $`F(0,0)=0`$ and $`F(m,n)=1`$. A forward alignment step cannot
increase $`F`$. For example, if the next lower mark can be placed
against an upper gap letter and $`F`$ is one at the head, extend any
lower prefix by that mark, take the accepting suffix, then increase
the mark to the gap letter. This gives a suitable upper suffix at the
tail. An upper-only step can use a lower gap letter, then increase it
to the upper mark. A paired step works the same way.

More generally suppose $`x\le x'`$, $`y\le y'`$, $`F(x,y)=0`$ and
$`F(x',y')=1`$. Take intervening strings $`u,v`$ of the two products,
using the intervening marks and any legal gap pieces. There can be
no $`X,Y`$ with

```math
X\succeq u,\qquad Y\preceq v,\qquad X\equiv_q Y
                                                        \tag{1}
```

where the inequalities use pointwise inclusion at equal length and
the equivalence uses ordinary rank. Indeed choose a prefix $`\alpha`$
rejecting every upper suffix at the first cut. At the last cut the
prefix $`\alpha u`$ accepts some $`\beta`$. Then $`\alpha X\beta`$ is
accepted and $`\alpha Y\beta`$ rejected, by monotonicity and rejection
of $`\alpha v\beta`$. This contradicts concatenation and (1).

## Comparing two segments

A segment pair determines a rectangle of cuts including all four sides.
Only modify steps with at least one endpoint strictly inside that
rectangle. Every other step retains its original availability.
This convention assigns a modified step to just one rectangle. For
the local comparison omit all four exterior junction gaps, retaining
only internal gaps. An alignment step using a junction gap would
stay on the boundary. Thus this omission leaves all steps under
consideration available if originally available.

Count edges of the bipartite comparison relation between the lower
and upper segment alphabets. Modify just the following cases.

- If all pairs compare, the union $`c`$ of the lower letters lies
  between each compatible pair. Use intermediate alphabet $`\{c\}`$.
- If both alphabets have two letters with three compatible pairs,
  label them locally as $`a^0,a^1`$ and $`b^0,b^1`$ with only
  $`a^1\nsubseteq b^0`$. In these indices the comparison is binary order.
  Use $`c^0=a^0`$ and $`c^1=a^0\cup a^1`$. These are distinct. An
  intermediate binary index between two compared indices gives a
  letter between the corresponding labels. Lower marks may always
  be increased to their own intermediate label, and upper marks
  decreased to theirs.

In the three-edge case use a *virtual rectangle*. In the lower
segment compress every run of zeros of length at least $`4q`$ to
$`2q`$ copies on each side of a zero star, replacing any previous run
star. Do the same for upper ones. All other runs stay as they were.
In particular a lower one star and an upper zero star still have
$`8q`$ copies of their letter on either side. Project original cuts to
virtual cuts by erasing the excess marks, mapping each removed interval
to its star gap. For the complete comparison case take the identity
projection.

A source is a projected point on a low side (minimal row or column)
off the high sides, with some original preimage having $`F=0`$. A sink
is on a high side off the low sides with some preimage having $`F=1`$.
Only such boundary pairs can be joined by a forward crossing with
an interior vertex and an increase of $`F`$.

The obstruction (1) holds for intervening strings between any source
and sink in the virtual rectangle. To see why, at a projected cut the
ordinary rank-$`q`$ classes of lower segment prefixes including the
trailing internal gap are exactly those at any original preimage.
A run affected by the projection already has at least $`2q`$ retained
equal letters in the prefix before the erased part. Its current length
can therefore be changed in either direction above that threshold.
The same argument applies to upper suffixes including their leading
internal gap, using $`2q`$ retained letters after the erased part.

Specifically, choose $`\alpha`$ at the source preimage as for (1).
Replace its local part by an equivalent virtual prefix, keeping the
exterior prefix including the near junction gap fixed. Extend by the
proposed virtual lower intervening string. The result is equivalent to
a prefix at the chosen sink preimage. When it reaches the segment end
take the new trailing exterior gap empty. Choose $`\beta`$ there and
transfer it to an equivalent virtual suffix, keeping the exterior suffix
including the far junction gap fixed. Extend this to the left by the
virtual upper intervening string. Up to equivalence it is a suffix at
the source preimage, taking a new leading exterior gap empty if needed.
These arguments work also when one projected coordinate stays constant.
Apply the argument for (1) with the virtual prefix and suffix as contexts.

## Enlarging the graph

In the original virtual alignment graph a source prefix is a path
from any source, with letters chosen to realize it. A sink suffix
is defined dually. A realization is rich if an intermediate string on
the indicated alphabet factors into $`q`$ blocks each containing the
whole alphabet. Add a missing unit step exactly when both conditions
hold.

1. No source prefix reaches its tail, or some such prefix is rich.
2. No sink suffix starts at its head, or some such suffix is rich.

No enlarged path joins a source to a sink. An original path already
contradicts (1) by taking the same intermediate string twice. On a
path with added steps the original prefix before the first addition
can be replaced by a rich prefix, possibly changing the source.
Likewise take a rich suffix after the last addition, possibly changing
the sink. Fill the two middles independently with the unused marks
on their respective sides, mapped to their intermediate letters.
Between the rich flanks the middles agree through rank $`q`$, giving
(1) again. Consequently each step still missing has a reachable
tail with **no** rich source prefix, or else a head admitting a sink
suffix but **no** rich one.

Declare a step under consideration in the original rectangle available
if its projection is stationary or available virtually. Every originally
available step stays available. An erased mark becomes a gap letter
and strictly interior cuts stay strictly interior. Thus a projected
placement cannot require a suppressed exterior gap. A path in the
global enlarged graph would split at boundary points into single
boundary steps and crossings with interior vertices. Neither can
increase $`F`$ from zero to one, so no such path joins the two opposite
global corners.

## Counting separator moves

Use the [separator table](order.md#separating-two-products) with the
individual placement tests of the enlarged graph, as in the
[binary argument](binary-upper.md#enlarging-the-alignment-graph).
The absence of a global alignment path guarantees a separator path.
Use coordinates $`(x,y)=(i-1,j)`$ for the separator vertex $`(i,j)`$.
Rows increase southward and columns eastward. South and west are free.
The strict-comparison moves go southeast or northwest. Restore also
all the east and north moves allowed by the **original** table. They
give valid formulas. Each of these four directions costs one quantifier.

Choose a minimum-cost path, breaking ties first by fewest diagonals
crossing incompatible marks, then by length. It is simple and has no
such diagonal. A southeast move across $`a_{x+1}\nsubseteq b_{y+1}`$
can instead go east then south, and a northwest move across
$`a_x\nsubseteq b_y`$ can go north then west. No later charged origin
is weakly southwest of an earlier charged origin, since one could
reach it by free moves.

We bound the cost in each original segment rectangle separately.
Omit the possible first and last moves. Boundary origins cost $`O(q^2)`$
per rectangle by simplicity and the perimeter bound. There are also
$`O(q^2)`$ maximal stretches in the interior, since a unit step entering
it comes from the boundary.

Call a vertex with $`a_{x+1}\nsubseteq b_y`$ a *mismatch*. In particular
every charged east or north move ends at one. For each incompatible
pair of constant runs $`I,J`$ in our two segments, the mismatch vertices
$`(i-1,j)`$ with $`i\in I,j\in J`$ form a rectangle. Inside this smaller
rectangle the original east and north moves are available, since the
internal run gaps, if nonempty, contain only the respective incompatible
letters. Thus the cost from its first to last visit is at most
$`|I|+|J|=O(q)`$, by minimality. Discard this subpath, including the
visits themselves and any entering or leaving move. There are $`O(q^2)`$
run pairs, so this costs $`O(q^3)`$ and leaves $`O(q^2)`$ pieces in our
segment rectangle. Overlapping discards only reduce the bound.
Discard moves between boundary and interior as well at cost $`O(q^2)`$.

Within a remaining piece there are only free and diagonal moves.
Thus $`y-x`$ is nonincreasing, and the charged origins have distinct
$`x`$ and distinct $`y`$. A repetition of either coordinate would allow
a free shortcut.

If the relation has at most two compatible pairs and is incomplete,
each such piece costs $`O(q)`$. With no compatible pair no vertices
remain. With one edge or two sharing an endpoint, one coordinate must
stay in a single constant run. With two disjoint edges the compatible
pair cannot change. An axial step making such a change would touch a
mismatch, and a diagonal step would cross incompatible marks. This
gives $`O(q^3)`$ per such rectangle.

For a complete relation, every remaining charged diagonal requires
a missing single placement. Within a unit shift of its origin there
is thus an original prefix or suffix from or to a boundary which
admits no rich intermediate. Its length is less than $`q`$ by one-letter
richness. Only a margin of width $`O(q)`$ along the sides is relevant.
This costs $`O(q^3)`$ by the perimeter bound.

## Strips for three compatible pairs

Count remaining charged diagonal origins in a three-edge rectangle.
At a cut projecting to a lower zero star, a northwest move is
impossible because this star accepts both upper letters. A southeast
move is possible only at the last original row projecting to the
cut. Otherwise its lower single placement would project to a stationary
step. Dually at a cut projecting to an upper one star a southeast move
is impossible and a northwest move can occur only at the first original
column projecting there. Thus projection on these origins is injective.
Each missing single placement projects to a missing single placement
in the virtual graph. Its original step has an interior endpoint even
one index from a side.

Divide the virtual rows at lower zero stars $`g`$, separating $`x<g`$
from $`x\ge g`$. Divide the columns at upper one stars $`h`$, separating
$`y\le h`$ from $`y>h`$. Lift the row division just before the last
original preimage of $`g`$, the column division just after the first
original preimage of $`h`$. These divisions agree on the projected
origins by the preceding paragraph. There are $`O(q)`$ strips in each
direction. Each virtual row strip contains at most $`4q`$ consecutive lower zero
marks. Each virtual column strip contains at most $`4q`$ consecutive
upper one marks.

Over the whole chronological list of interior charged origins in
our rectangle, including those before the discards, the number of
strip changes is $`O(q)`$, even across excursions outside. An upper
division prevents eastward movement across it while the row lies
in the interior. This includes the restored east move because the
next upper mark is one, so the incompatible pair needed by that
move does not exist. In original coordinates, writing $`h`$ for the
lifted division, the pattern

```math
y>h,\quad y\le h,\quad y>h,\quad y\le h
```

is impossible. The eastward crossing between the middle two
occurrences must be charged at a row outside the interior. If below
it, there is a free shortcut from the first occurrence to the crossing.
If above it, there is a free shortcut from the crossing to the last
occurrence. The same argument rules out
$`x<g,\ x\ge g,\ x<g,\ x\ge g`$ at each lower division by using the
middle northward crossing. A restored north move cannot cross there
since the preceding lower mark is zero. Hence each division changes
sides only a bounded number of times.

Split the surviving pieces at strip changes. There are still $`O(q^2)`$
pieces. Within each piece the projected charged origins have distinct
row coordinates and distinct column coordinates, since each collapsed
coordinate has just one possible preimage for these moves. We can
therefore discard the projected origins within $`16q`$ of any side
of their strip rectangle at cost $`O(q^3)`$ in total.

## How many diagonals can occur?

For each remaining projected origin use its forbidden single placement.
Either its tail has a source prefix with no rich alternative, or its
head has a sink suffix with no rich alternative. These associated cuts
differ from the projected origins by a fixed translation in each of the
four cases (direction and prefix or suffix). Thus within each case they
are distinct. For a suffix read both strings and the path backwards,
exchanging sources and sinks. Richness and the quantifier over all
alternative realizations are preserved. We explain the prefix argument.

For an associated cut $`(x,y)`$ let $`g,h`$ be the low sides of its virtual
strip rectangle, including the dividing gap on each side of a strip.
Thus $`g`$ is a lower zero star or the start of the whole lower segment,
and $`h`$ is an upper one star or the start of the whole upper segment.
Follow an original virtual source prefix to $`(x,y)`$. Take its last
cut with either coordinate equal to the respective low side. Such a
cut exists by the source location and unit steps. Suppose it is
$`(g,z)`$ with $`z\ge h`$. For a last cut on the other side interchange
the two strings and complement their binary indices. This preserves
comparison, the gap rules and existence of rich binary intermediates.

Let $`i`$ be the first lower one after $`g`$. It occurs before $`x`$ by
the $`4q`$ bound on lower zeros and the discarded margins. This mark
must be paired with an upper one, say $`j`$. A lower single placement
would require an upper one star. No such star occurs after the last
boundary contact, and a single placement at that contact would keep
the upper coordinate on the boundary. From this pair through $`(x,y)`$
every step is paired.

- At the first single lower placement, the upper gap would have to
  be a zero star. Its $`8q`$ preceding upper zeros would all be after
  $`j`$. Thus they would have used $`8q`$ consecutive lower zero marks,
  which is impossible.
- At the first single upper placement, the lower gap would have to
  be a one star. Its $`8q`$ preceding lower ones are all at or after
  $`i`$, the first one after $`g`$. They would have used $`8q`$ consecutive
  upper ones, also impossible.

This gives a compatible diagonal with offset $`j-i`$. It has fewer than
$`2q`$ pairs with indices $`(0,1)`$ and each of its two substrings has fewer
than $`2q`$ runs. Otherwise alternating intermediate choices at such pairs
or the substring itself would supply $`q`$ full binary blocks.

If $`g`$ is internal, let $`m_g`$ be the smallest upper cut reachable at
row $`g`$ from any source in the original virtual graph. We have
$`m_g\le z`$. Starting with a path attaining this minimum, absorb every
upper mark from $`m_g+1`$ through $`z`$ against a lower zero in the star
at $`g`$. Then follow the chosen prefix from $`(g,z)`$ to $`(x,y)`$. Every
upper one strictly between $`m_g`$ and $`j`$ meets a lower zero. Indeed,
after leaving $`g`$ there is neither a lower one mark nor a lower one
star before $`i`$. If at least $`2q`$ such upper ones occurred, alternating
intermediate letters at them would supply a rich source prefix, which
was excluded. Thus $`j`$ is one of the first $`2q`$ upper ones after $`m_g`$.
This minimum depends only on the row division, independently of the
column strip or endpoint. Across **all** column strips the row strip
has just $`O(q)`$ possible diagonal offsets in this case. Multiplying by
its width and summing over rows gives $`O(q^3)`$.

If $`g`$ is the start of the segment, $`i`$ is fixed. For each $`j`$ keep the
longest diagonal from $`(i,j)`$ obtained above. All associated cuts on it
are counted by its length. Its lower zero runs and upper one runs have
length less than $`M=4q+1`$, since it stays within the strip pair. Apply
the [packing estimate](binary-upper.md#packing-prefixes-with-varying-lengths)
with this $`M`$. Its proof uses $`M=O(q)`$ for the variation bound and
$`M^2=O(qM)`$ for the discarded chunks, both still valid. Group upper
starts over the whole virtual segment into $`O(q)`$ bins of width $`M`$.
Each bin contributes $`O(qM)`$ total length. A bin can cross a strip
boundary since the hypotheses concern the individual comparisons.
This gives $`O(q^3)`$ once more.

Summing the cost over $`O_s(q^{2s-4})`$ segment pairs gives the claimed
bound. The [Boolean combination of product separators](order.md#separating-two-products)
does not increase the maximum rank.

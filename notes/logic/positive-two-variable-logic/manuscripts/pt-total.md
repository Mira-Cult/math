# Total maps with no blank

For [positive-fragment membership](../README.md#positive-fragment-membership) keep the nonempty sets,
eligible pairs and notation of [the overlapping set criterion](pt-overlap.md),
but require every window
to receive some letter of $`D`$. A *local* test compares the number
of occurrences of a single window to a positive integer threshold.
All collections of tests used to determine membership are finite.
All radii may be taken equal
by enlarging the smaller ones and forgetting outer positions.

Write $`E_{ik}=D\setminus(S_i\cup S_k)`$. For an eligible pair $`i<k`$
call an intermediate index $`t`$ left-admissible if $`S_t`$ contains
$`S_i`$ or $`E_{ik}`$, and right-admissible if it contains $`S_k`$ or
$`E_{ik}`$. Consider two conditions for every eligible pair.

1. Every intermediate index is left- or right-admissible.
2. The intermediate indices split into a left-admissible initial
   segment followed by a right-admissible final segment.

Either segment in the split may be empty. Then the following
classifications hold for order, successor and structural complements.

* For one total classification of one list, together with finitely many
  local tests, condition 1 ensures that every monotone language
  determined by the clipped count and these tests has a
  predicate-positive two-variable definition. Failure gives a
  monotone binary counterexample using just the presence test for
  the list and local presence tests.
* For any collection of total classifications of lists satisfying
  condition 2, the same conclusion holds for any finite collection
  of clipped counts. This includes arbitrary scattered pair tests.
  If a list fails condition 2 there is a monotone binary counterexample
  using its presence, one additional scattered pair presence test
  with a separate classification, and local presence tests.

The list $`\{a\},\{c,y\},\{a,x\},\{c\}`$ on $`D=\{a,c,x,y\}`$
satisfies 1 but fails 2. Adding a blank outside all sets makes
$`E_{ik}`$ never contained in an intermediate set, so conditions
1 and 2 become equivalent by the ordered repetition lemma of
[the criterion with a blank](pt-overlap.md).

## Condition 2 suffices

Use the guard, group and counting construction of [the criterion with a blank](pt-overlap.md).
Each of the $`K`$ intervals in each group has a window over $`A`$
entirely inside its initial $`b`$ block, as $`|b|\ge2r+1`$ and the
interval starts after its first $`r`$ letters.
Between successive marked indices $`i,k`$, an intermediate request
containing $`E_{ik}`$ can be satisfied by this window in either
endpoint group. Every image of $`A`$ belongs to $`E_{ik}`$ and the
classification is total. Thus the split in condition 2 allows
use of the left and right groups in order exactly as before.

## Condition 1 suffices for one classification

Write $`K=hd`$ as in [the counting argument](pt-overlap.md#sufficiency) and use the same common $`A`$-only
guards and the middle containing them and all the groups. The
letters of $`A`$ in this proof are actual window types. The $`x`$
groups are $`(b l c l)^K b l c`$ as in [the two-run proof](pt-two-runs.md#repeating-the-transitions). Use the same
$`y`$ groups as there but take the connecting walks $`W,W'`$ through
all edges of $`A`$. Each repeated interval in a $`y`$ group therefore
contains all window types of $`A`$ in addition to the corresponding
non-$`A`$ labels. Indeed the adjoining blocks $`b,c`$ buffer the walks.

We may put the groups of $`y`$ in any order. Replace all paths
between groups, and at the two exterior joins if necessary, by
suitable walks in $`A`$ between the required vertices. They exist by
strong connectivity. The block lengths and the unchanged incident
vertices give the same exterior windows and guards. Raising every
distinguished $`l`$ to its two identical neighbors' block gives a
valid all-$`A`$ interior. Its comparison with $`Z`$ in the bounded
test uses only the guards, for every tuple touching the middle
has all its middle requests met by $`A`$. Such requests can be moved
to the left guard. Hence every permuted $`y`$ is rejected and $`x`$
is accepted under the proposed violation. Local counts match up
to threshold regardless of the permutation.

Suppose some matching tuple in $`x`$ touches the middle. Then there
are at least $`h`$ such tuples in $`x`$. If every middle request meets
the image of $`A`$, use the guards. Otherwise some selected window
is outside $`A`$ and lies in a group of $`x`$. The windows in that
group centered after the first $`r`$ and before the last $`r`$ positions
form a factor of the periodic window sequence obtained from
$`(b l c l)^\infty`$, containing $`K`$ full periods. All non-$`A`$
windows of the group lie in this factor. Re-embed all selected
positions in that factor in $`h`$ disjoint batches of $`d`$ periods,
leaving all other positions fixed. For $`y`$ in original group order,
copy the positions of all marked requests (those missing $`A`$)
into their respective groups. All intervening requests can be met
in the group of the preceding mark using the walks through $`A`$,
and the initial and final requests can be met in the guards.
This supplies $`h`$ tuples in $`y`$ as well.

Now suppose no tuple in $`x`$ touches the middle. Let $`p,q`$ be the
greatest lengths of a prefix and a suffix of the list realizable
in the left and right exterior respectively. If $`p+q\ge n-1`$,
a tuple touching the middle in any $`y`$ would have some middle
index $`t`$ in $`[n-q,p+1]`$. Indeed its first middle index is at
most $`p+1`$ and its last at least $`n-q`$. The same window label
occurs in the middle of $`x`$, since the two middles have identical
sets of window labels. The exteriors supply the other $`n-1`$
positions around that index. This contradicts the assumption.

Assume $`p+q<n-1`$. Any tuple must realize the entire residual list
$`p+1,\ldots,n-q`$ in the middle. Mark in this list the indices
whose sets miss the image of $`A`$. There must be at least one
mark since otherwise $`x`$ realizes the residual list in the left
guard. No single group of $`x`$ can supply a window label for every
mark. If one did, its $`K`$ periods could supply the entire sublist
from first to last mark. For each intermediate index between
successive marks $`i,k`$, condition 1 gives the chosen window of
one endpoint or any group window lying in $`A`$, since the image
of $`A`$ lies in $`E_{ik}`$. The guards supply the other requests of
the residual list and the exteriors supply the fixed prefix and
suffix, again impossible.

Order the $`y`$ groups by increasing index of their first unsupported
mark, breaking ties arbitrarily. Support of a mark depends only
on the non-$`A`$ labels of the corresponding group and hence agrees
between $`x`$ and $`y`$. The current matched prefix of the sequence
of marks can never reach the first unsupported mark of the current
group after processing that group. Indeed it was shorter on entry
by induction and the ordering of the groups, and the group cannot
match that mark. Guard and connector labels do not match any mark.
Thus this $`y`$ has no tuple touching the middle either.

In both cases the count of the list agrees up to threshold and the
local counts agree. This contradicts the opposite decisions. The
same proof after complementing bits gives the other bounded test.

## Necessity of condition 1

If condition 1 fails at $`i<j<k`$, use the construction in [the necessity proof](pt-overlap.md#necessity),
assigning every blank position a fixed value from
$`E_{ik}\setminus S_j`$. The same endpoint and middle implications
apply, giving a counterexample.

## Necessity of condition 2

Failure gives eligible $`i<k`$, indices $`i<j\le l<k`$ and letters

```math
a\in S_i\setminus S_j,\qquad x\in E_{ik}\setminus S_j,
 \qquad c\in S_k\setminus S_l,\qquad y\in E_{ik}\setminus S_l.
```

Choose $`d_t\in S_t\cap E_{ik}`$ for every $`i<t<k`$. In particular
the list from $`i`$ through $`k`$ cannot occur in
$`\{a,x\}^*\{c,y\}^*`$, since $`j`$ would need the second part
and $`l`$ the first part.

Use four predicates $`u,v,b,c'`$ and valid letters

```math
U=\{u\},\quad V=\{v\},\quad
 H_0=\{u,b\},\quad H_1=\{u,c'\},\quad
 H_2=\{v,b\},\quad H_3=\{v,c'\},\quad Z=\{b,c'\}.
```

Accept immediately if some letter is contained in no valid letter. In
the remaining cases require every letter valid. Write phase one
for $`U,H_0,H_1`$ and phase two for $`V,H_2,H_3`$. Accept immediately
on any adjacent phase-two then phase-one positions, or adjacent
$`H_0,H_1`$ or $`H_2,H_3`$ in either order. Otherwise accept exactly
when all four contacts

```math
H_0,U\qquad H_1,U\qquad H_2,V\qquad H_3,V
```

occur as adjacencies in either order, and neither $`V,U`$ nor $`U,Z,V`$
occurs as a scattered subword.

This language is monotone. A valid letter can only rise to another
valid letter in its own phase, stay fixed or trigger the first
acceptance case. Under valid raises the immediate acceptance tests
persist and the two exclusions persist. In the last acceptance
case all $`U,V`$ occur in a single $`Z`$-free interval, because both
occur, all $`U`$ precede all $`V`$, and there is no scattered $`U,Z,V`$.
On this interval the phases occur in increasing order. The two
fixed witnesses $`H_0,H_1`$ belong to its first phase by adjacency
to $`U`$. After a raise with no automatic acceptance, the path between
them still stays in the first phase. Leaving the initial high run
and entering the final high run require a contact with $`U`$ each,
since opposite adjacent highs are excluded. The same reasoning
in the second phase preserves both contacts with $`V`$.

There is no positive two-variable definition, by the same window
argument as for [the three-predicate example](pt-counterexample.md#no-positive-separator-from-the-complement). Explicitly, for arbitrary $`r,m`$
let $`M=2r+1`$ and let $`A`$ consist of all length-$`M`$ words over
$`H_0,H_1,H_2,H_3,Z`$ avoiding the three automatic adjacency tests.
List the words with a $`Z`$ between consecutive ones and at each
end, obtaining $`W`$. Set

```math
P=Z^M W^m H_0^M,\qquad S=H_3^M W^m Z^M.
```

The accepted word $`P U^M H_1^M H_2^M V^M S`$ and the rejected
word $`P Z H_1^M H_2^M Z S`$ share the exterior windows away from
the last $`r`$ centers of $`P`$ and first $`r`$ centers of $`S`$.
The rejected middle windows all lie in $`A`$. Each accepted middle
window rises into $`A`$ by raising $`U`$ or $`V`$ to the adjacent high
in its phase, choosing either if neither high meets the window.
A single window cannot meet both flanking highs of either low run.
Increasing the middle labels independently gives a formal word
agreeing with the rejected encoding at ordinary order-only rank
$`m`$ by the two guards and middle-factor lemma. This contradicts
the window criterion.

Encode in binary as in [the arbitrary-shape encoding](pt-shapes.md#arbitrary-shapes), now using four data bits,
$`G=001111100\,0^{k-i-1}`$, and fixed zero exteriors of lengths $`i-1`$
and $`n-k`$. Require length at least $`(i-1)+|G|+(n-k)`$. On these
lengths accept immediately if any fixed exterior bit is raised.
In the interior the delimiter is five ones. Accept immediately if
there is a one at any offset $`-2,-1,5,6,\ldots,6+(k-i-1)`$ from a
delimiter start, or two distinct delimiter starts at distance less
than $`|G|+4`$. Otherwise require coverage at offsets $`[-2,|G|+1]`$
from delimiters. As before the fixed endpoint guards and this
coverage give exactly the code absent errors. Monotonicity,
local parsing and positive pullback apply with the new block lengths.

Use one separate scattered pair test to exclude $`V,U`$ by reading
the first data positions of these two types. For this pair use
a total map to three letters, assigning the third letter to all
positions outside these two classes. In the prescribed test
emit fixed witnesses in the exteriors as in [the criterion with a blank](pt-overlap.md). Emit $`x`$
throughout the initial guard. Each following data block and its
guard emit as follows.

* In phase one emit $`x`$ throughout except for $`a`$ at the first
  data position of each $`U`$.
* In phase two emit $`y`$ throughout except for $`c`$ at the first
  data position of each $`V`$.
* For $`Z`$ emit the list of $`d_t`$ in its guard and $`x`$ elsewhere.

These are total maps of sufficiently large windows, with any
values on unused window types. In the last acceptance case we
have the contacts, no immediate acceptance and no scattered $`V,U`$.
If there is a scattered $`U,Z,V`$, the displayed emissions and fixed
exteriors realize the list. Conversely if there is no such triple,
all $`U,V`$ are in a single $`Z`$-free interval with ordered phases.
The subtuple from $`i`$ through $`k`$ must lie inside the code, and its
endpoints can only come from $`U,V`$ because $`x,y,d_t`$ all lie in
$`E_{ik}`$. Between them all outputs are in
$`\{a,x\}^*\{c,y\}^*`$, where this subtuple is impossible.
This realizes the rule with the prescribed test, one further pair
test and local presence tests.

# Monotonicity on piecewise testable window languages gives positive three-variable formulas

For [positive-fragment membership](../README.md#positive-fragment-membership), use the
[window encoding](successor-membership.md#window-encoding)
with the same order on unary predicates. We consider languages
[piecewise testable on windows](pt-counterexample.md). The
third variable is sufficient for this whole class under monotonicity.

**Theorem.** Suppose $`P`$ is finite, $`\Sigma=2^P`$, and $`L`$ is a monotone
language of finite words over $`\Sigma`$. Suppose some $`r,k\ge1`$ suffice
to determine membership by the set of scattered subwords of length
at most $`k`$ of the padded radius-$`r`$ window word $`D_r(w)`$. Then $`L`$
is definable by a predicate-positive three-variable sentence with
order, successor and their structural complements.

The [binary example](pt-counterexample.md#one-predicate) requires
three variables. Thus the variable bound is sharp even for one predicate.

## Interval comparison

Write $`\Gamma`$ for the finite alphabet of windows, ordered by bit
inclusion at each offset and equality of padding patterns. Use unary
predicates for the bits and for both presence and absence of each
offset. This realizes the given comparison by inclusion of unary
predicate sets.

On words of window letters define a relation $`u\sqsubseteq_d v`$.
All pairs satisfy it at zero. At depth $`d+1`$ any position selected
in either word must have a reply in the other with lower letter
contained in upper letter, such that the respective prefixes strictly
before the two positions satisfy $`\sqsubseteq_d`$, as do the suffixes
strictly after them. The relations decrease with $`d`$. At positive
depth empty words require empty replies. Hence at depth at least
two a first or last position must be matched by a first or last one.

Failure at depth $`d\ge1`$ gives a positive order-only separator of
rank at most $`d`$ with just three variables, even for two intervals
specified by corresponding endpoints. For a lower choice with no
reply, quantify a position in the upper and lower intervals by a
single existential quantifier. For each possible upper answer take
a true lower bit missing at that answer, or an inductively separating
test of the relevant prefix or suffix. Conjoin all these tests inside
the quantifier. At the selected lower position all hold, and no upper
answer satisfies all of them. A failed upper choice instead uses a
universal quantifier with the disjunction of one such test for each
possible lower answer. It fails at the chosen upper position while
holding at every lower answer. Use true and false structural tests
for empty conjunctions and disjunctions. An interval quantifier uses
strict endpoint guards or their structural complements, omitting a
missing endpoint. Each recursive interval has at most two endpoints
and can rebind the unused variable. This proves the assertion.

For a fixed depth there are only finitely many equivalence classes
of sentences of this bounded rank on the finite signature and three
variables. Indeed, at each rank take the positive Boolean closure of
finitely many atoms and quantified representatives of the preceding
rank. Thus pairwise separation throughout $`D_r(L)`$ versus its opposite
$`D_r(\Sigma^*\setminus L)`$ at that rank gives one separator. For each lower word conjoin a finite set of representatives separating it from
all upper words, then take the disjunction of the finitely many resulting
conjunctions. Empty sides use constant truth or falsehood. A test on
windows translates to the original words by fixed successor shifts,
rebinding the other variable locally. In particular inside and outside
are both positive structural tests. It suffices to exclude
$`D_r(x)\sqsubseteq_d D_r(y)`$ with $`x\in L`$, $`y\notin L`$ at some fixed
depth.

## Splitting off recurrent intervals

An unpadded window is an edge from its prefix of length $`2r`$ to its
suffix of that length. Put

```math
V=\Sigma^{2r},\qquad N=1+|V|^2,\qquad
 q=k+2N+2,\qquad d=(2|\Gamma|+1)q+2N+3 .
```

Assume $`D_r(x)\sqsubseteq_d D_r(y)`$ for such an accepted and rejected
pair. Split recursively into intervals, starting with these whole
window words. At a nonempty pair of intervals let $`A,B`$ be their
respective actual alphabets. A pass over an alphabet means a word
containing every one of its letters.

If both intervals contain at least $`q`$ consecutive passes over their
respective alphabets, keep the pair as a recurrent leaf. If either
side fails, use that side to cut off greedy shortest full passes until
the remainder omits a letter. Select the last position of each pass
in order, at each step working in the remaining suffix and using the
interval relation to secure the reply. Retain these at most $`q-1`$
pairs of positions separately, with their comparable labels. Recurse
on all the intervening intervals. Each has a proper subalphabet on
the side of the split, since a greedy pass without its last letter
omits that letter. Empty intervals agree by the remaining depth and
need no further work. Thus $`|A|+|B|`$ strictly decreases and every
recurrent leaf retains depth at least $`2N+3`$. The retained individual
pairs and recurrent leaves occur in the same order on the two sides.

At a recurrent leaf all windows are unpadded, since a padded window
occurs at most once in a physical word. The edge graphs of $`A`$ and $`B`$
are each strongly connected on their incident vertices. Two passes
put every pair of edges in either order on a single walk. In the
paired graph take edges $`(a,b)`$ with $`a\in A,b\in B,a\le b`$, using
the two walk vertices in parallel. Denote projections by subscripts
$`0,1`$ for $`A,B`$ respectively. This paired graph need not be strongly
connected.

The first $`N`$ edges of the two intervals compare in order by successive
first choices, and likewise the last $`N`$ edges. Each paired path contains
a nonempty loop by the bound on vertices. Choose an entry loop $`C_-`$
in the first path and an exit loop $`C_+`$ in the last. Cut the two
intervals at the base just before this occurrence of $`C_-`$ and just
after this occurrence of $`C_+`$. The two middles are called the cores.
The positions outside them in this leaf compare pairwise in order.
Each core still contains at least $`k`$ full passes, since at most $`2N`$
positions were removed.

For every edge in either $`A`$ or $`B`$, choose an occurrence with at
least $`N`$ positions on either side in its interval using a middle
pass. The interval relation supplies a comparable matching occurrence.
Taking the last $`N`$ positions of the matched prefixes and the first
$`N`$ of the suffixes gives a paired walk containing the selected
edge in its specified projection. Each of its two flanks contains
a paired loop. We thus have a finite list of triples

```math
(C,H,D)
```

of paired walks, where $`C,D`$ are nonempty loops, $`H`$ runs from the
base of $`C`$ to the base of $`D`$, and the projected $`H`$'s together
visit every edge in $`A`$ and every edge in $`B`$. Use the selected
edges inside the $`H`$'s. Include also the triples $`(C_-,\epsilon,C_-)`$
and $`(C_+,\epsilon,C_+)`$, with the empty path at the indicated base.

## Two physical walks and two modifications

Within each core we construct new physical walks on the two respective
sides. The walk on side $`s`$ uses only its own alphabet ($`A`$ for
$`s=0`$, $`B`$ for $`s=1`$), joins the original endpoint vertices and
contains $`k`$ full passes. We then modify the **underlying center
letters** upwards on side zero and downwards on side one, without
changing length on either side. The two sides need not have equal
lengths.

Here are precise instructions. In a physical walk on side $`s`$ any
displayed loop $`C`$ is traversed in its projection $`C_s`$. During the
modification a whole traversal of this loop can emit the centers
of either $`C_0`$ or $`C_1`$. Both choices obey the required inequality
since the original paired edges compare. The same convention applies
to paired paths $`H`$. Put $`n=2r+1`$ and call $`C_j^n`$ a block of choice
$`j`$ at this loop. For any requested starting and ending choices
$`p,t\in\{0,1\}`$ one can use blocks of choices

```math
p,\ 1-p,\ p
```

and append a block of choice $`t`$ if $`t\ne p`$. This starts and ends
as required and switches in both directions. In the unmodified physical
walk all these blocks simply traverse $`C_s^n`$.

A tour visits each triple twice, once with desired path choice
$`j=0`$ and once with $`j=1`$. Each visit on side $`s`$ has three steps.

1. Traverse $`C`$ with the block rule from choice $`s`$ to choice $`j`$.
2. Traverse $`H_s`$, emitting the centers of $`H_j`$ in the modification.
3. Traverse $`D`$ with the block rule from choice $`j`$ to choice $`s`$.

Use $`k`$ tours. Connect successive visits and tours by arbitrary
paths in the single projected graph $`A`$ or $`B`$ as appropriate,
leaving those paths unchanged. These connectors exist by strong
connectivity. At the start of the core put the entry loop $`C_-`$
with the block rule from choice zero to $`s`$, then connect to the
first tour. At the end connect to $`C_+`$ and use its block rule from
$`s`$ to zero. Thus the physical walks have the required endpoints.
The beginning and end of each modified core follow the lower
projection for at least $`2r+1`$ positions.

Off all cores keep the physical words unchanged. In the modifications
keep the lower center letters on **both** sides there, possible by
the preceding positional comparisons. Denote the physical words by
$`x_0,y_0`$ and the modifications by $`x',y'`$, so

```math
x_0\preceq x',\qquad y'\preceq y_0 .
```

The physical replacements are valid window walks with the original
endpoint vertices, so their prescribed labels are exactly the
encodings of $`x_0,y_0`$. Every physical tour contains all edges of its
side by the list of $`H`$'s. A word on $`A`$ with $`k`$ full passes has
every scattered word over $`A`$ of length at most $`k`$. Thus its set
of such words is independent of the choice of the walk. Equality
of sets of scattered words up to length $`k`$ is preserved under
concatenation by splitting the subsequence at the join. The physical
replacements therefore give $`x_0\in L`$ and $`y_0\notin L`$.

## Comparing the modified cores

For any one core, form an alphabet $`T`$ from $`A\cup B`$ by adjoining
all windows crossing a switch of blocks of opposite choices on any
of the listed loops, at its specified base and in either direction.
Use $`n`$ copies on either side to define each such switch.

All window labels of either modified core belong to $`T`$. Away from
the switches, trajectories are genuine projected walks. In particular
the choices agree at the two ends of a projected $`H`$ and agree with
the single-side connectors. A window crossing a switch meets just
one switch and is one of the indicated extra labels by the lengths
of the blocks. At an outer core boundary both modifications follow
the lower physical word for at least $`2r+1`$ letters inside the core
as well as the unchanged lower letters outside. If another core is
nearby, it has the same property. Hence exterior labels agree exactly
across the two modified words, and the boundary windows of each core
itself are the corresponding lower labels. This applies to the
padding at word ends as well.

Every modified tour on either side contains every member of $`T`$.
It contains the labels of each $`H_0,H_1`$ because the adjoining blocks
of those same choices supply the required neighborhoods. This gives
$`A\cup B`$. Every listed loop occurs with both kinds of switch inside
the tour, including the entry and exit loops by their extra triples.
Thus the modified cores on both sides have the same scattered words
through length $`k`$, by their $`k`$ tours. Together with the equal
exterior labels this gives equal such tests on $`D_r(x')`$ and
$`D_r(y')`$. This contradicts monotonicity and the physical membership
values. This proves the theorem. $`\square`$

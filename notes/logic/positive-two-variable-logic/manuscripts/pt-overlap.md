# A sharp test for arbitrary overlapping labels

For [positive-fragment membership](../README.md#positive-fragment-membership) we characterize the lists of
sets for which positivity is preserved under all ways of classifying
the windows of a word. This generalizes the
[two-run boundary](pt-shapes.md) to overlapping sets.

Fix a finite alphabet $`D`$ and a list $`S_1,\ldots,S_n`$ of nonempty
subsets of $`D`$. A test on a padded radius-$`r`$ window word uses a
map from its window letters to $`D`$ or a blank outside all the sets.
It counts increasing tuples whose $`i`$th position has image in $`S_i`$.
The map can be chosen separately for each test. A list containing
an empty set can be ignored since its count is identically zero.

Call $`i<k`$ eligible if

```math
S_t\setminus(S_i\cup S_k)\ne\varnothing
                         \qquad(i\lt t\lt k).
```

Consider the following condition on the list.

```math
\text{For every eligible }i\lt k\text{ and }i\lt j\lt k,\qquad
          S_i\subseteq S_j\quad\text{or}\quad S_k\subseteq S_j.\qquad\text{(*)}
```


**Theorem.** For any finite collection of lists satisfying $`(*)`$,
any finite predicate alphabet, any fixed radius and any choices of
maps, every monotone language determined by their counts truncated at
arbitrary finite thresholds is predicate-positive two-variable
definable with order, successor and their structural complements.
This includes arbitrary local threshold tests.

Conversely, given a single list failing $`(*)`$, there is a monotone
binary language with no such definition, determined by the presence
of individual windows and one presence test for that list at a fixed
radius with one choice of map.

Thus $`(*)`$ is exact when varying the window classifications and
allowing local presence tests. It need not be necessary for a particular
classification. The interval condition of [the earlier test](pt-two-runs.md) implies $`(*)`$
since then no nonconsecutive pair is eligible. The list
$`\{a\},\{a,b\},\{a\}`$ satisfies $`(*)`$ but fails that interval condition.

## Ordered repetition

Assume $`(*)`$. For every eligible $`i<k`$ there is a split $`i\le s<k`$
such that

```math
S_i\subseteq S_j\quad(i\lt j\le s),\qquad
       S_k\subseteq S_j\quad(s\lt j\lt k).
```

Otherwise there exist $`i<j\le l<k`$ with
$`S_i\nsubseteq S_j`$ and $`S_k\nsubseteq S_l`$.
By $`(*)`$, $`j<l`$ and $`S_i\subseteq S_l`$. Let $`t`$ be greatest in
$`[i,j)`$ and $`u`$ least in $`(j,l]`$ with $`S_t,S_u\subseteq S_l`$,
respectively. Both sets contain $`S_i`$. Indeed each is either $`S_i`$
itself or an intermediate set of $`i,k`$ that cannot contain $`S_k`$.
Every set strictly between $`t,u`$ has an element outside $`S_l`$,
so $`t,u`$ are eligible. Applying $`(*)`$ at $`j`$ gives
$`S_i\subseteq S_j`$, a contradiction.

## Sufficiency

Use the ordinary-rank and loop constructions of [the two-run proof](pt-two-runs.md), with
$`h`$ the largest threshold, $`d`$ the largest list length and $`K=hd`$. We may include a single
local test at threshold one to make the collection nonempty.
The counting argument there can use the following form of the
common guards. Split off the final $`K`$ passes on $`A`$ from the common
prefix and the first $`K`$ passes on $`A`$ from the common suffix,
including any remaining $`A`$-letters between them and the groups.
The guards so obtained are entirely over $`A`$, as follows from the
cuts in the first and last chunks of [the local threshold argument](ltt-preservation.md#a-sequence-of-loops). Call the
whole region comprising these guards and the groups the middle.
The two exteriors are now the pieces *outside* the guards.

Tuples using only the exteriors contribute identically. If a tuple
uses the middle on either side, its indices there are consecutive.
Keep its exterior positions. Among the middle indices, mark those
whose sets miss the image of $`A`$. If none is marked, reproduce all
middle indices using successive passes of the left guard.
Otherwise reproduce the indices before the first mark in the left
guard and those after the last mark in the right guard. Every
marked position belongs to a group and uses a window label outside
$`A`$. Retain that label and its group on both sides.

Two consecutive marked indices $`i<k`$ are eligible, since each
intervening set meets the image of $`A`$, which misses both endpoint
sets. The split above allows the intervening positions to be supplied
by copies of the selected window label at $`i`$ in its own group
followed by copies of the selected label at $`k`$ in its own group.
This works also for two marks in a single group. The assigned group
indices are weakly increasing throughout. Use successive common
intervals of each group to realize all its requested labels in order.
The guard passes and group intervals admit $`h`$ disjoint batches of
$`d`$ each, so this gives $`h`$ distinct tuples on each side.

The same comparison applies when both interiors consist only of
$`A`$-windows, as in the comparison after raising. It also applies
after complementing bits by composing the maps with that relabeling.
Thus the bounded tests follow exactly as in [the two-run proof](pt-two-runs.md#repeating-the-transitions).

## Necessity

Take eligible $`i<k`$ and $`i<j<k`$ violating $`(*)`$. Choose

```math
a\in S_i\setminus S_j,\qquad c\in S_k\setminus S_j,
     \qquad d_t\in S_t\setminus(S_i\cup S_k)\quad(i\lt t\lt k).
```

Use the binary construction for [arbitrary shapes](pt-shapes.md#arbitrary-shapes),
with $`i-1`$ initial and $`n-k`$ final fixed zero positions and $`k-i-1`$
extra zeros per guard. At the initial and final positions emit fixed
witnesses for $`S_1,\ldots,S_{i-1}`$ and $`S_{k+1},\ldots,S_n`$,
respectively. At the first two data positions of each $`L`$ emit $`a,c`$.
In the guard after each $`Z`$ emit $`d_{i+1},\ldots,d_{k-1}`$ in order.
All other positions emit blank. These assignments come from a single
map of windows of sufficiently large fixed radius by the same local
parsing as in that construction.

The subtuple from $`i`$ through $`k`$ must lie inside the code by the
number of positions preceding and following it. Its endpoints must
come from $`L`$ triples, because all $`Z`$ emissions miss both endpoint
sets. Its $`j`$th position must come from a $`Z`$, because $`a,c`$ miss
$`S_j`$. Thus a scattered $`L,Z,L`$ is necessary, and conversely a
scattered $`L,Z,L`$ together with the fixed exterior realizes the
entire list. This includes $`a=c`$. The one presence test therefore
implements exactly the exclusion in the binary counterexample.
All remaining tests are local. Monotonicity and failure of a positive
two-variable definition are unchanged.

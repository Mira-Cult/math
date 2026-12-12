# A sharp upper bound for one predicate

**Theorem.** In the order-only signature of [order-only preservation](../README.md#order-only-preservation)
with one predicate, every monotone language of ordinary two-variable rank
$`q\ge2`$ has a positive two-variable definition of rank $`O(q^3)`$. The
[lower bound](binary-lower.md) shows this order is optimal.

The [general construction](order.md#separating-two-products) separates
pairs of products with $`O(q^2)`$ marked letters each, giving rank $`O(q^4)`$
in this case. To save a factor of $`q`$, we allow extra steps in the graph
that tries to align two products. This removes moves from the graph that
constructs a separator. Each remaining move must be close to an end or
witnessed by a long diagonal alignment with few mismatches. A packing
argument bounds the total length of the relevant diagonals.

## A product cover by runs

Use letters $`0<1`$. Call a binary word rich if it factors into $`q`$
blocks each containing both letters. If $`X,Y`$ are rich, then $`XUY`$ and
$`XVY`$ agree on ordinary two-variable sentences of rank at most $`q`$ for
any binary words $`U,V`$. This is the
[middle-factor lemma](separation.md#approximating-ordinary-rank-equivalence).
Over a one-letter alphabet the same lemma and concatenation allow us
to replace any constant run of length at least $`2q`$ by one of any other
length at least $`2q`$ in any context.

Cover accepted words by lower products and rejected words by upper
products. For at least $`4q`$ runs keep the first and last $`2q`$ runs
and put an arbitrary binary star between them. Otherwise keep all
runs. This preserves ordinary rank-$`q`$ truth by richness. In the
retained runs proceed as follows.

- In the lower word, replace each zero run of length at least $`2q`$
  by $`q`$ zero marks, a zero star and $`q`$ zero marks. Do the same for
  one runs in the upper word with ones throughout.
- In the lower word, use the same rule for one runs with threshold
  $`8q`$ and $`4q`$ one marks on either side. Do the same for zero runs in
  the upper word with zeros throughout.
- Keep every shorter run as individual marks.

In both products a star means an arbitrary word on the indicated
alphabet, including the empty word. Each product stays on its original
side by the two rank facts above. These covers are finite.

Fix a lower product with marks $`a_1,\ldots,a_m`$ and gap alphabets
$`A_0,\ldots,A_m`$, and an upper product with $`b_1,\ldots,b_n`$ and
$`B_0,\ldots,B_n`$. Use empty gap alphabets where there is no star.
Thus $`m,n=O(q^2)`$ with only $`O(q)`$ nonempty gaps. A lower gap is
*universal* when it contains zero, an upper gap when it contains one.
Cut the row indices $`1,\ldots,m`$ after each universal lower gap index
and the column indices $`1,\ldots,n`$ after each universal upper gap
index to form strips. Put $`M=2q+1`$. In each row strip, consecutive
lower zero marks have length less than $`M`$. In each column strip
the same holds for upper one marks.

## Enlarging the alignment graph

At a cut $`(x,y)`$ we have consumed $`x`$ lower and $`y`$ upper marks. An
original step may consume a lower mark against a letter of the current
upper gap, an upper mark against a letter of the current lower gap, or
both next marks together. In every case the lower letter must be at
most the upper one. On a path choose the actual letters for all steps.
Call this realization *thin* if no string pointwise between its two
strings is rich. For a prefix or suffix path we use just the strings of
that path.

For each missing unit horizontal, vertical or diagonal forward step,
add it when **both** of the following hold in the original graph.

- No path from $`(0,0)`$ to its tail has a thin realization.
- No path from its head to $`(m,n)`$ has a thin realization.

The enlarged graph has no path from start to end. An original path
would contradict monotonicity. On a path using added steps, the
original portion before the first addition and the original portion
after the last each allow a rich intermediate string, say $`X,Y`$.
Fill the unused middles on the two sides independently by the remaining
markers, writing these strings as $`U,V`$. Pieces in a shared gap can
be concatenated. Thus $`XUY`$ is above an accepted word of the lower
product and $`XVY`$ below a rejected word of the upper one. Monotonicity
and agreement on rank-$`q`$ sentences contradict each other.

Now use the [separator table](order.md#separating-two-products).
Test whether each single placement or paired placement is available by
consulting the **enlarged** graph at its indicated cut. In particular
the weak-comparison moves require both the single and the corresponding
paired placement to be missing. Every forbidden step was originally
forbidden, so all resulting formulas are valid. If no terminal vertex
were reachable, the construction by the maximum reachable columns
$`k_i`$ in the separation lemma would give an enlarged alignment path.
Indeed its first rule uses just the single placements from the initial
row. The second takes a paired step when $`k_i<k_{i+1}`$ and the pair
is available, and otherwise forces a single step. The third requires
only that each remaining upper mark can be placed singly. The same
maximality arguments use only these individual availability tests.
Thus a separator path exists.

Moves south or west are free. All other moves cost one quantifier.
Choose a path of minimum cost, breaking ties by length. Among the
origins of charged moves at most the first is on the starting boundary,
since a later visit would allow restarting there. At any other charged
origin $`(i,j)`$, with $`1\le i\le m`$, $`1\le j\le n`$, one of the following
single placements is forbidden.

```math
(i-1,j)\longrightarrow(i,j),\qquad
 (i-1,j-1)\longrightarrow(i-1,j).
```

Consequently there is a thin original prefix ending at its tail or a
thin original suffix starting at its head. Assign one such witness,
giving four possible cases. In each case the associated cut is a fixed
translate of the charged origin.

## Occupied rectangles

A separator path cannot go north across a universal lower gap or east
across a universal upper gap, since the corresponding single placement
is available. Thus it visits only $`O(q)`$ rectangles formed by a row
strip and a column strip, moving monotonically through the strip
indices. Also, after a charged origin $`(i,j)`$ no later charged origin
$`(i',j')`$ satisfies $`i'\ge i`$ and $`j'\le j`$. Otherwise one could
replace the intervening part by free moves.

In a rectangle with interior charged origins take the span from their
least to greatest row index inclusive, and similarly for columns.
The occupied row spans are pairwise disjoint across rectangles, as are
the occupied column spans. Indeed, for two rectangles in the same row
strip visited in succession, the second has strictly smaller columns
throughout, forcing strictly smaller rows as well by the free moves.
The column argument is symmetric. In particular the sums of the two
kinds of spans are at most $`m`$ and $`n`$ respectively.

## A cyclic expansion fact

For a positive integer $`p`$, in $`G=\mathbb Z/p\mathbb Z`$ let $`0,1\in S`$. Whenever $`X\ne\varnothing`$
and $`X+S\ne G`$ we have

```math
|X+S|-|X|\ge |S|/2.
```

To prove this, minimize the difference $`b`$ over eligible $`X`$, breaking
ties by least $`|X|`$. For $`Y=G\setminus(X+S)`$ the set $`-Y+S`$ avoids
$`-X`$. Hence $`-Y`$ is eligible with difference at most $`b`$, so equality
holds and $`|Y|\ge|X|`$. For a translate $`X'`$ overlapping $`X`$ put
$`I=X\cap X'`$, $`U=X\cup X'`$. We have

```math
|I+S|+|U+S|\le 2(|X|+b).
```

If $`U+S=G`$, then $`|I+S|\le |X|+b-|Y|\le b`$, contradicting the
eligibility of $`I`$. Otherwise both differences are at least $`b`$, so $`I`$
attains the minimum and equals $`X`$. Thus overlapping translates coincide.
Translate $`X`$ to contain zero. Each of its elements then translates $`X`$
to itself, making it a subgroup. Since $`S`$ generates $`G`$ and contains
zero, $`S`$ meets $`h\ge2`$ cosets of this proper subgroup. This gives
$`b=(h-1)|X|\ge |S|/2`$, as claimed.

## Packing prefixes with varying lengths

Fix a binary lower string and a binary upper string. Compare prefixes
of the lower string to substrings of the upper string starting at distinct
positions in a bin of $`M`$ consecutive indices. The lengths $`L_t`$ may differ.
For each comparison suppose that the lower substring is pointwise below
the upper one with fewer than $`2q`$ mismatches, each has fewer than $`2q`$
runs, lower zero runs have length less than $`M`$, and upper one runs have
length less than $`M`$. Then

```math
\sum_t L_t = O(qM).
```


Choose a longest comparison, of length $`L`$, and index the upper string
relative to its start so that this comparison is $`A[i]\le B[i]`$ on
$`1\le i\le L`$. Write $`t`$ for each start's signed shift relative to that
start. Thus $`|t|<M`$ and $`A[i]\le B[i+t]`$ for $`1\le i\le L_t`$.
Write $`C=\{i\in[1,L]: A[i]\ne B[i]\}`$. We have $`|C|<2q`$.
Every run of $`A[1..L]`$ has length less than $`M`$, by the bound on its
zero runs and containment of each one run in an upper one run.
In particular $`L\le 2qM`$.

Consider nonnegative shifts and nonpositive shifts separately, including
zero each time. Write $`\sigma\in\{1,-1\}`$ for the chosen direction.
Partition $`[1,L]`$ into consecutive full chunks of length $`6M`$ and a final
remainder. For every full chunk $`[a,b]`$ after the first, let

```math
T=\{t: \sigma t\ge0,\ L_t\ge b\},\qquad
   k=|T|,\qquad p=\max_{t\in T}|t|.
```

The integer $`p`$ is nonincreasing from chunk to chunk. For $`p=0`$ we
have $`k=1`$. Suppose $`p>0`$, and charge this chunk

```math
c=|C\cap[a,b]|,\qquad v=\sum_{j=a}^b |A[j]-A[j-p]|.
```

Split as much of the chunk as possible from the left into whole blocks
of $`p`$ positions. For each block $`i`$ write $`X_i,Y_i\subseteq G`$ for
the residues of the ones of $`A,B`$, respectively, using the same absolute
indices modulo $`p`$. Let $`e`$ be the sum over the blocks of the counts of
cyclic transitions within their $`B`$ strings, zero for a constant block.
We claim

```math
k-1\le 2(c+v+e).
```


Numbering positions locally from one, chunk positions $`2M+1,\dots,3M`$
contain a lower one and an upper
zero. These positions and their shifts by up to $`p`$ in either direction
lie in the whole blocks. Take $`i`$ to be the block containing this lower
one, so $`X_i\ne\varnothing`$. For $`\bar T`$ the residues of $`T`$,

```math
X_i+\bar T\subseteq Y_i\cup Y_{i+\sigma}.
```

Indeed each shift stays in block $`i`$ or enters its indicated neighbor.
The zero shift gives $`X_i\subseteq Y_i`$.
The union contains at most $`c+v`$ residues outside $`X_i`$, by the
discrepancies in the two blocks and the differences between their lower
strings. Enlarging this union by adjoining its translate by one introduces
at most $`e`$ more residues. Hence for $`S=\bar T+\{0,1\}`$ we have
$`|X_i+S|-|X_i|\le c+v+e`$.

At the upper zero $`z`$, each $`A[z-t]`$ for $`t\in T`$ is zero. These positions
give $`k-1`$ distinct residues, since only shifts zero and $`\sigma p`$ coincide
modulo $`p`$. At most $`v`$ of these residues belong to $`X_i`$. Each such
residue would require a change between neighboring lower blocks somewhere
along the way to block $`i`$, charged by $`v`$. Thus if $`X_i+S=G`$ its
expansion is at least $`k-1-v`$. Otherwise the cyclic expansion fact gives
expansion at least $`|S|/2\ge(k-1)/2`$. This proves the claim in either case,
including $`p=1`$.

It remains to show that the charges across chunks sum to $`O(q)`$.
Clearly $`\sum c<2q`$. Each cyclic transition count is at most twice the
number of ordinary transitions inside that block. The blocks are disjoint,
so $`\sum e<4q`$. For the variation put

```math
P_p(s)=\sum_{j=s-p+1}^s A[j],\qquad
    \Delta=P_p(b)-P_p(a-1)=\sum_{j=a}^b(A[j]-A[j-p]).
```

Only chunks with $`p>0`$ are needed. Because the successive $`p`$ are
nonincreasing, the sum of these $`\Delta`$ has absolute value at most $`M`$.
Indeed adjacent boundary terms at $`s`$ leave
$`0\le P_p(s)-P_{p'}(s)\le p-p'`$ for the next $`p'\le p`$, and the
two end terms are bounded by their respective lengths.

For positive shifts, $`A[j-p]>A[j]`$ forces $`j\in C`$, since
$`A[j-p]\le B[j]`$. Here $`j-p\ge1`$ because we skipped the first chunk.
Thus $`v\le\Delta+2c`$. For negative shifts, $`A[j]>A[j-p]`$ forces
$`j-p\in C`$ by $`A[j]\le B[j-p]`$, so $`v`$ is at most $`-\Delta`$ plus
twice the number of these charged positions. They are distinct across
all chunks since $`j-p`$ increases strictly as $`j`$ increases.
In both cases $`\sum v\le M+2|C|`$.

There are $`O(q)`$ full chunks, so $`\sum k=O(q)`$ for each direction,
counting also chunks with $`p=0`$. For each shift the omitted first chunk
and its own final partial chunk account for at most $`12M`$ positions.
There are at most $`M`$ shifts in the bin. This proves the packing estimate.
Swapping and complementing the strings gives the fixed-upper version.

## Charging diagonals

Use the four cases from the [alignment construction](#enlarging-the-alignment-graph).
Count the first charged origin separately. In every occupied strip
rectangle ignore the charged origins within distance $`8M`$ of any side.
There are $`O(q^3)`$ ignored origins in total by the disjoint occupied
row and column spans and $`m,n=O(q^2)`$. In each rectangle trim $`4M`$
indices off each side and regard the remaining rectangle as a set of
cuts. For every nonignored origin $`(i,j)`$ its associated cut
$`(\alpha,\beta)`$ in the chosen case is inside the trimmed rectangle.
The cut differs from the origin by a fixed translation in that case.

For a thin prefix, follow its alignment backwards from the associated
cut until reaching the low row or low column of the trimmed rectangle.
Each traversed step must consume both marks. In fact at any cut in the
trimmed rectangle there are at least $`4q`$ steps available backwards.
They may leave the trimmed rectangle but the $`4M`$ margin keeps them
inside the original row and column strips.
If the last one consumes only a lower mark, the upper gap there must
be a zero star with $`4q`$ upper zeros on its left. In the last $`4q`$
steps every consumed upper mark and every letter from an upper gap
is zero, since no universal gap is reached. No lower gap can supply a
zero there. Hence all $`4q`$ steps consume consecutive lower zero marks,
impossible in the strip. The other unmatched case is symmetric.
For a thin suffix follow the alignment forwards to the high row or
column, using right padding. The same conclusion holds.

This gives a diagonal segment of compatible mark pairs with fewer than
$`2q`$ mismatches and fewer than $`2q`$ runs in each substring. Otherwise
alternating choices at mismatches or a substring itself would give a
rich intermediate word. Every lower zero run and upper one run is
shorter than $`M`$ by the strip construction.

Fix the rectangle, case and boundary side reached, breaking corner ties
consistently. For suffixes read the marker strings backwards. For a
column boundary swap and complement the two strings. We now have
segments beginning at a fixed row and different column starts.
For each diagonal keep the longest such segment. Every charged origin
in this class on that diagonal is accounted for by one of its positions,
since the cut translation is fixed, all lengths are positive, and a
minimum-cost path never repeats a charged origin. Group the starting
columns into bins of $`M`$. The packing estimate bounds the sum of lengths
in each bin by $`O(qM)`$.

The starting index along the boundary is a translate of $`j-i`$ or $`i-j`$.
Thus all these starts fit in an interval of length at most the sum of
the occupied row and column spans plus one. The number of bins across
all rectangles and constantly many cases and boundary sides is
$`O(q+(m+n)/M)=O(q)`$. This gives $`O(q^3)`$ charged moves altogether.
Combining the finite product separators by Boolean operations does not
increase the maximum rank.

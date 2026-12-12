# Nested rank amplification on a three-letter chain

On the ordered alphabet $`0<b<1`$, with tests for the upward closed
letter sets and with order alone, there are monotone languages of
ordinary two-variable rank $`O(r)`$ requiring positive two-variable
rank $`\Omega(r^5)`$. Thus the exponent $`2s-1`$ for the
[fixed-alphabet upper bound](alphabet-upper.md) is attained at
$`s=3`$ for this chain. The upper proof applies verbatim on the chain,
where all the indicated joins exist. This is an auxiliary ordered
alphabet, not itself a Boolean cube. It embeds in the two-predicate
alphabet by a monotone retraction, where the bound of order five
was already known by [another construction](alphabet-lower.md).

The proof uses the [two-table criterion](exact-cut-rank.md).
That proof applies to a chain using the tests $`D_i`$ and $`E_j`$
for letters at least the lower label and strictly above the upper
label respectively. We give the details because in the construction
the times spent in two different comparisons multiply.

## Inner words

Take $`r\ge100`$ integral, and put

```math
d=2r+1,\quad p=8r,\quad k=4r+1,\quad L=dp+5,\quad R_0=r^3 .
```

Use words over $`b,1`$ with centers at positions $`3+jp`$ starting
at $`j=0`$. An ordinary center is a single $`1`$. A strong center has
five consecutive ones centered there. All other letters are $`b`$.

* The pattern $`P`$ has length $`L`$, centers $`0,\ldots,d`$, and only
  its first and last centers strong.
* The weaker pattern $`Q`$ of the same length replaces each strong
  center by just three centered ones.
* The text $`B`$ has length $`L+kp`$, centers $`0,\ldots,d+k`$, and
  precisely its even centers strong.

The text $`B`$ has no occurrence of $`Q`$, where only the required
ones must be present. Indeed the two triples must occur at strong
centers and the displacement from those centers is at most one.
Their distance $`dp`$ cannot be an even multiple of $`p`$ up to this
error.

For $`X=P,Q`$ all rank-$`R_0`$ positive sentences transfer from
$`b^i X b^j`$ to $`b^{i'} B b^{j'}`$ whenever the four padding lengths
are at least $`2R_0`$. By the [middle-factor and concatenation
lemmas](separation.md#approximating-ordinary-rank-equivalence)
we can make all paddings equal to $`U=24R_0+64`$. It suffices by
monotonicity to use $`P`$. This is the response proof of
[binary-lower.md](binary-lower.md#response-intervals) with $`b`$ as
the smaller letter. For completeness use shifts $`0,s_h,s_h+1,k`$
in periods on four successive ranges of lower positions, with

```math
s_h=2\lfloor h/r^2\rfloor,\qquad
 C_h=U-12-6h,\qquad
 T_h=U+L-12-6(h\bmod r^2),\qquad 0\le h\lt R_0 ,
```

cut after $`C_h,T_h,N-h`$ for the lower length $`N=2U+L`$.
Use $`f_h(x)=x`$ plus the indicated shift times $`p`$, and
$`g_h(x)=N+kp+1-f_h(N+1-x)`$. Relate position pairs with
$`f_h(x)\le y\le g_h(x)`$ and compatible labels.

The full end groups of five land at even indices, also when
continuing a shift through the next six positions. Indeed the
first two cuts stay at least six away from those groups. Interior
ones use only a center. The words are palindromes. The endpoint
maps are increasing and the intervals nested, as the two main
cuts retreat six positions per rank except for restarts when the
middle shifts increase by two. On the first and last $`h`$ positions
the maps agree. In between their shifts differ by at least three
periods, with $`f_h(h+1)=h+1`$ and $`g_h(N-h)=N-h+kp`$. Thus
$`f_h(x)\le g_h(x-1)+1`$ with $`g_h(0)=0`$, and
$`f_h(z+5)\le g_h(z-1)`$ at every lower one. Also
$`f_{h-1}(x+1)\le f_h(x)+1`$ for $`h\ge1,x<N`$. If the letter at
$`x+1`$ is one, $`f_{h-1}(x+j)\le f_h(x)+j`$ and the two letters at
$`x+j`$ and $`f_h(x)+j`$ compare for $`1\le j\le6`$. This uses the
same cutoff estimates, since the last cutoff is far away.
A failed comparison always has a lower $`b`$ within the next five
positions. These are exactly the hypotheses of the
[coverage and response argument](binary-lower.md#order-and-label-preservation)
with six and five in place of four and three. This proves the
transfer.

## Outer words

Define

```math
R=\lfloor r^2 R_0/100\rfloor,\qquad T=100R,\qquad
 Z=1 b^T B b^T 1 .
```

An upper gap with center $`X=P`$ or $`Q`$ is

```math
Y(X)=(b^T Z)^{128} b^T X b^T (Z b^T)^{128}.
```

Write $`G=1+|Y(X)|`$ and $`H=(G-1-L)/2`$. Thus the corresponding
lower gap $`b^H X b^H`$ is obtained by retaining the central $`X`$
and making every other letter $`b`$. A blank lower gap is $`b^{G-1}`$.

Put

```math
m=20r+2,\qquad n=16r+2,\qquad I=2T,\qquad J=I+8rG .
```

Form $`u`$ with $`m+1`$ zero positions $`c_i=I+1+iG`$, $`0\le i\le m`$,
placing $`b^I`$ at the two ends. Number its $`m`$ gaps from zero,
so gap $`i`$ follows $`c_i`$. The first and last $`6r`$ gaps are blank.
The $`8r+2`$ active gaps at indices $`6r,\ldots,14r+1`$ have centers
$`Q`$ except that the first and last have centers $`P`$.

Form $`v`$ with $`n+1`$ zeros $`w_j=J+1+jG`$, $`0\le j\le n`$, placing
$`1^J`$ at the two ends. Its $`n`$ gaps, numbered from zero, are $`Y(P)`$
at even indices and $`Y(Q)`$ at odd indices. Write $`N=|u|,M=|v|`$
from now on. Thus $`M-N=12rG`$.

## Ordinary definition

Reject if there are more than $`m+1`$ zeros. Otherwise assign the
zeros in increasing order to distinct indices from $`0,\ldots,m`$.
Accept if there is such an assignment meeting the following rule.
The intervals between consecutive zeros and at the two ends must
each pass a test. Assign to such an interval, in order, the active
patterns in the corresponding range of lower gaps. Thus between
assigned indices $`i,i'`$ take the active gaps in $`[i,i')`$, before
index $`i`$ those in $`[0,i)`$, and after index $`i'`$ those in $`[i',m)`$.
When there are no zeros all patterns go to the only interval.

An interval passes if it has more than $`10000r`$ ones or contains
disjoint ordered occurrences of its assigned patterns. An occurrence
requires just the indicated ones at the indicated relative distances
and we may ignore the two outside $`b`$'s of $`Q`$, one at each end.
In particular all required one positions of one pattern must be
strictly before all those of the next. This rule is monotone.
A deleted zero merges its two intervals. The demands concatenate,
and either an excess of ones persists or all the occurrences persist.
Increasing any other labels can only help as well.

Ordinary rank $`O(r)`$ suffices. Count and name the zeros by ordinal
number, and take a disjunction over their number and assignment.
Each interval has a unary guard of rank $`O(r)`$. Within it count
and name the ones through the cutoff as in
[binary-lower.md](binary-lower.md#the-language). In the bounded
case guess their ordinal indices for the required ones of each
pattern. Test order and exact distances for consecutive required
ones within each pattern by nested strict moves. Each tested distance
is $`O(r)`$. Relativizing these tests to the interval adds $`O(r)`$
in rank. All guesses are finite disjunctions.

The identity assignment accepts $`u`$. No assignment accepts $`v`$.
It can omit only $`4r`$ lower indices, so every active gap is assigned
to an interior interval. Each such interval has fewer than $`10000r`$
ones. An occurrence needs triples of ones $`dp`$ apart, and therefore
must use the central pattern of the interval. Distinct copies of
$`B`$, the central pattern and the extra single ones are separated
by at least $`T>L`$, and $`B`$ itself has no such occurrence. At
most one disjoint pattern therefore fits per interval, and a $`P`$
needs an even interval index. The active gaps are consecutive and
must occupy consecutive intervals, since the assignment of zeros
is strictly increasing. Their endpoints would have even indices
differing by $`8r+1`$, which is impossible.

## Paths and a crossing estimate

Use the distance table on cuts of $`u,v`$. A paid southeast move
advances the lower coordinate $`x`$ by one and goes to the first
compatible upper position after $`y`$. A paid northwest move retreats
the upper coordinate by one and goes just before the last compatible
lower position at most $`x`$. South and west unit steps are free.
For tracking columns interpolate a southeast jump by unit east
steps over the incompatible positions, followed by the southeast
unit step itself. Charge only the last step. The intermediate points
are used only for tracking the path. In particular a column with
letter $`1`$ cannot be skipped by a southeast jump.

Consider any path of cost at most $`R`$. We claim that any portion
going from a column at most $`w_j`$ to a column at least $`w_{j+4r}`$
costs at least $`r R_0`$ for $`0\le j\le n-4r`$. We also allow endpoints
in the interpolation. The proof applies to the reversed words too.

First examine the crossing of a copy of $`Z`$ from the column of
its first $`1`$ to the column of its last $`1`$. Use a subpath between
the last visit to the first column before first reaching the last
one, and that first arrival. This stays between the two columns.
We use such crossings only when fully inside a portion of the path,
so both ends are genuine vertices. Write $`x`$ for the lower cut.
At every northwest step here $`x`$ decreases by at most six, since
there are at most five consecutive lower ones and the upper letter
is nonzero. Total retreat is at most $`6R`$.

If the crossing costs less than $`R_0`$, the lower coordinate must
advance by at least $`G/2`$ from its start to its end. Indeed find
the first and last southeast moves using a lower one. They exist
since other southeast moves advance the column by only one here,
and $`T>R`$. The first starts at most $`R`$ columns from the start
and the last ends at most $`R`$ columns from the end. If these moves
use lower ones from different active gaps, the second gap is later
by the retreat bound. In this case the net advance is at least
$`G-L-12R\ge G/2`$.

If instead they use the same active gap $`i`$, the subpath from the
origin of the first through the endpoint of the last stays in rows
$`c_i,\ldots,c_{i+1}-1`$, by the retreat bound and $`H>6R+L`$.
Let $`y_0,y_1`$ be its initial and final columns. Trim at the first
arrival at $`y_1`$, which cannot be skipped since its letter is $`1`$.
Before this arrival begin at the last southeast move going from
a column at most $`y_0`$ to a column greater than $`y_0`$. Change
that move's origin column to $`y_0`$. Its selected upper position
remains the first compatible one, since the original move skipped
all intervening positions. The trimmed path now stays in columns
$`[y_0,y_1]`$. Read it in the two-table criterion on just that lower
gap and the upper letters $`y_0+1`$ through $`y_1`$. All moves are legal
since their selected positions remain present.
The path starts on the left and
reaches the right side with a nonempty remaining lower suffix.
Its unary formula, existentially quantified, separates these two
words at rank at most $`R_0`$. But the lower word is $`b^H X b^H`$,
and the upper is $`B`$ with at least $`T-R`$ copies of $`b`$ on each
side, possibly with a final $`1`$. The inner transfer still holds
by increasing the final letter if necessary. This is impossible,
proving the net advance estimate.

We next bound the effect of northwest jumps from zero columns
$`w_i`$. List all visits to these columns, including interpolated
ones, and group successive visits to the same zero column until
a different zero column is visited. Over the portion from the
first visit of a group through its last visit, including the
departure northwest from that last visit if there is one, the
net loss in $`x`$ is at most $`2G`$.

Here are details. Every northwest step except from a zero column
decreases $`x`$ by at most six. A northwest jump from $`w_i`$ lands
at $`(c_a-1,w_i-1)`$ for the last lower zero $`c_a`$ at or before
its origin, a decrease at most $`G`$ as $`I<G`$. The indices $`a`$
of these jumps are nondecreasing within the group. For consecutive
jumps suppose otherwise. Between the landing $`(c_a-1,w_i-1)`$
of the first and the origin of the next, the final row would be
less than $`c_a`$. Thus all intervening rows are within $`6R+1`$
of $`c_a`$ by the bound on northwest retreat. The lower letters
there are $`b`$ except for the zero at $`c_a`$. Throughout these steps
we have

```math
y\le w_i+x-c_a .
```

This holds at the landing. South, west and unit diagonals preserve
it. Northwest steps in this region are unit steps. An interpolated
east step can only go from $`w_i-1`$ to $`w_i`$, as no other zero
column is visited. The bound then gives $`x\ge c_a-1`$ and
$`x=c_a-1`$ is impossible since the next lower zero matches the
upper zero. Thus the bound persists, excluding the proposed next
jump. It follows that all the jumps of the group together, with
the portions between them, lose at most $`G`$ from the first jump
origin to the last landing. Adding the remaining retreat gives
the claimed $`2G`$ estimate.

Take the part from a visit to $`w_j`$ through a subsequent visit to
$`w_{j+4r}`$, trimming to these visits. Let $`U,D`$ count changes of
zero column in the increasing and decreasing directions in the
grouped list. The changes are unit changes of index, so
$`U-D=4r`$. There are $`U+D+1`$ groups. Between successive groups there
are no other northwest jumps, and each increasing change crosses
all $`256`$ copies of $`Z`$ in that upper gap. Their selected crossings
are disjoint. If $`E`$ of these crossings have cost at least $`R_0`$,
the total net advance in $`x`$ on the trimmed part is at least

```math
(256U-E)G/2 -2G(U+D+1)-6R .
```

The last term bounds all other northwest retreats outside the
groups. Since $`x\in[0,N]`$, $`N<(20r+4)G`$ and $`U\ge4r`$, this
implies $`E\ge r`$. This proves the crossing estimate.

## Many traversals are compulsory

For $`2r\le h\le6r`$ define the offset

```math
s_h=J-I+(h-6r)G=(2r+h)G .
```

At this offset all lower positions compare to their translates
except inside one of the two distinguished active gaps. Indeed
every upper zero matches a lower zero, and each active gap numbered
$`6r+l`$ matches upper gap $`h+l`$. Blank gaps compare everywhere
and the upper exterior pads are full. The central $`Q`$ fits either
choice. One distinguished $`P`$ meets a $`Q`$, the other a $`P`$, because
$`8r+1`$ is odd. The location of the only possible mismatches therefore
alternates between the two distinguished centers with $`h`$.

A path changing $`y-x`$ from at most $`s_h`$ to greater than $`s_h`$
must cross at one of these mismatches. For a southeast jump this
is immediate on the first interpolated east step from equality,
which skips the incompatible position paired to lower $`x+1`$.
For a northwest jump from $`(x,y)`$ the paired lower position
$`y-s_h\le x`$ must be skipped, so it too is a mismatch. Its index
is positive since a jump bringing the difference above $`s_h`$
is assumed. In each case the crossing column is within one unit
of an upper central pattern. Distinct values of $`h`$ cannot be
crossed in a single jump at these mismatch locations. A northwest
jump crossing there is at a nonzero column and has length at most
six. A southeast jump cannot skip a whole central pattern or two
separated mismatch locations, since every upper one stops it.

Write $`d_*(x,y)`$ for the table distance, to distinguish it from
the inner parameter $`d`$. We obtain

```math
d_*(x,y)>R\quad\text{if } x\lt c_m,\quad y-x>5rG .
                                                               \tag{1}
```

Indeed the left starts have nonpositive difference. A path of cost
at most $`R`$ from the bottom reaching $`x<c_m`$ must first pass below
$`c_m`$ in the $`x`$ coordinate by a northwest jump from a zero column,
since $`I>6R`$. The zero at $`c_m`$ is compatible with every letter,
so the landing row is exactly $`c_m-1`$. At the landing the difference
is at most $`w_n-c_m=4rG`$. Thus to reach the proposed cut either
path must cross all the levels $`s_h`$ from $`h=2r`$ to $`3r`$ in
increasing order of first crossings after this start or landing.
Alternating crossings are at opposite ends of the active gap list.
Each transition from the left distinguished center to the right
one traverses at least $`4r`$ complete upper gaps, since their
indices differ by $`8r+2`$. There are at least $`\lfloor r/2\rfloor`$
such disjoint passages. By the crossing estimate their total
cost exceeds $`R`$. This proves (1). Reversal only interchanges
the parity of the distinguished upper gaps, so (1) also holds
in the reversed table.

## Coverage at level $`R`$

For a pair of positions $`i,j`$ write $`\delta=j-i`$. If
$`c_0\le i\le c_m`$ and $`5rG\le\delta\le7rG`$, then both distances
$`d_*(i-1,j)`$ and $`e_*(N-i,M+1-j)`$ exceed $`R`$ by (1) and its
reverse, since $`M-N=12rG`$. Every such lower position has a compatible
upper partner in this band, as every $`2G`$ consecutive upper letters
contain a one. Every upper position from $`w_0-R`$ through $`w_n+R`$
has a lower zero partner in the band. Indeed $`j-6rG`$ is then
between $`c_0`$ and $`c_m`$, and a lower zero within $`G`$ suffices.

For $`1\le i\le I`$ take $`j=i`$. For $`I<j<w_0-R`$ take $`i=I`$.
In both cases $`i\le j\le J-R`$ and the letters are compatible.
For the direct distance, if a path of cost at most $`R`$ reaches
$`(i-1,j)`$ and has visited $`w_0`$, at the last such visit its row
must be at most $`I+R`$ unless the departure was a northwest jump
from $`w_0`$. In the former case (1) excludes the visit since
$`J-I-R>5rG`$. In the latter case (1) excludes the landing
$`(x,w_0-1)`$ for the same reason, since subsequent northwest
moves in the prefix are unit moves and $`x\le I+R`$.
If the path never visits $`w_0`$, it stays in the initial ones.
There all diagonals are unit and the difference cannot increase
from a left start. A bottom start there cannot ascend far enough.

For the reversed distance, the target column $`M+1-j`$ is in the last
$`J-R`$ columns, which are full letters. To reach it in at most $`R`$
the path must stay in the terminal $`J`$ columns throughout, since
entry and every eastward advance there cost one per column.
From the bottom within them one needs at least $`i`$ northwest moves
to reach row $`N-i`$, and can only reach columns at most $`M-i`$ since
the difference of coordinates cannot increase. This excludes
$`i=I>R`$ and $`i=j`$ respectively. Reversal handles the remaining
lower and upper positions. Thus both projections are covered
at level $`R`$. The two-table criterion proves the asserted lower
bound.

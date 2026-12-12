# Quadratic separation of products over two predicates

Use the Boolean alphabet $`0,a,b,1`$ on two predicates. For integers
$`t\ge16,n\ge1`$ take the products

```math
U=(b^*0 b^* aa)^t b^*0 b^*,\qquad
 V=1^*0(1b)^n0 1^* .
```

Their mark counts are $`3t+1`$ and $`2n+2`$. No word of $`U`$ lies below
a word of $`V`$ at equal length. The two upper zeros would have to
meet two distinct lower zeros. Between them a lower $`aa`$ would
have to match two consecutive upper ones, which are unavailable.
Nevertheless a positive two-variable separator for order alone
has rank $`\Omega(tn)`$, attaining the order of the
[product upper bound](order.md#separating-two-products).
This reduces the alphabet needed for the
[earlier example](product-rank.md).

Put $`R=\lfloor tn/16\rfloor`$. Fill the upper stars
by $`P=4R+4`$ copies of $`1`$ and the lower ones by $`H`$ copies of $`b`$,
with $`H`$ larger than the entire upper word length $`M`$. Write $`N`$
for the lower word length. Put

```math
L=P+1,\qquad D=P+2n+2
```

for the upper zero positions, and $`c_0<\cdots<c_t`$ for the
lower zero positions. Both words may also be reversed in the
arguments below. Distances refer to the [two-table
criterion](exact-cut-rank.md). We call a move increasing both
coordinates southeast and one decreasing both northwest.

## A bound from traversing the zero positions

Every southeast move increases the column by at most three, since
every three consecutive upper letters contain a $`1`$. Away from
the two upper zero positions, northwest moves decrease the row by
at most three because every three consecutive lower letters contain
a $`b`$ or $`0`$. A northwest move at $`L`$ or $`D`$ instead jumps to
$`c_i-1`$, where $`c_i`$ is the last lower zero at or before the
current row.

Consider a path of cost at most $`R`$ from the bottom. For each
$`c_i`$ that it crosses northward, record the first step passing
from row at least $`c_i`$ to row less than $`c_i`$. These steps are
in decreasing order of $`i`$. Every such step ends in row $`c_i-1`$,
since zero matches every upper letter. Moreover each must be a
jump from $`L`$ or $`D`$. Indeed to cross the $`H`$ copies of $`b`$ after
$`c_i`$ without such a jump would require more than $`R`$ moves.
A jump to $`c_k-1`$ for $`k>i`$ still leaves the entire guard.
Call the recorded step left or right according as its origin has
column $`L`$ or $`D`$.

After a left step at $`c_i`$, every subsequent recorded step must
be preceded by a visit to column at least $`D`$, counting the origin
of that subsequent step as a possible visit. To prove this, until
that visit the following barrier holds in the guard around $`c_i`$,
where $`x,y`$ denote row and column.

```math
y\le L+x-c_i\qquad (|x-c_i|\le H).           \tag{1}
```

It holds just after the left step, at $`(c_i-1,L-1)`$. South and west
preserve it. At row $`c_i+H`$ it is automatic. Northwest moves from
below the guard that jump into it can only arrive at $`(c_i-1,L-1)`$.
Within the guard a northwest move at column $`L`$ can occur only at
row $`x\ge c_i`$, so again it lands there. Other northwest moves
within the guard decrease both coordinates by one. A southeast move
there increases both coordinates by one except when it skips $`L`$
from column $`L-1`$ to $`L+1`$. This requires $`x\ge c_i-1`$ by (1),
and $`x=c_i-1`$ cannot skip $`L`$ since the next lower letter is zero.
For $`x\ge c_i`$ the skipped step still respects (1). No step can
escape through the top, where the right side of (1) is negative,
as the only northward jumps allowed have already been accounted
for. This proves (1) and the assertion.

Before a recorded step following a right one at $`c_i`$, the
path must visit
column at most $`L`$. If it stays strictly to the right of $`L`$, use
the identical barrier (1) with $`D`$ in place of $`L`$. Only the zero
at $`D`$ is now present and the same verification applies. Thus
between any three successive recorded steps the path visits both
a column at most $`L`$ and a column at least $`D`$. More precisely,
each left step except perhaps the last starts an interval up to
the next step in which the column increases from $`L-1`$ to at
least $`D`$. If the first two steps are right, the path goes down
to at most $`L`$ before rising to $`D`$ at the origin of the second.
If the first is right and the second left, use the second interval.
Every two successive intervals between recorded steps thus cost
at least $`(D-L)/3`$, by the southeast bound.

To reach any row $`x\le N/2`$ requires at least $`t/2`$ recorded
steps. The cost from the bottom is then at least

```math
\left\lfloor\frac{t/2-1}{2}\right\rfloor
                         \frac{2n+1}{3} > R ,
```

a contradiction. From the left side instead the column can advance
at most $`R`$ in that much cost, since the upper word begins with $`P`$
ones. Therefore

```math
d(x,y)>R \qquad\text{if }x\le N/2,\ y>R .             \tag{2}
```

The same holds for the reversed words.

## Coverage

We use also a simple estimate within the left padding of the original words. For
$`1\le i,j`$ with $`j\le P-R`$,

```math
e(N-i,M+1-j)>R
                \quad\text{if }i>R\text{ or }j\le i .        \tag{3}
```

Indeed in the reversed table an endpoint in the last $`P-R`$ columns
requires remaining in the last $`P`$ columns throughout a path of
cost at most $`R`$. Entering these columns from earlier ones would
cost at least $`R+1`$ as every letter there is $`1`$. A path from the
bottom within them pays at least $`i`$ to ascend that many rows,
and has final column at most $`M-i`$, since paid diagonals preserve
column minus row and free moves can only decrease it. This proves (3).

For a lower position $`i\le (N+1)/2`$ use the upper position $`j=R+1`$ if
$`i>R`$. Its label is $`1`$ and both distances exceed $`R`$ by (2) and
(3). For $`i\le R`$ take $`j=i`$. The reverse distance still exceeds
$`R`$ by (3). In the direct table the distance to $`(i-1,i)`$ exceeds
$`R`$ as well. A path from the bottom is excluded by the recorded
steps. From the left it stays in the initial ones, where column
minus row cannot increase above zero. Lower positions in the other
half are handled by reversal, using the same argument also at the
middle position of an odd length.

For the first $`R`$ upper positions use the same pairs $`i=j`$, and
dually for the last $`R`$. For any remaining upper position $`j`$ choose
$`i=c_{\lfloor t/2\rfloor}`$, since there are
at least $`t/2`$ recorded steps needed on either side of this gate
when counting the gate itself. Thus (2) and its reverse apply at
the two required cuts $`i-1`$ and $`N-i`$ by the same recorded-step
argument. Its zero label is compatible with $`j`$. Both projections
are covered at level $`R`$, so the two-table criterion gives positive
separating rank greater than $`R`$ as claimed.

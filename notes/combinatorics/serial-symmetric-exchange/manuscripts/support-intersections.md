# Bounds from the initial support sets in one test

Use the [prefix framework](long-prefixes.md#framework). Let $`R`$ be
a nonempty prescribed pool of $`n`$ rows. For one of the two tests
$`Q=M^*`$ or $`M`$ let $`G(c)`$ be the initial support of the column $`c`$
restricted to $`R`$. Write $`P`$ for the other test.

**Theorem.** Suppose any $`p`$ distinct columns, $`p\ge2`$, have at
most $`q`$ common rows in their sets $`G(c)`$, where $`q\ge1`$ is an
integer. Then for every $`k\ge2`$ we can make $`k`$ serial symmetric
exchanges from $`R`$ if
```math
 n\ge k(2^{16}p^2 k^5)^{p-1} q .
```
In particular for each fixed $`p`$ this gives
$`\Omega_p((n/q)^{1/(5p-4)})`$ steps. The construction is deterministic
and polynomial time with an independence oracle. The condition
involves only the original support sets, and the argument uses
no restriction on the ambient rank.

## A family with small supports on one side

Consider the [projected pair](exchange-families.md#the-projected-pair)
of a reachable family on $`S`$ with $`|X|=t-1`$, $`|Y|=t`$, $`t<k`$.
Put $`s=|S|`$. Suppose that all but at most $`a`$ fresh columns have
a class in their $`Q`$ partition whose complement $`D_c`$ has size at
most $`L`$, with $`L\ge1`$. Call these columns ordinary. We claim that
the family gives a path of total length $`k`$ if
```math
 s\ge 2^{12}(k^5 L+k^2(a+k)).                              \tag{1}
```

For each $`x\in S`$ take as candidates the ordinary columns with
$`x\in D_c`$. For any nonempty $`T\subseteq S`$ the union of the
candidate sets of its members has rank at least
```math
 |T|-a-t-1
```
in $`N_P`$. Indeed assign these columns and all exceptional columns to
the first test in the projected rank inequality on $`T`$. The remaining
columns are loops in $`N_Q^T`$, since all of $`T`$ lies in one class.
Use the rank cost of at most $`a`$ for the exceptional columns, and
note that rank in $`N_P`$ is at least rank after contraction.

We can consequently assign distinct candidates $`c_x`$ to at least
$`s-a-t-1`$ rows so that the assigned columns are independent in $`N_P`$.
Here are the algorithm and proof. Maintain such a partial assignment,
initially empty. Draw an arc $`x\to y`$ to an assigned row if some
candidate of $`x`$ in the span of the assigned columns can replace
$`c_y`$ while retaining independence. Draw an arc to a terminal if
a candidate is outside that span. Use a shortest directed path
from any unassigned row to the terminal. Reassign each row along
it to the witness on its outgoing arc. Before the last row, every
such witness has support containing the next assigned column and
no later assigned column of the path, by shortestness. Thus these
replacements preserve the span and independence by triangularity.
The final witness increases rank by one. When no such path exists,
all candidates of the rows reachable from the unassigned rows
are spanned by the columns assigned to reachable rows. The rank
bound on that row set gives at most $`a+t+1`$ unassigned rows.

Exclude from use as rows those belonging to more than
$`s/(128k^3)`$ of the assigned sets $`D_{c_x}`$. There are at most
$`128k^3 L`$ excluded rows by counting incidences. On the remaining
rows run the [block construction](exchange-families.md#blocks-and-acyclic-graphs)
with $`Q`$ in the sparse role and all ordinary columns available.
For clarity, a block uses at most $`k`$ rows unless the target is
already achieved. It has one unmarked row and a distinct ordinary
marker for each other row, with the marker's $`D`$ set meeting the
block only at its marked row. Replacing the block rows in $`S`$ by
the markers gives a basis $`D`$ in $`N_P`$. The deletion argument there
shows reachability. Use shortest directed cycles to enlarge the
block until its graph is acyclic. The vertices of this graph exclude
the previously excluded rows, all block rows and all marker $`D_c`$.
A column $`c`$ with $`D_c`$ missing the block can witness $`x\to y`$
when $`x\in D_c`$ and $`y`$ lies in its support at $`D`$ in $`N_P`$.
The block construction and the
[long path lift](exchange-families.md#lifting-a-long-path)
use only these support properties, with no bound on the number
of classes.

At this point at most
```math
 b=128k^3L+k+kL\le 130k^3L
```
rows of $`S`$ are missing from the graph. At most $`s/(128k^2)`$
assigned columns have $`D_{c_x}`$ meeting the block, since we used
only nonexcluded rows in it. For all remaining assigned columns,
choose distinct representatives in their supports at $`D`$ in $`N_P`$.
This is possible by Hall's theorem, since any subset of these
independent columns is spanned by the union of its supports and
thus has at least as many potential representatives. The same
shortest reassignment algorithm above, now for distinct representatives,
finds the matching.

Using each assigned row as tail and its representative as head
gives at least
```math
 s-a-t-1-\frac{s}{128k^2}-2b
 \ \ge\ s-\frac{s}{2k^2}
```
arcs of the graph, since at most $`b`$ tails and at most $`b`$ heads
are unavailable. Indeed the graph's vertices lie in $`D`$ and
$`|D|=s-1`$. These arcs have distinct tails and distinct heads.
By acyclicity they form disjoint paths. Even including the missing
rows as isolated vertices gives at most $`s/(2k^2)`$ paths covering
all $`s`$ rows. Thus some path of the actual graph has at least
$`2k^2`$ vertices. The cited long path lift gives the required steps.
This proves (1).

## Restricting the original support sets

We use the following greedy procedure on a row pool. Choose any
remaining row with an available partner and pivot, discarding the
entire current $`Q`$ support of that partner on the pool. On the
remaining rows, entries in the second test are unchanged, and
the newly displaced row has no support. This persists at subsequent
steps of the procedure. Consequently every remaining row has an
unused partner by symmetric exchange, and the second support of
each unused column is its original one restricted to remaining rows.

Put $`H=2^{16}p^2 k^5`$. If no column has $`|G(c)|>n/k`$, use the
greedy procedure on $`R`$. Each pivot costs at most $`n/k`$ rows,
so it suffices. Otherwise restrict the pool to a support of size
greater than $`n/k`$, designating the corresponding column exceptional.
While another column has support on the current pool larger than
$`1/H`$ of its size, restrict to that intersection and designate
this column exceptional too. This cannot produce $`p`$ exceptions,
since the intersection would have size greater than
$`n/(kH^{p-1})\ge q`$.

The resulting pool has size $`s_0\ge H q`$. Every ordinary column
has second support of size at most $`L=s_0/H`$. Perform the greedy
procedure using only ordinary partners while possible, stopping at
$`k`$ steps. If it stops sooner, at least $`s_0-kL\ge s_0/2`$ rows
remain. They all have exceptional partners. Some exceptional
column $`b`$ therefore has at least $`s_0/(2p)`$ partners. Appending
$`b`$ with any of these rows gives a family on a set $`S`$ of size
```math
 s\ge s_0/(2p)=2^{15}p k^5 L .
```
If the total length is already $`k`$, we are done.

For each unused ordinary column $`c`$ all rows of $`S-G(c)`$
lie in a common class in its second partition for this family.
Indeed using any of these rows to pivot with $`b`$ leaves the
second circuit of $`c`$ unchanged, so no other row there can replace
it. Equivalently the [projected pair support rule](exchange-families.md#the-projected-pair)
puts them in one class. Thus (1) applies with at most $`p`$ exceptional
columns and the stated $`L`$, since $`L\ge1`$. This gives $`k`$ steps
as claimed.

The restrictions, shortest augmentations, block operations and
acyclic path computations all have polynomial cost. The numerical
comparisons can cap the product of powers at $`n+1`$. If $`p`$ exceeds
the number of available columns and the displayed threshold is too
large, no construction is required. No verification of the hypothesis
by enumeration of $`p`$-tuples is needed.

## With a bound on lines

Suppose also that every simple rank-two minor of $`Q^*`$ has at
most $`\ell\ge3`$ elements. The stronger sufficient condition
```math
 n\ge (4k)^p(\ell-2)^{p-2}q
```
then gives $`k`$ steps. For fixed $`p,\ell`$ this yields
$`\Omega_{p,\ell}((n/q)^{1/p})`$ exchanges. In particular we may
take $`\ell=3`$ for binary matroids.

If all second supports have size at most $`n/(4k)`$ on $`R`$, apply
the greedy procedure above. Otherwise start with a larger support,
say that of $`b`$. Keep restricting the pool $`T`$, initially this
support. The exceptional columns, initially just $`b`$, have full
second support on $`T`$ and are parallel to $`b`$ after contracting
$`A-T`$ in $`Q`$.

As long as some other column $`c`$ has more than $`|T|/(4k)`$
support entries in $`T`$, first restrict $`T`$ to these entries,
obtaining $`T'`$. After contracting $`A-T'`$ and restricting to
$`T'+b+c`$ in $`Q`$, dualize as in the
[exceptional-set calculation](direction.md#finding-the-exceptional-sets).
In this rank-two matroid $`\{b,c\}`$ is a basis and each member of
$`T'`$ can replace either $`b`$ or $`c`$, since both original supports
were full on $`T'`$. Thus there are at most $`\ell-2`$ parallel classes
on $`T'`$. Take a largest one as the next pool. By the same dual rank
calculation, $`c`$ is now parallel to $`b`$ in the projection to that
pool. Make $`c`$ exceptional. All older parallelisms persist, since
the exceptional columns still have full support on the new pool.

With $`1\le j\le p-1`$ exceptions the pool has size
```math
 |T|\ge n\big/((4k)^j(\ell-2)^{j-1})\ge4kq .
```
A further column at $`j=p-1`$ would give $`p`$ supports with more
than $`q`$ common entries even before thinning, which is impossible.
At termination put $`L=\lfloor|T|/(4k)\rfloor\ge1`$. The
[common direction theorem](direction.md) applies with a parallel
copy of $`b`$ as reference. All exceptional columns have empty
exception sets there, and all others have support of size at most
$`L`$. The bound $`(|T|-1)/(L+1)\ge k`$ proves the result with
deterministic polynomial cost.

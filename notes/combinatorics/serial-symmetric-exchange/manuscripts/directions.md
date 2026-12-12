# Several common directions and sparse columns in one test

Use the [prefix framework](long-prefixes.md#framework), with tests
$`P,Q`$ in either order. Fix integers $`d,q\ge1`$, $`k\ge2`$ and put
```math
 \eta=(4096k)^{-12},\qquad a=(d+1)(k+1).
```
Let $`S_0`$ be a pool of $`s`$ permitted rows. Suppose that for every
set $`B'\subseteq B`$ of at most $`a`$ columns there is a rank-preserving
extension of $`Q`$ by auxiliary elements $`U_0`$ with
```math
 r_{Q/(A-S_0)}(U_0)\le d,\qquad
 c\in\operatorname{cl}_Q((A-S_0)+U_0+D_c)
 \quad(c\in B'),
```
where $`D_c\subseteq S_0`$, $`|D_c|\le q`$. The extension and the
exceptional sets may all depend on $`B'`$.

In a representation normalized at $`A`$, this includes a matrix on
the rows $`S_0`$ equal to a sum of a matrix of rank at most $`d`$ and
one with at most $`q`$ nonzeros per column. The decomposition need
only exist on each set of at most $`a`$ columns separately.

**Theorem.** We can take $`k`$ serial symmetric exchanges from $`S_0`$
if
```math
 s\ge a q\eta^{-d-1}.                                        \tag{1}
```
The algorithm is deterministic and polynomial with just the original
independence oracle. It needs neither the auxiliary elements nor the
sets $`D_c`$. If (1) holds and its search does not produce $`k`$ steps,
it produces a set $`B'`$ witnessing failure of the stated extension
hypothesis. For a single full direction under a global assumption a
[linear bound](direction.md) holds.

## The search

At a reachable state write $`H=C+R`$ for the first basis, where $`R`$
is the current pool of unused permitted rows. Call the columns of
$`B-H`$ fresh and the rows of $`A-H`$ displaced. Write $`G(e)`$ for
the support of a label $`e\notin H`$ at $`H`$ in $`Q`$, restricted to $`R`$.
A partner of $`i\in R`$ can replace $`i`$ at $`H`$ in both tests.

We start a run with $`H=A`$, $`R=S`$, initially $`S=S_0`$. Put $`m=|S|`$.
The search sometimes starts over from the original pair on a
smaller $`S`$. The following rule for a label $`e`$ will specify when.
Call it a restart if
```math
 |G(e)|>\eta m,\qquad |R-G(e)|>\eta m.                     \tag{2}
```
In that case take $`S=R-G(e)`$ for the next run. Keep a single list
$`B'`$ throughout the search, recording all columns pivoted in any run,
and any fresh column $`e`$ that causes a restart. If a $`(d+1)`$st
restart occurs, stop and return the accumulated $`B'`$.
Thus $`|B'|\le a`$, and until then $`m\ge aq/\eta`$ by (1).

Maintain two properties.

* Every displaced row $`p`$ with nonempty second support on $`R`$
  has full second support there.
* For each displaced row $`p`$ and $`z\in R`$ such that $`H-z+p`$
  is a common basis, we have a serial path to that basis from the
  original pair. All paths use only rows of $`S`$.

These hold initially. If a fresh column $`c`$ has a partner $`i\in R`$,
pivot them, recording $`c`$, put $`H'=H-i+c`$ and remove $`i`$ from
the pool. Check each now displaced row for (2). Upon a restart
end the run immediately. Otherwise for each such row discard either
its second support or all rows outside that support, whichever
is smaller. This costs at most $`\eta m`$ per displaced row and
restores the first property.

Consider a required path to $`H'-z+p`$ on the remaining pool. If
$`p=i`$, simply append $`z,c`$ to the path for $`H`$. Otherwise $`p`$
was already displaced. It had full second support on $`R`$, since
an empty support there would have remained empty by preservation
of its circuit. In the first test either $`z`$ was already in its
support at $`H`$, or $`i`$ was in that support because otherwise the
circuit would not have changed. In the first case append $`i,c`$
to the old path for $`H-z+p`$. In the second case append $`z,c`$
to the old path for $`H-i+p`$. Both give the desired basis, proving
the last property.

Stop if $`k`$ steps are reached. Until then the pool has at least
$`m/2`$ rows since the total cost in any run is at most
```math
 k+k^2\eta m\le (k+k^2)\eta m<m/2.
```

## When all partners are displaced

If no fresh partner remains on the pool, symmetric exchange implies
every row there has a displaced partner. Some displaced $`p`$ is
therefore a partner on a set $`T`$ of at least $`m/(2k)`$ rows.
The paths to $`H-z+p`$ for $`z\in T`$ give a reachable family. In
the [projected pair notation](exchange-families.md#the-projected-pair)
take $`X=(A-H)-p`$, $`Y=B\cap H`$ and family pool $`T`$.

Check every fresh column for (2). If a restart occurs record the
column causing it. Otherwise each fresh column has support on $`R`$
of size at most $`\eta m`$ in at least one test. Indeed if its second
support misses at most $`\eta m`$ rows, its first support has size at
most $`\eta m`$ since the two are disjoint on $`R`$.

Thus for each fresh $`c`$, in one test all but at most $`\eta m`$ rows of $`T`$ belong
to a single partition class for $`c`$. Indeed outside the small
support any substitution of $`p`$ for a row of $`T`$ preserves the
fundamental circuit of $`c`$ in that test, so $`c`$ still cannot
replace another row outside the support. Now apply the
[sparse block construction](exchange-families.md#blocks-and-acyclic-graphs)
and its two-graph and path arguments with
```math
 L=\lceil \eta m\rceil\le 3\eta m,\qquad
 H_*=(k^2+1)^2(3k+2)\le16k^5.
```
The only size requirement there is
$`|T|\ge64 k H_*^2 L`$, which follows from $`|T|\ge m/(2k)`$.
The construction uses the projected rank inequality and the stated
partition classes, without any bound on the number of other
classes. This gives the full target.

## An obstruction given by the restarts

Suppose there are $`d+1`$ restarts. Each furnishes a set $`B_j`$
of at most $`k+1`$ columns, namely those pivoted in the corresponding
run together with the label causing the restart if it is fresh.
Write $`T_j=G(e)`$ for the support at restart $`j`$, so $`|T_j|>aq`$.
The $`T_j`$ are disjoint and all later ones lie in the pool $`R-G(e)`$
retained there.

For every transversal $`W=\{x_1,\ldots,x_{d+1}\}`$ with
$`x_j\in T_j`$, the columns $`B'=\bigcup_jB_j`$ have rank $`d+1`$
in $`Q/(A-W)`$. Indeed at restart $`j`$ the fundamental circuit of
$`e`$ at $`H`$ in $`Q`$ contains $`x_j`$ and none of the later choices.
All columns of $`H`$ and the possible fresh $`e`$ are in $`B_j`$,
whereas the other labels are rows of $`A`$. Thus
```math
 x_j\in\operatorname{cl}_Q\big((A-W)+\{x_1,\ldots,x_{j-1}\}
                                    +B_j\big).
```
Induction gives the assertion.

If the extension hypothesis holds on $`B'`$, choose $`x_j`$ outside
$`\bigcup_{c\in B'}D_c`$ for every $`j`$, possible by $`|T_j|>aq`$.
In $`Q/(A-W)`$ each column of $`B'`$ is then spanned by $`U_0`$,
whose rank is at most $`d`$ since $`W\subseteq S_0`$. This contradicts
the transversal conclusion and proves the theorem.

## Implementation

The number of restarts is at most $`s`$, since each restart removes
a nonempty set from the starting pool. All support computations
and path updates use deterministic polynomial time, and at most
$`ks+1`$ current paths are needed. The final block construction
has the same polynomial oracle bound as in its proof. All size
comparisons are rational and the numerical threshold (1) can
be capped at $`s+1`$ when checking applicability. The extension is
used only to bound the number of restarts.

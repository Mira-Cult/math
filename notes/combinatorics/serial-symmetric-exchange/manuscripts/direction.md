# One common direction and sparse columns in one test

Use the [prefix framework](long-prefixes.md#framework), allowing
the tests $`P,Q`$ to be interchanged. Write $`S`$ for a pool of $`s`$
permitted rows. Suppose that in $`Q`$ we can add an auxiliary element
$`p`$ with support containing $`S`$ at the basis $`A`$. For every column
$`c\in B`$, require that for some $`D_c\subseteq S`$ of size at most $`q`$,
```math
 c\in\operatorname{cl}_Q\big((A-S)+p+D_c\big).               \tag{1}
```
Closures involving $`p`$ use the extension. We impose no corresponding
condition in $`P`$.

**Theorem.** If $`q\ge1`$ there are at least
```math
 \left\lceil\frac{s-1}{q+1}\right\rceil
```
serial symmetric exchanges using only rows in $`S`$. Given the extension
by an independence oracle and the sets $`D_c`$, the construction is
deterministic and takes polynomial time.

In a representation normalized at $`A`$, this includes a matrix of
columns on the rows $`S`$ in one test which is the sum of a rank-one
matrix with nonzero direction on every row and a matrix with at most
$`q`$ nonzeros per column. Use this common direction as the added
column. For binary matrices it suffices that each column on $`S`$
have at most $`q`$ zeros or at most $`q`$ ones.

## Varying the set of displaced rows

A state in the proof consists of a reachable pair and a pool $`R`$
of its unused permitted rows. Write $`H=C+R`$ for the current first
basis. Call the columns of $`B`$ outside $`H`$ fresh and the rows of
$`A`$ outside $`H`$ displaced. A partner of $`i\in R`$ is a label
that can replace $`i`$ at $`H`$ in both tests.

Maintain the following properties, initially with $`R=S`$.

* The reference $`p`$ is either the auxiliary label or one displaced
  row. Its support in $`Q`$ contains $`R`$. For every other displaced
  row, the support in at least one of $`P,Q`$ misses all of $`R`$.
* If $`p`$ is a displaced row then, for each $`z\in R`$ in its first
  support (in $`P`$), there is a serial path to $`H-z+p`$ as first
  basis. In particular the set of moved columns is unchanged on
  these alternative paths. All paths use only permitted rows.
* For each fresh $`c`$ we have
  $`c\in\operatorname{cl}_Q(C+p+D_c)`$ for some $`D_c\subseteq R`$
  of size at most $`q`$.

In the second property every path is from the original pair, with
each row and column used at most once. There is no requirement
that paths to different states agree on their earlier steps.

## Taking a step

Suppose first there is a fresh column $`c`$ with a partner in $`R`$.
Use $`D=D_c`$. Take a partner $`i`$ outside $`D`$ if possible and otherwise
any partner in $`R`$. Move $`i,c`$, writing
```math
 H'=H-i+c,\qquad R'=R-(D\cup\{i\}),\qquad C'=H'-R'.
```
This costs at most $`q+1`$ rows from the pool. Displaced rows other
than $`p`$ stay unavailable on $`R'`$ in their respective tests, since
their fundamental circuits in those tests have not changed. We
need the invariants only if $`R'`$ is nonempty.

**Case 1.** Suppose $`c\in\operatorname{cl}_Q(C+D)`$. Then
$`i\in D`$ and $`Q`$ gives the same flat on $`C+D`$ and $`C'`$ by basis
exchange. The new displacement $`i`$ is therefore unavailable on
$`R'`$ in $`Q`$, and the support of $`p`$ still contains $`R'`$ in $`Q`$.
Indeed the hyperplane omitting any row there has not changed.
Keep $`p`$ as reference, intersecting all later sets $`D_e`$ with
$`R'`$. The third property follows from equality of the two flats.

If $`p`$ is a displaced row, consider any $`z\in R'`$ in the new
first support of $`p`$. If $`z`$ was already in that support, append
$`i,c`$ to the old path for $`H-z+p`$. This gives $`H'-z+p`$, a common
basis by our choice of $`z`$. Otherwise $`i`$ was in the first support
of $`p`$, since that circuit would be unchanged if it missed $`i`$.
In this case append $`z,c`$ to the old path for $`H-i+p`$, giving
the same desired basis. This proves the path requirement.

**Case 2.** Otherwise $`p`$ and $`c`$ span the same flat over $`C+D`$
in $`Q`$. Hence the second support of $`c`$ contains $`R-D`$, just as
that of $`p`$ does. Indeed for $`z\in R-D`$ membership in the hyperplane
omitting $`z`$ is the same for both labels. The support of the new
displacement $`i`$ in $`Q`$ therefore contains $`R'`$, by the fundamental
circuit of $`c`$ before the pivot. Since $`C+D+c`$ is contained
in $`C'+i`$ we have
```math
 p\in\operatorname{cl}_Q(C'+i).
```
Moreover $`i\notin\operatorname{cl}_Q(C')`$ since $`R'`$ is nonempty
and $`i`$ has full support there.

If $`p\in\operatorname{cl}_Q(C')`$, use $`i`$ as new reference.
This always applies for $`i\notin D`$, since then $`D\subseteq C'`$.
The old $`p`$ is unavailable on $`R'`$ in $`Q`$. For each $`z\in R'`$
in the first support of $`i`$ at $`H'`$ the required $`H'-z+i`$ is
reached by appending $`z,c`$ directly to the path for $`H`$.

Otherwise $`i\in D`$ and $`p`$ has the same full second support on $`R'`$
as $`i`$. Keep $`p`$ as reference. The first support of $`c`$ missed
$`R-D`$ since a partner there would have been preferred. Thus the
first support of $`i`$ misses $`R'`$, and in the first test all support
entries at rows of $`R'`$ have stayed unchanged. In particular for a
displaced $`p`$ every required alternative $`H'-z+p`$ is reached by
appending $`i,c`$ to the old path for $`H-z+p`$.

In both alternatives $`C'`$ with the new reference spans $`C+p+D`$
in $`Q`$, so again the sets $`D_e`$ for remaining columns can just be
intersected with $`R'`$.

## When every available partner has already moved

Suppose $`|R|\ge2`$ and there is no fresh partner on $`R`$.
Symmetric exchange and the first property imply that $`p`$ is a
displaced row with full support on $`R`$ in both tests.

Choose distinct $`y,z\in R`$. There is a fresh column $`c`$ with
$`y`$ in its first support and $`z`$ in its second. In fact the
fundamental cocircuit at $`y`$ in $`P`$ and that at $`z`$ in $`Q`$
intersect in $`p`$. They are a cocircuit and a circuit in the same
matroid, so there is a second intersection. The two basis elements
are distinct and all other displaced rows are unavailable in at
least one of the tests. This leaves only a fresh column. Consequently
$`c`$ misses $`z`$ in the first test and $`y`$ in the second, since no
fresh partner exists.

Change to the alternative path for $`\widehat H=H-y+p`$, taking
$`\widehat R=R-y`$, $`\widehat C=C+p`$ and reference $`y`$. The old
fundamental circuit of $`p`$ in each test shows the new reference
has full support on $`\widehat R`$. All previous displacements other
than $`p`$ remain unavailable in their assigned test, and the
alternative paths now needed are those to $`H-w+p`$ for
$`w\in\widehat R`$, already available. The support condition for
fresh labels is immediate on intersecting their sets $`D_e`$ with
$`\widehat R`$.

Now $`c`$ is a partner of $`z`$. Its second circuit has not changed.
In the first test, contract $`H-\{y,z\}`$ first. Then $`c`$ was parallel
to $`y`$, while $`p`$ had both basis elements in its support. Thus
$`c`$ can replace $`z`$ after $`p`$ replaces $`y`$.

Apply the preceding step with column $`c`$ at $`\widehat H`$, again
preferring a partner outside $`\widehat D=D_c-y`$. If $`y\in D_c`$
then $`|\widehat D|\le q-1`$. If $`y\notin D_c`$ then
$`c\in\operatorname{cl}_Q(\widehat C+\widehat D)`$, so the first
case applies. Either way this step removes at most $`q`$ rows of
$`\widehat R`$. Including $`y`$ the entire operation costs at most
$`q+1`$ rows.

Thus as long as at least two rows remain, the length can be
increased by one with pool loss at most $`q+1`$. This proves
the stated bound. Every selection can be made by support
and closure tests and every path maintained explicitly. At most
$`s+1`$ paths, each of length at most $`s`$, are needed at a time,
and all searches and updates are polynomial.

## Pairwise intersections of supports

Suppose instead that the second supports of any two distinct
columns intersect $`S`$ in at most $`q`$ common rows. If $`s>0`$, write
$`h`$ for the largest size of a second support on $`S`$. Greedily
taking any partner and discarding its second support gives at least
$`s/h`$ steps. Each discard leaves the basis spanning the same flat
outside the remaining pool, so second supports there are unchanged
and displaced rows are unavailable there in that test.

Alternatively restrict the pool to the largest support and add
a parallel copy of its column as reference. Every other column
has support at most $`q`$ there, so the theorem gives at least
$`(h-1)/(q+1)`$ steps. Together these give
$`\Omega(\sqrt{s/(q+1)})`$ steps in deterministic polynomial time
for $`q\ge1`$. This application needs only the original oracle,
since tests with a parallel copy are immediate.

## Finding the exceptional sets

The sets $`D_c`$ need not be supplied if the extension is given.
Assume $`s>0`$. After contracting $`A-S`$, restrict $`Q`$ to $`S+p+c`$
and dualize. This gives a rank-two matroid $`L`$ in which no element
of $`S`$ is a loop, since $`S+p`$ was a spanning circuit. The dual
rank formula gives
```math
 c\in\operatorname{cl}_{Q/(A-S)}(p+D)
 \quad\Longleftrightarrow\quad r_L(S-D)\le1.
```
Indeed $`p+D`$ has rank $`\min(s,1+|D|)`$ before dualizing. Thus
one can take $`D_c`$ to be the complement in $`S`$ of a largest
parallel class on $`S`$. All these tests are polynomial oracle
computations.

Even if the extension is known only to exist, one obtains at least
$`(s-q-1)/(2q+1)`$ steps with just the original oracle. If every
second support has size at most $`q`$ on $`S`$, greedy exchange
suffices. Otherwise take a column $`b`$ with larger support there.
It is outside the closure of $`(A-S)+D_b`$ in $`Q`$, so it spans the
old reference over this set. Its support on $`S`$ contains $`S-D_b`$.
Use that support as the new pool and a parallel copy of $`b`$ as
the new reference. Condition (1) holds with exceptional sets
contained in $`D_c\cup D_b`$ after intersection with the new pool.
Thus the rank-two construction just given and the theorem, with
$`2q`$ in place of $`q`$, apply directly.

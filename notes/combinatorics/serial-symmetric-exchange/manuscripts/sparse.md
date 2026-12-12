# Large pools of partners with a small support

Use the [prefix framework](long-prefixes.md#framework). The two tests
are $`P=M,Q=M^*`$ on the union of the two labelled bases, in either
order. All paths use distinct labels. Fix $`k\ge2`$.
Suppose every unused column at every reachable state of length less
than $`k`$ has at most $`\Delta`$ simultaneous partners among the unused
permitted rows. Any failure of this assumption that arises below gives
an [exchange family](pending.md) with more than $`\Delta`$ choices.

For each row $`x`$ in a pool $`S`$ of $`s`$ permitted rows fix an initial
partner $`b_x`$. In either test the support of an outside label at the
current basis is the set of basis labels that it can replace. Restrict
the two supports to $`S`$, writing $`F(c),G(c)`$ for those of $`c`$ and
$`F_x,G_x`$ for those of $`b_x`$.

**Theorem.** Suppose $`1\le\Delta\le L`$, $`|F_x|\le L`$ for all $`x\in S`$,
and $`s\ge 128 k^3 L`$. Then $`k`$ serial symmetric exchanges are
possible. The construction uses deterministic polynomial time with
an independence oracle under the stated bound on partners.

**Corollary.** Let $`E_*`$ be the threshold of the
[overlap argument](arbitrary-overlap.md). For $`s\ge256k^3E_*`$
it suffices that $`\min\{|F_x|,|G_x|\}\le s/(256k^3)`$ for each
$`x\in S`$. Restrict to at least half the rows with a common test
for this bound. Apply the theorem with $`\Delta=E_*`$ and
$`L=s/(256k^3)`$. If an unused column exceeds the partner bound
in the construction, use the overlap argument instead.

For fixed $`\gamma>0`$ this gives
$`2^{\Omega(\sqrt{\log s\log\log s})}`$ exchanges when each row has
a partner with one support on $`S`$ of size at most $`s^{1-\gamma}`$.
Take $`\log k`$ a sufficiently small constant times
$`\sqrt{\log s\log\log s}`$, rounding to an integer $`k`$, since
$`\log E_*=O(\log^2 k/\log\log k)`$. Trying the largest qualifying
integer for the explicit inequalities takes expected polynomial
time with a verified answer. Use a single exchange if necessary.
When both $`M,M^*`$ exclude $`U_{2,k+2}`$, the
[bounded overlap argument](bounded-overlap.md) gives a deterministic
polynomial-time version with the same asymptotic order.

## Gathering failures at one pivot

The support rules used below follow from fundamental circuits.
After pivoting $`i,b_i`$, in the first test the supports at all rows
outside $`F_i`$ are unchanged and the displaced row has no support there.
Indeed the hyperplanes obtained on omitting any such row have not
changed. In the second test a column missing $`i`$ in its support has
unchanged support. For a column containing $`i`$, the entry at any
other row it previously missed becomes that of $`b_i`$. To see this,
contract all basis elements except $`i`$ and the missed row, making
the column parallel to $`i`$ before the pivot. These rules apply with
the tests interchanged.

Start with all rows in $`S`$. Repeatedly choose $`i`$ among the remaining
rows, pivot with its designated partner and discard all rows in $`F_i`$.
Also discard any row that loses its designated partner. Any row left
has its original first support entries, so its partner is unused.
All earlier displaced rows stay spanned in the first test by fixed
basis elements outside the remaining pool. This holds even under
arbitrary further pivots using only remaining rows.

If this procedure ends before $`k`$ steps, one pivot must have caused
at least $`s/(2k)`$ losses outside its first support. Return to the
state just before it, write $`i`$ for its row and $`T`$ for these losses,
and now use supports at this state. Every $`x\in T`$ satisfies
```math
 x\in G_i,\qquad i\in G_x,
```
and pivoting $`i,b_i`$ destroys the second replacement at $`x`$. We have
$`|F_x|,|F_i|\le L`$ on the rows still under consideration.
All references to original supports in what follows refer to this state.
All the arguments below stop if ever a path of length $`k`$ is found.

Here and below an unused column $`c`$ with $`x\in G(c)`$ satisfies
```math
 |F(c)\cap G_x\cap T|\le 3L.                               \tag{1}
```
Indeed pivot $`x,b_x`$. Every row of this intersection outside
$`F_x\cup G(c)`$ becomes a partner of $`c`$, by the support rules.
The omitted rows cost at most $`L+\Delta`$ and new partners at most
$`\Delta`$. When $`c=b_x`$ the bound holds directly. This argument
works also with $`i`$ in place of $`x`$ and at later states with the
same first support bound.

## Recovering the pivot

For an unused column $`c`$ and $`x\in T\cap G(c)`$ put
$`J=F(c)\cap T`$. We claim
```math
 |\{y\in J:x\notin G_y\}|\le 32 k L.                     \tag{2}
```
Suppose $`|J|>32kL`$, so $`i\notin G(c)`$ by (1) and $`T\subseteq G_i`$.
Remove from $`J`$ the rows in $`G_x\cup F_x\cup G(c)`$, losing at most
$`5L`$ rows by (1) and the partner bound. Take a remaining row $`y`$
with $`x\notin G_y`$.

Pivot first $`y,b_y`$, then $`x,b_x`$. In the second test these two
supports miss each other's rows. In the first test $`y\notin F_x`$,
so $`b_x`$ keeps its circuit. Also $`b_i`$ keeps its first circuit since
$`F_i`$ misses both rows. In the second test $`b_i`$ now regains its
entry at $`i`$. To check this, contract all other basis elements in
that test before the two pivots. On $`i,x,y`$, column $`b_i`$ has full
support while $`b_x,b_y`$ have supports $`ix,iy`$ respectively. The
pair $`x,i`$ failed when pivoting $`i,b_i`$, so $`b_x`$ is on the line
through $`b_i,y`$. It differs from both points up to parallelism
by its support. This line misses $`b_y`$ since $`b_x,b_y,y`$ span
$`i,x,y`$. Thus $`b_i,b_x,b_y`$ form a basis.

Meanwhile $`c`$ has gained the entry at $`i`$ in the second test.
That test missed $`y`$ and contained $`x`$, and $`b_x`$ contained $`i`$.
At this state $`G_i`$ still contains all of $`J`$ outside the original
$`G_x\cup G_y`$, and $`F(c)`$ still contains all of $`J`$ outside the
original $`F_x\cup F_y`$. The first support of $`b_i`$ is unchanged.
Applying (1) with $`i`$ shows
```math
 |J-G_y|\le 3L+3L+2L=8L
```
in the original supports.

Let $`U`$ collect all such $`y`$ before these pivots. For every unused column $`e`$
with $`G(e)\cap U\ne\varnothing`$, choose $`y`$ in the intersection.
Then $`|F(e)\cap U|\le 11L`$ by (1) and the last estimate.
If $`|U|\ge 11kL`$, return to the state before pivoting $`i`$ and keep
pivoting any remaining row in $`U`$ with any partner, discarding its
entire first support. Earlier displaced rows have empty first support
on these rows and each new displacement has the same property.
Thus there is always an unused partner by symmetric exchange. Its
second support must have met $`U`$ initially, since otherwise that
fundamental circuit would have stayed untouched. Each discard
therefore costs at most $`11L`$ rows. This proves (2).

## Propagating one support along a path

On $`T`$ draw an arc $`x\to y`$ between distinct rows when $`x\in G_y`$.
Consider a directed path $`x_1,\ldots,x_m`$ on distinct rows, $`m<k`$, satisfying
```math
 x_j\notin F_{x_a}\cup G_{x_a}\qquad (a\lt j).
```
Thus the designated pivots in this order work, as does any subsequence
of them. For every unused column $`c`$ at the state before pivoting
$`i`$, if $`x_m\in G(c)`$, then
```math
 \left|F(c)\cap T\cap\bigcup_{j=1}^m G_{x_j}\right|
 \le 4kL.                                                  \tag{3}
```

First exclude all rows in $`\bigcup_j F_{x_j}`$ at cost at most $`kL`$.
Group the remaining rows counted on the left according to the last
$`j`$ with that row in $`G_{x_j}`$. For this $`j`$ take a shortest
subsequence from $`x_j`$ to $`x_m`$ following arcs. Pivot its members in
order except for $`x_m`$. At the end all rows in the group lie in
the current $`G_{x_m}`$. Indeed they were originally in $`G_{x_j}`$
and absent from all later supports along the subsequence. Each
subsequent designated column contains its immediate predecessor
in its original second support and none of the earlier members,
by shortestness. Its circuit thus persists up to the pivot of that
predecessor, at which point it gains the whole group.

Throughout these pivots the second support of $`c`$ retains $`x_m`$
and its first support retains the group. If the group is nonempty
$`c`$ is none of the designated columns used, by the exclusion of
their first supports. The first support of $`b_{x_m}`$ still has size
at most $`L`$ on this group, since these rows are untouched in the
first test. Thus the pivot with $`b_{x_m}`$ and the argument of (1)
bound the group by $`3L`$. Summing proves (3).

## Completing the construction

In the state before pivoting $`i`$, start with $`U=T`$. Repeatedly remove
a row $`x\in U`$ for which every unused column $`c`$ with $`x\in G(c)`$ satisfies
$`|F(c)\cap U|\le 64kL`$. Use the original supports at this state.

If a nonempty $`U`$ remains, construct a path as above starting at any
of its rows. For each final row $`x_m`$ take $`c`$ with $`x_m\in G(c)`$
and $`|F(c)\cap U|>64kL`$. Equations (2) and (3) allow choosing
$`x_{m+1}\in F(c)\cap U`$ with $`x_m\in G_{x_{m+1}}`$ and outside
all preceding first and second supports. Indeed the total number
of exclusions is at most $`32kL+4kL+kL`$. This extends the path until
the desired length.

If instead all rows were removed, pivot in their removal order,
skipping rows discarded by earlier pivots, always taking any partner
and discarding its entire first support. As before the partner is
unused. Its original second support met either this row or a row
already pivoted, since otherwise its fundamental circuit is unchanged.
At the removal of that row its original first support therefore had
at most $`64kL`$ entries among rows still present. The current first
support here is the original one restricted to the remaining rows.
Thus each discard costs at most $`64kL`$, and $`|T|\ge s/(2k)`$ suffices.
All searches, pivots, tests and returns to earlier states take only
polynomial time. This proves the theorem.

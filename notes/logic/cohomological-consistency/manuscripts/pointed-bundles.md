# Lower arities for arbitrary odd prime powers

Use the notation and constructions of [the general theorem](pointed-ramified.md),
including its minimum (3), lower bound and pairing convention.
Here we prove the matching upper bound for every odd prime $`p`$
and $`3\le r\le2(2p-1)D-1`$. Combined with the interval treated
there, this gives the exact width $`r+t`$ with $`t`$ given by (3)
for all $`3\le r\le2P`$.

## A choice of minimum

Use a minimizing tuple in (3). Call a slot full if counted by
$`m`$, and otherwise let $`i`$ be its index with cost $`p^i`$.
The number of all slots is $`n=m+\sum b_i`$. First replace every
slot of index $`i`$ with $`p^i\ge d`$ by a full one. Then replace pairs
of slots of index $`\beta`$ by one full and one of index $`\beta-1`$.
The second replacement preserves eligibility and costs no more
since $`d+D\le2A`$. At most one slot of index $`\beta`$ remains.

Put $`b=\sum_{i<\beta}b_i`$, $`B=\sum_i b_i`$. If $`b\ge1`$, then

```math
m\ge2B+1.                          \tag{1}
```

Indeed removing the $`b`$ lower slots altogether must destroy
eligibility, since their costs were positive. Thus

```math
v_p(n!)-v_p((n-b)!)\ge b+1.
```

In any interval of $`b`$ consecutive positive integers, deleting a
term of maximal valuation leaves product valuation at most
$`v_p((b-1)!)`$. Each other valuation is at most the valuation of
its distance from the deleted term, and the two distance
factorials divide $`(b-1)!`$ jointly. Hence
$`n\ge p^{b+1-v_p((b-1)!)}\ge 3^{(b+3)/2}`$.
This is at least $`3b+4`$ for $`b\ge1`$, and $`B\le b+1`$ gives (1).

## A product of three singleton residuals

For any index $`0\le i< a`$ with $`p^i\le d`$, we prove the following
substitution. Three singleton residuals have pairing valuation at
least $`2a+i`$, using a total tester cost $`2d+p^i`$. More precisely
they can be replaced by a sum of testers of this cost times
$`p^{2a+i}`$, using row legality. Each use of a row has external
cost at most $`2d+p^i-1`$ besides any testers outside this triple.
All residuals may be shifted by multiples of $`P`$.

At $`i=0`$ replace two factors by $`P`$ times their usual extensions
of cost $`d`$, keeping the third as one unary sum. For $`i>0`$ put

```math
W_0(Q)=Q,\quad W_{j+1}=(W_j-W_j^p)/p,\quad
 Y_j=p^j W_j,\quad X_j=p^j W_j^p .
```

Thus $`W_j`$ is an integer-valued polynomial of degree at most $`p^j`$,
and $`Q=Y_i+\sum_{j<i}X_j`$. Each $`Y_j`$ has valuation at least $`j`$
at cost $`p^j`$ and each $`X_j`$ has valuation at least $`j`$ at cost
$`p^{j+1}`$. On the row the identity

```math
Y_j=Q E_j(Q),\qquad
 E_j=\prod_{s\lt j}(1-W_s^{p-1})
```

shows that $`X_j`$ has valuation at least $`a+(p-1)(a-j)`$.
After extraction of this power the remaining tester is
$`B^p E_j(Q)^p`$ with $`B=Q/P`$ on the row. Its cost is at most

```math
\min(r,R_p+p^{j+1}-p),                         \tag{2}
```

since $`E_j^p`$ is integer-valued of degree at most $`p^{j+1}-p`$.

Expand the first residual as $`Y_i+\sum_{j<i}X_j`$. For $`Y_i`$ use
it as tester while replacing both other factors on their rows.
For a term $`X_j`$ expand the second factor through $`Y_j`$ and the
third through $`Y_{\max(j-1,0)}`$ by the same formula. If these
last factors are both the terminal $`Y`$ terms, process the first
factor on its row. Its valuation together with the other two is
at least

```math
a+(p-1)(a-j)+j+\max(j-1,0)\ge2a+i
```

because $`p\ge3`$ and $`i\le a-1`$. For $`j\ge1`$ the two extra
testers cost at most $`p^j+p^{j-1}\le p^i`$, and at $`j=0`$ they
cost two positions. The first factor costs at most $`r\le2d`$.

Otherwise process the $`X_k`$ of smallest index among the newly
arising $`X`$ terms on its own row. Then $`0\le k<j`$, and the other
testers both have valuation at least $`k`$. This gives valuation
at least $`a+(p-1)(a-k)+2k\ge2a+i`$. If the processed factor
is the second, its cost is at most $`R_p+p^j-p`$ by (2) and the
third costs at most $`p^{j-1}`$. If the processed factor is the
third, its cost is at most $`R_p+p^{j-1}-p`$ and the second costs
at most $`p^j`$. Including the first factor, a common bound is

```math
p^i+R_p+p^{i-1}+p^{i-2}\le p^i+2d .
```

Here $`i\ge2`$, $`R_p\le\lceil2dp/(p+1)\rceil`$ and
$`p^{i-1}+p^{i-2}\le2d/(p+1)`$ since $`(p+1)^2\le2p^2`$.
Before each row use the external factors fit with at least
one spare position by the same estimates. This proves the
substitution, including the claimed cost of its result.

## Multiplicities

As in the ramified proof it suffices to show, for each product of
groups $`A_l(Q)`$ with total multiplicity $`n`$, pairing valuation
at least $`a m+\sum_i i b_i`$ at external budget
$`d(m-1)+\sum p^i b_i`$. Split groups with $`1<l<p`$ into
singletons up to a scalar unit.

First suppose $`m\ge2B+1`$. We argue by induction on $`n`$ for all
such choices of charges. If $`B=0`$, processing groups on their
rows at costs $`R_l\le dl`$ except for one last group, which uses
its row outright, gives the result. If there is a large group
of size $`l\ge p\ge3`$, process this group on its row and charge
it two full slots and $`\min(l-2,B)`$ other slots, using additional
full slots if necessary. Its valuation $`al`$ covers all the
charges and its tester costs at most $`r\le2d`$. The other factors
cost at most $`n-l`$ before the row use, which fits. If any factors
remain, their charges still have at least twice as many full
as nonfull slots plus one, so induction applies.

Otherwise all factors are singletons. Group each nonfull charge
with two full ones for the three-factor substitution. The total
tester costs fit since at least one full slot is left. To spell
out row legality, reserve one such full factor of cost one for the
last row use. Every other unprocessed group costs at most its
allocated tester cost, and there is one spare position within
the allocation of the current triple. Any remaining full factors
before the last can simply be replaced on their rows at cost
$`d`$. This proves the assertion in this case.

The only case still needed has $`b=0`$, so $`B\le1`$.
When $`B=1`$ its index is $`\beta`$ with $`A\le d`$. For $`m>1`$
process a first group as above, using $`l`$ full charges when
$`l\le m`$ and otherwise finishing at once. If $`l=m`$ and
another group remains, charge instead $`l-1`$ full and one
nonfull slot, leaving a full one for the last group. In that
case $`l=m>1`$ implies $`l\ge p`$, so $`R_l\le2d\le(l-1)d`$.
This leaves only $`m=B=1`$, with two singleton factors. Expand
the first through $`Y_\beta`$. Its terminal term can be used as
a tester of cost $`A`$, processing the second factor on its row.
For a term $`X_j`$ expand the second through $`Y_j`$. Process
the $`X`$ of least index $`k`$ on its row, keeping the other factor
as a tester of cost at most $`A`$ and valuation at least $`k`$.
The gain is at least $`a+(p-1)(a-k)+k\ge2a`$, as required.
The case $`B=0`$ was already proved. This establishes the width.

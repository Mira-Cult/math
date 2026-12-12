# Lower arities for powers of two

Use the notation and constructions of [the general theorem](pointed-ramified.md),
including its minimum (3), lower bound and pairing convention.
Here $`p=2`$ and $`3\le r\le6D-1`$, so $`2\le d\le3D`$ with
$`D=2^{a-2}`$. We prove the matching upper bound at every height.
Together with that proof this gives the exact width for
$`3\le r\le2P`$.

## Choosing charges

For each product of groups $`A_l(Q)`$ of total multiplicity
$`n=m+B`$, let $`m\ge1`$ slots be full and let the $`B`$ remaining
slots have indices $`k_i\in[0,a-1]`$ with prices $`L_i=2^{k_i}`$.
As in (3) it suffices for a minimizing tuple to show the valuation
and external budget

```math
V=am+\sum_i k_i,\qquad
                 S=d(m-1)+\sum_i L_i .                          \tag{1}
```

A slot of index $`k_i`$ has defect $`a-k_i`$. Choose a minimum
with all $`L_i<d`$ by replacing any dearer or equally priced slot
by a full one. Indices differ by at most one, since moving two
more distant indices one step each toward one another would
decrease cost at fixed $`n,V`$. Replace any pair of price $`2D`$
by a full slot and one at price $`D`$, preserving $`n,V`$ and
not increasing cost since $`d+D\le4D`$. Thus there is at most
one slot of defect one.

For $`B>0`$ put $`k=\min k_i`$, $`L=2^k`$, $`c=a-k`$, and let $`b`$
be the number of slots at $`k`$. We have the following bounds.
* Always $`m\ge B`$.
* If $`c\ge3`$, then $`m\ge3B+4`$.
* If $`c\ge4`$ or $`c=3,b\ge2`$, then $`m\ge7B+8`$.

Indeed deleting any set $`I`$ of $`v>0`$ nonfull slots must
destroy eligibility. Thus

```math
v_2(n!)-v_2((n-v)!)\ge1+\sum_{i\in I}(a-1-k_i),
  \qquad
  s_2(n-v)-s_2(n)\ge1+\sum_{i\in I}(a-2-k_i),                  \tag{2}
```

where $`s_2`$ counts binary ones. Write $`q=v_2(n)`$, so $`q\ge c`$
by deleting one slot at $`k`$. For $`v=2^{q-j}`$ with $`1\le j\le q`$
the digit difference in (2) equals $`j-1`$.

If $`c=1`$ we have $`B=1`$. At $`c=2`$ we get $`b<2^{q-1}`$ by taking
$`j=1`$ if possible, deleting only slots at $`k`$. Hence
$`B\le b+1\le2^{q-1}`$. For $`c\ge3`$ we similarly obtain
$`B<2^{q-c+1}`$ by taking $`j=c-1`$ and including one slot at $`k`$.
Thus $`m=n-B\ge(2^{c-1}-1)B+2^{c-1}`$. For $`c=3,b\ge2`$, deleting
two slots at $`k`$ gives $`q\ge5`$ since $`n-1`$ is odd. Now take
$`j=3`$ and include two such slots whenever $`B\ge2^{q-3}`$.
This contradicts (2), giving the remaining bound.

## One nonfull slot

We first prove (1) whenever $`B\le1`$ for the original groups,
with no lower bound on the prices. With all slots full, process
groups on their rows except for one last group, whose row is
used directly. Each processed group extracts $`al`$ powers and
costs $`R_l\le dl`$. If $`B=1`$, we can similarly remove a group
of multiplicity $`l<m`$ using full slots. The outside positions
before the row use fit since $`S\ge n-1`$. A sole group is
immediate. If $`m>1`$ and two or more groups remain, some group
indeed has $`l<m`$ since $`n=m+1`$. It remains to treat two singletons.

We record the two-factor argument also for modified singletons
$`2^jW`$ at indices $`0\le j\le k`$, with $`W`$ an integer-valued
polynomial of degree at most $`2^j`$ in the original residual,
and $`2^jW`$ divisible by $`P=2^a`$ on its row. Off the row this
costs $`2^j`$ at valuation $`j`$. To reach index $`k`$ in the first
factor, use repeatedly

```math
2^j W=2^{j+1}(W-W^2)/2+2^j W^2 .
```

The first summand is again allowed at the next index. If it
reaches $`k`$, use it as a tester and take the other row directly.
For a term $`2^jW^2`$ at $`j<k`$, its row supplies $`2a-j`$ powers.
If necessary expand the other factor up to index $`j`$ in the
same way. If it reaches $`j`$ or already had at least that index,
use it as a tester. If instead the other factor contributes
a square at an earlier index $`h<j`$, take that square on its
row, retaining the square at $`j`$ as tester. In either case
the tester costs at most $`L`$ and the gain is at least $`2a`$.
This proves the pair assertion.

## Prices at least $`d/3`$

We prove (1) for any charges with $`m\ge B`$, adjacent indices,
at most one of defect one, and $`d/3\le L_i\le d`$.
First process any group of size $`l\ge2`$ on its row. Charge
one full slot, then as many nonfull slots as possible up to
$`l-1`$, then further full slots if necessary. This pays for
$`R_l`$ since

```math
R_l\le d+\left\lceil\frac{d(l-1)}{l+1}\right\rceil
            \le d+(l-1)\lceil d/3\rceil .
```

The valuation $`al`$ suffices and, unless finished, at least
one full slot remains and the counts still satisfy $`m\ge B`$.
Thus it remains to treat singletons. If the minimum index
is zero take all slots of that index as testers, lowering $`B`$.
With no nonfull slots and unmodified singletons the claim
was already proved. In all remaining initial cases $`k\ge1`$.

Allow singletons $`2^j W`$ as above, with $`0\le j<k`$. When the
last slot of price $`L`$ is removed, increase $`k`$ by one if
higher-priced slots remain, and retain it if no nonfull
slots remain. In particular $`L\le d`$ always. On the row write
$`Q=P x`$ and require

```math
2^jW=P H,\qquad H=H_0(x)+2^{h+1}H_2(x)+2^{2h} H_*,
                  \qquad h=a-j,                                \tag{3}
```

where $`H_0`$ is integral affine, $`H_2`$ integral of degree at most
two, and $`H_*`$ arbitrary integral on the row. This holds initially
with $`j=0,H=x`$.

Use induction on $`n`$, then on $`\sum(k-j)`$ over the singletons.
In every row use the other factors cost at most $`(n-1)L/2\le S`$.
Charging an additional factor off its row at index $`j'`$ costs
at most $`L/2`$ and gives valuation $`j'`$. We will choose a factor
of least index $`j`$ for the row, and write $`t=k-j`$, $`h=a-j`$.
Thus the loss from each additional off-row factor is at most
$`h`$ for a full charge, $`t`$ for one of price $`L`$, and $`t+1`$
for one of price $`2L`$. Once all factors have been charged the
row can be used directly, with no extension cost. Otherwise
the extension and the additional testers must fit in the
decrease in $`S`$, and we use induction on the remaining factors.

Here is a step available whenever $`B\ge1`$. Write

```math
W=W^{2^t}+\sum_{u=1}^t(W^{2^{u-1}}-W^{2^u}).
```

Each difference multiplied by $`2^j`$ is allowed at $`j+u`$.
Indeed the difference is divisible by $`2^u`$ on integers,
and its degree is at most $`2^{j+u}`$. The new $`H`$ is

```math
2^{h(2^{u-1}-1)}H^{2^{u-1}}-2^{h(2^u-1)}H^{2^u}.
```

For $`u=1`$ this is $`H-2^h H_0^2`$ modulo $`2^{2h}`$.
For $`u=2`$ it is $`2^h H_0^2`$ to the same precision, and for
$`u>2`$ it vanishes to that precision. Thus (3) holds at the
new index. If $`j+u=k`$ take the factor as a tester, charging
one slot of price $`L`$. Otherwise the secondary induction applies.
Only the first term of the displayed expansion needs further work.
On its row this term including $`2^j`$ has valuation at least

```math
a+E,\qquad E=h(2^t-1),                         \tag{4}
```

with remaining tester $`H^{2^t}`$.

Suppose first $`B\ge2`$. Take this step, and in (4) charge a
full slot and two nonfull slots, including at least one of
price $`L`$. The extra loss is at most $`2t+1`$. Here $`h\ge t+2`$
since at most one nonfull slot has defect one.
If $`t=1`$, then $`E=h\ge3`$, and the leading part $`H_0^2`$
costs $`R_2\le d+L`$. Together with two testers of cost at most
$`L/2`$ this fits. For the rest at $`t=1`$ at least $`h+1`$ extra
powers are available by (3). At $`t\ge2`$ already
$`E\ge 2t+1+h`$. In these cases also charge a second full slot
off its row and pay the whole row cost $`r`$. This fits since
$`r+3L/2\le2d+2L`$. The remaining counts still have $`m\ge B`$.
If both counts have become zero use the direct row convention.

For $`B=0,1`$ with $`m=1`$ use a single row or the pair assertion.
For $`m\ge2`$ we ordinarily take the least-index factor directly
on its row by (3). Its affine term costs $`d`$ for one full charge.
For the quadratic term we have $`h+1`$ extra powers, so charge
another full slot off its row. This costs in total
$`R_2+L/2\le2d`$. For the last term we have $`2h`$ extra powers,
so charge two further slots off their rows, or all remaining
if fewer. If $`B=1`$ include its nonfull slot. This costs
$`r+L\le2d+L`$ with the nonfull slot, or at most $`3d`$ without it.
As before use the direct convention if no factors remain.

The only exception needed here is $`m=2,B=1`$, to avoid leaving
just one nonfull slot in the quadratic step. At $`t=1`$ the extra
$`h+1`$ powers cover both remaining factors directly. At $`t\ge2`$
use the step (4) instead, where $`E\ge h+t`$ also covers both
remaining factors. This completes the induction.

## Prices below $`d/3`$

Consider a nonfull slot at index $`k`$ of price $`L=2^k<d/3`$ and
seven full slots. Eight original singleton residuals may be
replaced using row legality by testers of cost at most $`7d+L`$
with valuation at least $`7a+k`$. Each row use has external cost
at most $`7d+L-1`$ besides any testers outside these eight.
For $`k=0`$ simply retain one raw factor and replace seven on their
rows at cost $`d`$ each.

For $`k>0`$ use the iteration

```math
W_0=Q,\quad W_{j+1}=(W_j-W_j^2)/2,\quad
 Y_j=2^jW_j,\quad X_j=2^jW_j^2 .
```

Here

```math
Y_j=Q E_j,\qquad E_j=\prod_{s\lt j}(1-W_s).
```

Thus on the row $`X_j=2^{2a-j}x^2 E_j^2`$ with $`x=Q/P`$.
The remaining tester costs at most $`R_2+2^{j+1}-2`$,
using the integer-valued polynomial $`E_j^2`$ of degree at most
$`2^{j+1}-2`$.

Split the eight factors into four pairs. For each pair in turn
expand its first member as $`Y_k+\sum_{j<k} X_j`$. For a term
$`Y_k`$ take the other member on its row, gaining $`a+k`$ at cost
$`d+L`$, and process every later pair as two full slots.
For a term $`X_j`$ expand the other member through $`Y_j`$ by
the same formula. If it reaches $`Y_j`$, take $`X_j`$ on its row
and retain $`Y_j`$ as a tester. If it contributes $`X_s`$ for
$`s<j`$, take $`X_s`$ on its row and retain $`X_j`$ as a tester.
In both cases the valuation is at least $`2a`$ and the cost
is at most

```math
R_2+3L/2-2\le 2d .
```

Indeed in the first case the extra cost beyond $`R_2`$ is
$`2^{j+1}-2+2^j`$, and in the second it is $`2^{s+1}-2+2^{j+1}`$.
Continue to the next pair. If no pair uses $`Y_k`$, the cost fits
because

```math
4(R_2+3L/2-2)\le 7d+L
```

by $`R_2\le\lceil4d/3\rceil`$ and $`d\ge3L`$. These estimates
also ensure a spare position in the current pair before every
row use. Indeed its allocated extension has cost at least one
and the later unprocessed pairs cost just two positions each.
This proves the claimed substitution.

## Combining the sizes

Apply the preceding estimates to the minimum chosen above.
If there is no price below $`d/3`$ or $`B\le1`$ we are done.
Otherwise $`c\ge3`$ because $`d\le3D`$.

First take the case $`m\ge7B+8`$. Process any group $`l\ge3`$
on its row, charging $`g=\min(B,l-2)`$ nonfull slots and $`l-g`$
full slots. These pay for $`R_l\le2d`$ and the new counts still
satisfy $`m\ge7B+8`$ if any nonfull slots remain. If there are
two groups of size two, process both and charge three full
slots and one nonfull slot. This fits since $`2R_2\le3d`$
for $`d\ge2`$, and again preserves the count bound. In these
steps the first row fits since $`S\ge n-1`$, and for two groups
the second row fits since the first extension costs at most
the allotted total minus one and the remaining raw factors
cost at most the remaining budget plus one.

If any nonfull slots remain, there is now at most one group
of size two and no larger one. Process that group if present
using two full slots. On the singleton product use the
eight-factor substitution for each price below $`d/3`$, leaving
at least one full slot and at least as many full as remaining
nonfull slots. The raw factors outside a substitution again
cost at most their remaining budget plus one, covered by the
spare position. Finish by the result for prices at least $`d/3`$.

The only remaining possibility has $`c=3,b=1`$ and $`B\ge2`$.
Then exactly one nonfull slot has price below $`d/3`$, as the
other prices are $`D`$. We have $`m\ge3B+4`$. If a group of size
$`l\ge3`$ occurs, process it as above, including the cheapest
slot, and use the result for larger prices on all that remain.
If a group of size two occurs, charge one full slot and one
of price $`D`$, paying for $`R_2\le d+D`$ and preserving
$`m\ge3B+4`$. Repeat as necessary, using the one-slot argument
if $`B`$ becomes one. Otherwise all factors are singletons.
Use the eight-factor substitution once, leaving at least
$`m-7\ge B-1`$ full slots to proceed with the larger prices.
This completes the proof.

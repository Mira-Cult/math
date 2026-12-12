# Exact prescribed-mass widths through twice the input exponent

Use the model and notation of [the low-arity theorem](pointed-cyclic.md).
Fix a prime $`p`$ and $`a\ge2`$. Put

```math
P=p^a,\quad \beta=a-1,\quad A=p^\beta,\quad D=A/p,\quad d=\lceil r/2\rceil.
```

For a finite abelian group of exponent $`P`$, take arity-$`r`$ addition,
singletons and any other subgroup cosets of arity at most $`r`$. Throughout, $`3\le r\le 2P`$.

**Theorem.** With $`p`$-torsion-free abelian coefficients and mass of finite
[$`p`$-height](pointed.md) $`h`$, the least pointed width equals $`r+t`$
for the minimum $`t`$ in (3) below. The upper bound uses just local
legality and the empty pin. The lower bound works for any mass in
$`p^hM`$, including with torsion.

This proof treats the lower bound throughout and the upper bound for

```math
2(2p-1)D-1\le r\le 2P .               \tag{1}
```

[Odd primes](pointed-bundles.md) and [powers of two](pointed-binary.md)
are treated separately below this arity range. In (1) we have
the simpler formula

```math
t=\min\{d(m-1)+A b:m\ge1,\ b\ge0,\ m+v_p((m+b)!)\ge h+1\}.   \tag{2}
```

The minimum ranges over integers.

## The minimum and lower bound

The asserted general value of $`t`$ is the minimum of

```math
d(m-1)+\sum_{i=0}^{a-1}p^i b_i,\qquad
 m-\sum_i(\beta-i)b_i+v_p((m+\sum b_i)!)\ge h+1,               \tag{3}
```

over integers $`m\ge1`$ and $`b_i\ge0`$. In the range (1) this
reduces to (2). Indeed when $`m>1`$ and a slot
of index $`i<\beta`$ occurs, replace one $`m`$ and that slot by slots
of indices $`\beta,i+1`$. This preserves eligibility and does not increase
cost since $`d\ge A+(p-1)D`$. Repeat. A tuple with $`m=1`$ and any slot
below $`\beta`$ cannot minimize. Writing $`n=1+\sum b_i`$, we have

```math
A(p-1)h\le A(n-1)-A(p-1)\sum_i(\beta-i)b_i
                  <\sum_i p^i b_i
```

by $`v_p(n!)\le(n-1)/(p-1)`$. Yet cost at most $`A(p-1)h`$ is attained
in (2). Take the largest power $`n`$ of $`p`$ with $`n\le(p-1)h+1`$,
put $`m=h+1-(n-1)/(p-1)`$, and take $`b=n-m`$. Then $`1\le m\le n`$
by maximality. Since $`v_p(n!)=(n-1)/(p-1)`$ at this power,
the tuple is eligible, and the cost bound follows from $`d\le P`$.

For fixed $`p,a,r`$ the limiting slope of $`t`$ in $`h`$ is
$`d(p-1)/p`$. In fact for each eligible tuple of cost $`s`$ in (3),

```math
(p-1)(h+1)\le pm-1+\sum_i(1-(p-1)(\beta-i))b_i
                          \le (p/d)(s+d)-1 .
```

Use $`d\le p A`$ and $`v_p(n!)\le(n-1)/(p-1)`$.
Conversely we may take all $`b_i=0`$ and
$`m=(p-1)h/p+O(\log(h+2))`$ by
$`v_p(m!)=m/(p-1)+O(\log(m+1))`$. At $`d=P`$ the two bounds from
(2) and the last display give the exact value $`A(p-1)h`$.

For the lower bound over the entire range $`3\le r\le 2P`$,
use the [graph construction](pointed-cyclic.md#one-large-component)
for exponent $`P`$, with the source polynomial refined as in
[the square case](pointed-square.md#the-lower-bound). For every
positive support size $`s<d`$ require vanishing in the Taylor expansion
at one to precision

```math
w(s)=a-\lfloor\log_p s\rfloor.
```

This works with exactly the same Hasse coefficient argument. The
precisions are nonincreasing, $`d\le P`$, and the all-linear exception
satisfies $`v_p\binom P s=a-v_p(s)\ge w(s)`$. For clarity the valuation
follows from $`\binom{P-1}{s-1}`$ being a unit by expansion modulo $`p`$.
The pair-spanning proof works over each residue ring and the path
construction uses $`r\ge2s+1`$. Lift the corrections to integers as
there. Since $`w(1)=a`$, pure powers disappear modulo $`P`$ as required.

In an observation term, let $`m`$ count active differences seeing at
least $`d`$ positions and $`b_i`$ those seeing $`s<d`$ with
$`p^i\le s<p^{i+1}`$. Its valuation is at least

```math
-m+\sum_i(\beta-i)b_i-v_p((m+\sum b_i)!).
```

Indeed evaluation at $`T=-1/p`$ costs one power of $`p`$ per active
difference plus the factorial valuation, whereas the smaller
projections each supply $`w(s)`$ powers. On restricted contexts at
width $`r+t-1`$ the same discount gives $`dm+\sum_i p^i b_i\le d+t-1`$.
If $`m=0`$ use the formal full slot of the square-case argument.
A core hit by the boundary can be counted as full for free within
the discount. In all other cases at most $`t`$ units of cost remain,
so upgrade an occupied slot if there is one. This can only worsen
the denominator bound. Thus (3) gives valuation at least $`-h`$.
All support, pin, clearing and incidence arguments are unchanged,
including the invisible-row example at $`h=0`$.

## Upper bound and a product estimate

Assume (1) for the rest of this proof.
Use the [rational pairing convention](pointed-square.md#the-upper-bound)
and the contradiction $`\sum_i Q_i=C`$ from the low-arity proof.
Each $`Q_i`$ is a sum of integer unary functions and constants, and
on its legal row $`Q_i=P B_i`$. Use

```math
A_l(Q)=\frac{1}{l!}\prod_{j=0}^{l-1}(Q-Pj),\qquad A_0=1.
```

Write $`R_l=\min(r-1,\lceil rl/(l+1)\rceil)`$ as in
[the scope rules](pointed-square.md#scope-and-divisibility-rules).
In particular an integer-valued polynomial in $`B_i`$ of degree $`l`$
has an integral extension of cost at most $`R_l`$, where cost means
being a sum of tests on that many variables. Any integer-valued
polynomial of degree $`l`$ in $`Q_i`$ has cost at most $`l`$, by its
binomial expansion and Vandermonde. A budget $`s`$ means the assertion
holds also in the presence of any integral tester on $`z`$ variables
if the available width is at least $`r+s+z`$. Integrality below may
equivalently be taken over $`\mathbb Z_{(p)}`$.

We will prove that for any product of groups $`A_l(Q)`$ of total
multiplicity $`n>0`$, the pairing has valuation at least

```math
\beta n+1\quad\text{at budget}\quad A(n-1).       \tag{4}
```

This suffices. For any $`m+b=n`$, $`m\ge1`$, we then get valuation
$`am+\beta b`$ at budget $`d(m-1)+A b`$. Use induction on $`m`$ starting
at (4). A group with $`l<p`$ may be split into $`l`$ singletons
$`Q-jP`$ times a scalar unit. While $`m>1`$ use any one group of
multiplicity $`l`$ on its row, gaining valuation $`al`$ and extracting
a tester of cost $`R_l`$. The full row fits since the other factors
cost at most $`n-l`$. If $`l=n`$ we are done. Otherwise use induction
on the remaining groups with $`m'=\max(1,m-l)`$ and $`b'=n-l-m'`$.
The new budget decreases by

```math
Al+(d-A)(m-m')\ge d+A(l-1)\ge R_l .
```

For $`l=1`$ this is clear. For $`l=p`$ use
$`R_p\le\lceil2dp/(p+1)\rceil`$ and $`d\le pA`$. For $`l>p`$ use
$`R_l\le2d`$. The gained valuations suffice since $`m'+l\ge m`$.

Now take a minimizing tuple in (2). Expand $`A_n(C)`$ as the sum of the
products by the falling factorial addition identity. Since
$`v_p(C)\le\beta`$, we have $`v_p(A_n(C))\le\beta n-v_p(n!)`$.
The pairing would place the mass in $`p^{m+v_p(n!)}M'`$ with
$`M'=M\otimes\mathbb Z_{(p)}`$, contradicting its height.

## Changing the residuals

To prove (4), allow groups $`A_l(p^j W)`$ with $`0\le j\le\beta-1`$,
also $`j=\beta`$ for singletons. As usual split each group of
multiplicity strictly between $`1`$ and $`p`$ into singletons, absorbing
shifts by multiples of $`P`$ in their residuals. The function $`W`$
is an integer-valued polynomial in its original $`Q`$ of degree at most
$`p^j`$. Require on the row

```math
p^j W=P H(B),\qquad
 H(B)\equiv H_0(B)\pmod {p^{(a-j+1)(p-1)}},                    \tag{5}
```

where $`H`$ and the affine $`H_0`$ have integral coefficients.
This is a coefficientwise congruence. It holds initially with $`j=0`$ and
$`H=B`$. It is preserved under the indicated shifts. The cost away
from the row is at most $`l p^j`$ with valuation at least
$`jl-v_p(l!)`$, by writing the group as a product of $`l`$ shifted
factors divided by $`l!`$.

Proceed by induction on $`n`$ and then on $`\sum l(\beta-j)`$.
A single group follows from its row. Charge a singleton at
$`j=\beta`$ as a tester of cost $`A`$ and valuation $`\beta`$, and use
induction. A group with $`l\ge2p`$ can be processed outright on its
row, extracting $`al`$ powers at cost at most $`r\le Al`$. In both
cases use (4) on the other groups. Henceforth all groups have
$`l=1`$ or $`p\le l\le2p-1`$ and all $`j\le\beta-1`$.
The case where every $`j=\beta-1`$ is proved separately below.

Otherwise choose a group of least $`j`$ and, within that class,
greatest $`l`$. For this step and its budget check put $`t=\beta-j\ge2`$. Use

```math
W=W^{p^k}+\sum_{u=1}^k(W^{p^{u-1}}-W^{p^u}),\qquad
 k=\begin{cases}t&l=1,\\ t-1&l\ge p.\end{cases}
```

Expand $`A_l`$ on this sum by the addition identity. Each difference
multiplied by $`p^j`$ is an allowed residual at index $`j+u`$.
Indeed adjacent powers are congruent modulo $`p^u`$ on integers, so
division gives the required integer-valued polynomial. On the row
the new $`H`$ equals

```math
p^{(a-j)(p^{u-1}-1)}H^{p^{u-1}}-p^{(a-j)(p^u-1)}H^{p^u}.
```

For $`u=1`$ this agrees with the old affine part at the new precision,
and for larger $`u`$ one can take zero as affine part. Terms not
involving the summand $`W^{p^k}`$ are thus covered by induction.

In any other term use the entire chosen row, which fits since the
other groups cost at most $`A(n-l)`$. Suppose $`L\ge1`$ copies come
from the $`W^{p^k}`$ part. On the row its residual is $`P`$ times a
multiple of $`p^{(a-j)(p^k-1)}`$. From
$`\binom xL=(x/L)\binom{x-1}{L-1}`$, the whole chosen row therefore
supplies valuation at least

```math
\beta l+K,\qquad
 K=l+(t+1)(p^k-1)-\mathbf1_{l\ge p}.                            \tag{6}
```

We give below a budget check for the extracted integral row tester.
It suffices in most cases to take its cost to be the full $`r`$.

## Budget check

For each remaining group of multiplicity $`l'`$ at index $`j'`$ write
$`u=\beta-j'`$ and set

```math
s=u l'+\mathbf1_{l'\ge p},\qquad
         w=l'(1-p^{-u}).
```

Here $`1\le u\le t`$, and $`l'\le l`$ if $`u=t`$. Charging that group
off its row costs $`A(l'-w)`$ and loses $`s`$ powers from $`\beta l'`$.
If the sum of $`s`$ over the remaining groups is less than $`K`$, (6)
already proves the target. Otherwise discard any proper subset
of these groups of total $`s`$ at most $`K`$, charging them off their
rows, and use induction on those left. This meets the target, with
room for the extracted row tester of cost

```math
A(l+\textstyle\sum_{\rm discarded} w). \tag{7}
```

If just one group remains, using its row directly also saves
$`A(l'-1)`$ beyond (7), since then no external budget is needed.
These rules work at any higher $`K`$ when an extra power has
been extracted.

Choose the discarded subset by including groups until just before
the next would exceed $`K`$, retaining at least one. Its sum of $`s`$
is at least $`K-s_{\max}`$. The ratios $`w/s`$ are at least
$`(1-p^{-t})/(t+1/p)`$. Indeed the function
$`(1-p^{-u})/(u+1/p)`$ decreases on positive integers, by
$`(p-1)(u+1/p)\le p(p^u-1)`$. We check (7) in detail.

We give a precision rule for cases where the full $`r\le2pA`$ is
not immediately affordable. In units of $`A`$ write $`\Delta_v`$ for
the maximum room (7) with $`K`$ increased by $`v`$, including any
single-group saving. Count this room as infinite if the remaining
total $`s`$ is strictly smaller than $`K+v`$. These quantities are
nondecreasing. In (6), collect all terms involving the pure
power before extracting the indicated valuation, using the
addition identity again. Their residual tester is

```math
\frac{\binom{H}{l}-\binom{H-p^gH^{p^k}}{l}}
          {p^{g-\mathbf1_{l\ge p}}},\qquad
                g=(t+1)(p^k-1).                                \tag{8}
```

This is a polynomial in $`H`$ over $`\mathbb Z_{(p)}`$, since
$`v_p(l!)=\mathbf1_{l\ge p}`$. Through precision
$`e\le(t+2)(p-1)`$ we can replace $`H`$ by $`H_0`$ by (5).

If this tester agrees modulo $`p^e`$ with an integral polynomial
in $`B`$, then modulo $`p^{v+1}`$ for $`0\le v<e`$ it agrees with
one of degree at most $`(v+1)p-1`$. Expand that polynomial in
ordinary falling factorials and drop orders whose factorials
are divisible by $`p^{v+1}`$. Thus it suffices to have

```math
\Delta_v\ge 2p-\frac{2}{v+1}\quad(0\le v<e),\qquad
         \Delta_e\ge2p.                                         \tag{9}
```

Indeed use successive differences of these approximations,
extracting $`p^v`$ and extending the quotient as an integer-valued
polynomial at cost $`R_{(v+1)p-1}`$. The ceilings fit since the
room in positions is integral. Finally the remaining error
has the full row cost. In particular $`e=0`$ means that the
full row is available outright.

### Smaller indices

* If $`t\ge3`$ and $`l=1`$, use $`s_{\max}\le t(2p-1)+1`$. Then
  $`K-s_{\max}\ge(t+1)p^t-2pt-1\ge2pt+2`$. This gives
  $`\Delta_0\ge1+2p(1-p^{-t})\ge2p`$ by the ratio bound.
  If $`l\ge p`$ the same bound on $`s_{\max}`$ gives
  $`K-s_{\max}\ge p-3+(t+1)p^{t-1}-2pt\ge pt+2`$,
  except at $`t=3,p=2`$. These elementary inequalities hold at
  the first stated $`t`$ and persist on increasing $`t`$. Since
  $`pt+2\le p^t`$, the ratio bound again gives $`\Delta_0\ge2p`$.
  In the exception for $`l=2`$ one has $`K=13`$, $`s_{\max}\le7`$
  and ratio at least $`1/4`$. This gives (9) at $`e=2`$.
  For $`l=3`$ one has $`K=14`$, $`s_{\max}\le10`$ and the same
  ratio, so $`\Delta_0\ge4`$.
* For $`t=2,l=1`$, $`K=3p^2-2`$ and $`s_{\max}\le2p`$ by the tie rule.
  For $`p\ge3`$ this gives $`K-s_{\max}\ge4p+2`$ and
  $`\Delta_0\ge1+2p(1-p^{-2})\ge2p`$. At $`p=2`$ the ratio is
  at least $`1/3`$ by checking the possibilities, since at $`u=2`$
  only singletons occur. Thus $`\Delta_v\ge3+v/3`$, enough for
  (9) at $`e=3`$.

### The case $`t=2,l\ge p`$

Here $`K=l+3p-4`$. First suppose $`p\ge3`$. We prove
$`\Delta_0\ge2p-1/p`$ and $`\Delta_6\ge2p`$, with the sole exception
$`p=3,l=5`$ where for the first bound use $`\Delta_1`$ instead and
$`\Delta_0\ge l=5`$. This implies (9) at $`e=6`$. Call a remaining
group large when its size $`l'`$ is at least $`p`$.

* If a large group at $`u=2`$ occurs, discard it. Its
  $`s\le2l+1\le K`$ (use $`K+1`$ for the exception) and its
  $`w\ge p-1/p`$. This gives both bounds unless $`l=l'=p`$.
  If it is the sole remaining group, use instead its single-group
  saving, noting that $`s<K`$ when $`l=l'=p`$. In the latter size
  case and with other groups present, at $`K+6=4p+2`$ discard
  the indicated group and one more, since each $`s\le2p+1`$.
  If only these two remain, either their total $`s`$ is smaller
  than $`K+6`$ or both are large, in which case retain one and
  use its single-group saving.
* Otherwise all large groups have $`u=1`$. Any such group has
  $`s\le2p`$ and $`w\ge p-1`$. This suffices when $`l>p`$.
  If $`l=p`$ and some $`l'\ge p+1`$, choose such a group for
  $`w\ge p-1/p`$ and discard a further group at $`K+6`$ as above.
  If $`l=p`$ and all large groups have size $`p`$, discard two
  if available. Their total $`s`$ is $`2p+2\le K`$ and their
  total $`w`$ at least $`p`$. If only these two remain use a
  single-group saving instead of one of the discards.
  With just one large group discard it and one singleton
  at $`K`$, and it and two singletons at $`K+6`$. These choices
  pay $`w\ge p-1/p`$ and $`w\ge p`$, respectively. Whenever too
  few groups are available to do this and retain one, the total
  $`s`$ is already strictly below the respective limit.
* With only singletons use $`s_{\max}\le2`$ and ratio at least
  $`(1-p^{-2})/2`$. Here $`K-2\ge4p-6`$, giving the asserted
  bounds directly.

Now suppose $`p=2`$. For $`l=3`$ one has $`K=5`$ and $`\Delta_0\ge3`$.
At $`K+2`$ discard any large group, since $`s\le7`$ and $`w\ge1`$,
or use its single-group saving if it is the only group left.
With only singletons use $`s_{\max}\le2`$ and ratio at least $`3/8`$.
Thus $`\Delta_2\ge4`$, giving (9) at $`e=2`$.

For $`l=2`$ one has $`K=4`$. By the tie rule the possible $`(s,w)`$
are

```math
(1,1/2),(2,3/4),(3,1),(4,3/2),(5,3/2).
```

We claim

```math
\Delta_0\ge2,\quad \Delta_1\ge3,\quad
      \Delta_2\ge7/2,\quad \Delta_6\ge4 .
```

The first is immediate and with only singletons the others
follow from the ratio $`3/8`$ as before. At $`K+1=5`$ discard any
large group or use its single-group saving. At $`K+2=6`$ either
discard a group of $`s=4,5`$ if present, or a group of $`s=3`$
and any further group. At $`K+6=10`$ discard two large groups
or one large group and two singletons. As above when too few
groups remain use the strict bound on the total $`s`$ or retain
one large group for its saving.

To use these bounds, (8) here is

```math
2H^3-H^2-8H^4 .
```

Its derivative is divisible by four at every integer, hence
$`H`$ may be replaced by $`H_0`$ modulo $`64`$ in the expression,
since $`H-H_0`$ is divisible by $`16`$. For $`v=0,1`$ apply the
degree rule (9). For $`2\le v\le5`$ retain degree at most four,
which fits since $`R_4\le7A/2`$. Indeed at $`v=1`$ the approximation
modulo four has degree at most three, so all subsequent
differences have degree at most four. At $`v=6`$ the whole row
is affordable. This finishes the budget check.

## The terminal step

Now every group is at $`j=\beta-1`$. Divide out $`D^n`$ throughout.
The desired valuation becomes $`n+1`$ at budget $`p(n-1)D`$.
The groups now have the form

```math
F_l(W)=\frac1{l!}\prod_{b=0}^{l-1}(W-p^2 b),\quad
  W=p^2H(B)\text{ on the row},\quad H\equiv H_0\pmod {p^e},
```

where $`e=3(p-1)`$ for odd $`p`$ and $`e=4`$ for $`p=2`$.
For the latter improve the pointwise precision of (5) by one.
Indeed $`(H-H_0)/8`$ is an integral polynomial in $`B`$, hence
affine modulo two, so change $`H_0`$ by eight times an affine lift.
Every $`W`$ is integer-valued of degree at most $`D`$ in its
original residual. Every group has $`l=1`$ or $`p\le l<2p`$.

Write costs in units of $`D`$. Thus the whole row costs at most
$`2p^2`$ and a single $`W`$ costs one. We claim valuation $`V`$
at external budget

```math
c(n,V)=n+(p-1)V-(2p-1)                              \tag{10}
```

for all-large products at $`1\le V\le2n`$, and for arbitrary
products at $`2\le V\le n+1`$. This suffices with $`V=n+1`$.

### Products of large groups

For $`l\ge p`$ the expansion away from the row consists of terms
of valuation at least zero at cost $`l`$, or valuation at least
$`-1`$ at cost $`l-(p-1)`$. Indeed write $`W`$ as a sum of integral
tests of cost one and apply the falling factorial addition
identity. An individual negative valuation requires at least
$`p`$ copies at one test, and $`l<2p`$.

A single group follows from row legality since $`c(n,V)\ge0`$.
Otherwise reserve a largest group of multiplicity $`L`$, and
consider another group of multiplicity $`l`$. Use induction on
the number of groups. If $`V<2L`$, expand the chosen group away
from its row. Its two types use induction at $`V`$ and $`V+1`$
respectively on the other groups. The remaining capacity in
valuation is at least $`2L`$, and (10) pays for the stated costs.

When $`V\ge2L`$ take the chosen row, which fits since
$`c(n,V)\ge n-l`$. For the moment exclude the case $`V=2l=2p`$.
The result on the row is

```math
p^{2l}\binom{H_0}{l}+p^{2l+g}J,\qquad g=e-1\ge3 ,
```

with $`J`$ integral, by $`v_p(l!)=1`$. For the leading term apply
induction at $`V'=\max(1,V-2l)`$. Its tester of cost $`R_l/D`$
fits in $`l+(p-1)(V-V')`$. Indeed when $`l>p`$ this is at least
$`l+(p-1)(2l-1)\ge2p^2`$. For $`l=p`$ we have $`V>2l`$ and use
$`R_p/D\le(2p-1)p`$, immediate from $`r\le2p^2D`$.

For the error, if $`V\ge2l+3`$ use induction at
$`V'=\max(1,V-2l-g)`$, paying for the whole row since
$`l+(p-1)(2l+2)\ge2p^2`$. Otherwise write $`V=2l+\epsilon`$,
$`0\le\epsilon\le2`$. Keep the reserve and expand the other
remaining groups successively away from their rows, stopping
at $`3-\epsilon`$ negative-valuation terms. When the stopping
count is reached, use induction with target one on the groups
left. Indeed the required valuation there is at most $`3-g\le0`$,
and the budget saved including those terms is at least

```math
l+(p-1)(V-1)+(3-\epsilon)(p-1)\ge2p^2 .
```

If it is not reached, the total loss including the reserve
is at most $`3-\epsilon`$, also covered by $`g`$.

In the excluded case all groups have size $`p`$. Use

```math
W=pJ(W)+p!F_p(W),\qquad
 J(W)=\frac{W-\prod_{b=0}^{p-1}(W-p^2 b)}p .                     \tag{11}
```

The polynomial $`J`$ is integer-valued by Frobenius and
$`J(W)`$ costs $`p`$. Solve (11) for one $`F_p`$. For the term
$`-J(W)/(p-1)!`$ use induction at $`V`$ on the remaining groups.
For $`W/p!`$ take $`W`$ as one tester and use induction at $`V+1`$,
which fits (10), provided $`n\ge3p`$. For $`n=2p`$ we need
$`W F_p`$ at valuation $`2p+1`$ with budget $`2p^2-2p+1`$.
Use the row of $`W`$ with $`F_p`$ as tester. The error after
replacing $`H`$ by $`H_0`$ has valuation at least
$`2+e-1\ge2p+1`$, including the loss on $`F_p`$. For the leading
term $`H_0`$ costs $`d/D\le p^2`$, so take the remaining group on
its row directly. This proves the all-large case.

### Inserting singletons

Induct on the number of singleton factors, using the all-large
case as base. For $`n=1`$ the assertion follows from the row.
For $`V\le n`$ take one singleton as a tester and use induction
at $`V`$ with $`n-1`$. For $`V=n+1`$ expand that singleton by (11).
For $`pJ(W)`$ apply induction at $`V-1`$ on the other groups,
using the new tester of cost $`p`$. For $`p! F_p(W)`$ apply
induction at $`V-1`$ on the product with that large group in
place of the singleton. Both arguments fit exactly since

```math
c(n,V)=p+c(n-1,V-1)=c(n+p-1,V-1).
```

This proves (10) and completes the upper bound.

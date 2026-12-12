# Exact low-arity pointed widths with arbitrary abelian coefficients

We begin with finite cyclic coefficients and then pass to
[arbitrary abelian groups](#arbitrary-abelian-coefficients).
Take the addition and singleton template on any finite abelian group
of exponent $`P=p^a`$, $`a\ge2`$, with any additional subgroup cosets of
arity at most $`r\ge3`$. Use coefficients $`\mathbb Z/p^e\mathbb Z`$
and mass $`p^h`$, $`0\le h<e`$. Put $`d=\lceil r/2\rceil`$ and
$`\delta=a-e+h`$. Write $`T_h`$ for the integer minimum from the
[low-arity theorem](pointed-cyclic.md), namely

```math
T_h=\min\{d(m-1)+b:m\ge1,\ b\ge0,\
                         m-(a-1)b+v_p((m+b)!)\ge h+1\}.
```


**Theorem.** If $`d\le p`$, the exact width is $`r+t`$ with

```math
t=\begin{cases}
  \max(T_h,p^\delta-1),&e\le a,\\
  \max(T_h,p^\delta+d-2),&a\lt e\lt a+h,\\
  T_h,&e\ge a+h.
 \end{cases}
```

The upper bounds use only locally legal compatible tables.
For the lower bounds reducing the integer witnesses
gives $`T_h`$. The instances for the other terms use signed laws
on a number of active sources.

When $`e\le a`$ put $`F=p^{a-e}`$. Two ranges extend to larger $`d`$.

* If $`d\le(p-1)F`$, the exact width is $`r+p^h F-1`$.
* For $`h=1`$ and $`d\le(2p-1)F`$, the exact width is
  $`r+\max(pF,d+F)-1`$.

The $`h=0`$ statement at arbitrary $`r`$ follows also from
[abelian addition](abelian-width.md).

## Residuals and scope

For an inconsistent system take the lifted contradiction
$`\sum_i Q_i=C`$ as in [the low-arity theorem](pointed-cyclic.md), choosing $`v_p(C)=a-1`$.
Indeed one may multiply the separating character by a power of
$`p`$ so that the detected class has order $`p`$ before lifting.
The $`Q_i`$ are sums of integer unary terms, every $`Q_i`$ vanishes
modulo $`P`$ on its row, and $`B_i=Q_i/P`$ there has an integral
extension that is a sum of tests on at most $`d`$ variables.

Put $`c=C/p^{a-1}`$, $`B=\sum_i B_i`$, using those extensions.
For all $`j\ge1`$ the function $`\binom{B_i}j`$ on a legal row has
an extension of scope at most $`r-1`$ by recovering one character
value as in the low-arity theorem. Write $`L`$ for pairing with
compatible locally legal tables. The scope cost of a sum of tests
is bounded by the maximum of their individual scopes, and products
use the sum of the bounds. In particular $`\binom{Q_i}j`$ has cost
at most $`j`$ by Vandermonde on the unary summands. All coefficients
prime to $`p`$ are invertible in the given coefficient group.
We use the notation $`(x)_j=x(x-1)\cdots(x-j+1)`$.

## Upper bound when $`e>a`$

We first prove a contraction with adjustable precision. Let
$`0\le u\le a-1`$, put $`J=p^u`$, and let $`g`$ be an integer tester.
Then

```math
cL(g)\equiv pL(Bg)\pmod{p^{e-a+1+u}}           \tag{1}
```

at width $`r`$ plus the cost of $`g`$ and an additional $`J+d-2`$
positions. For $`u=0`$ no additional positions are needed, by
replacing $`Q_i`$ by $`P B_i`$ on its row and summing.

For $`u>0`$ consider

```math
\binom C J=\sum_{\sum l_i=J}\prod_i\binom{Q_i}{l_i}.
```

For a product $`H`$ on the right and $`l_i>0`$ set

```math
Y_i=L\left(gB_i\binom{Q_i-1}{l_i-1}
                         \prod_{j\ne i}\binom{Q_j}{l_j}\right).
```

Row legality gives $`L(gH)=(P/l_i)Y_i`$ with $`P/l_i`$
$`p`$-integral. For another positive $`l_j`$ we can perform the
same operation in $`Y_i`$, since the cost outside row $`j`$ besides
$`g`$ is at most $`J+d-1-l_j`$. Thus

```math
Y_i=(P/l_j)Y_{ij},\qquad Y_j=(P/l_i)Y_{ij}
```

with the same pairing $`Y_{ij}`$ containing both replacements.
Choose $`i`$ with $`v_p(l_i)`$ least. Then $`Y_j=(l_j/l_i)Y_i`$
exactly, as seen by multiplying the first identity by this
$`p`$-integral ratio. Consequently

```math
L(gH)=\frac P J\sum_{i:l_i>0}Y_i.
```

Summing by Vandermonde over all products gives

```math
\binom C J L(g)=\frac P J\binom{C-1}{J-1}L(gB).
```

The second binomial is a unit at $`p`$ since $`J\mid C`$.
Writing the first binomial as $`C/J`$ times the second proves (1).

### Mixed falling factorials

Take a minimizing pair $`m,b`$ for $`T_h`$, breaking ties by least $`b`$.
Write $`n=m+b`$, $`v=v_p(n!)`$. We have $`m\le h+1`$ by comparison
with $`(h+1,0)`$. When $`b>0`$,

```math
m\ge a+(a-1)b.                              \tag{2}
```

Indeed $`v-v_p(m!)\ge1+(a-1)b`$ by comparison with $`(m,0)`$.
For $`p\ge3`$ use $`v\le(n-1)/(p-1)`$ to get
$`m\ge p+((a-1)(p-1)-1)b`$, which implies (2).
For $`p=2,a\ge3`$ the binary digit sum satisfies
$`s_2(m)\ge 2+(a-2)b`$, giving $`m\ge2^{2+(a-2)b}-1`$, enough for (2).
For $`p=a=2`$ the test quantity is $`2m-s_2(m+b)`$, so $`b<m`$ by
comparison with the next power of two. The case $`b=m-1`$ is
impossible since $`s_2(2m-1)\ge s_2(m)`$. This proves (2) and
in particular $`b\le m`$.

Use (1) at $`g=(B)_j`$ and $`u=\max(0,\delta-j)`$, giving

```math
(c-pj)L((B)_j)\equiv pL((B)_{j+1})\pmod{p^{h+1-j}} .           \tag{3}
```

For $`0\le j\le m-1`$ the ordinary scope $`dj\le T_h`$ fits.
When $`j<\delta`$, the additional positions fit since
$`d j+p^{\delta-j}\le p^\delta`$, using $`d\le p`$ and
$`\delta-j\ge1`$. Here $`\delta\le a-1`$ since $`h<e`$.

If $`b=0`$, iterate (3) $`m`$ times. The final pairing on $`(B)_m`$
is divisible by $`m!`$, extractable at cost $`dm`$ by Vandermonde
on $`\binom Bm`$. Since $`m+v\ge h+1`$, this contradicts the mass.

Suppose $`b>0`$ and iterate (3) $`m-1`$ times. It suffices to show

```math
\prod_{j=m-1}^{n-1}(C-Pj)\,L((B)_{m-1})\equiv0\pmod{p^D},
  \qquad D=h-m+a+1+(a-1)b .
```

Each scalar has valuation $`a-1`$, leaving the required
$`h-m+2`$ powers of $`p`$ for the pairing. By (2) and eligibility
one has $`D\le h+1\le e`$ and $`D\le a+v`$.

Write $`x^{[q]}=\prod_{j=0}^{q-1}(x-Pj)`$. Expand this product first by
Vandermonde on $`(B)_{m-1}`$ with multiplicities $`l_i`$, then by
the falling factorial identity on $`\sum_i(Q_i-P l_i)=C-P(m-1)`$.
The result consists of terms

```math
Y(l,q)=L\left(\prod_i (B_i)_{l_i}
                                  (Q_i-P l_i)^{[q_i]}\right)
```

with $`\sum l_i=m-1,\sum q_i=b+1`$, each with the two multinomial
coefficients. The total scope cost before any row use is at most
$`d(m-1)+b+1=T_h+1`$.

For fixed totals $`a_i=l_i+q_i`$, all $`Y(l,q)`$ agree exactly.
Indeed replacing a positive $`q_i`$ by $`q_i-1`$ and $`l_i`$ by $`l_i+1`$
extracts one factor $`P`$ by using the row on the first remaining
$`Q_i-P l_i`$. The other factors have cost at most
$`d(m-1)+b=T_h`$. Two allocations differing by one exchange
therefore give $`P`$ times the same pairing, and exchanges connect
all allocations. Thus we may choose one allocation and combine
the coefficients to $`n!/\prod a_i!`$.

Choose this allocation by filling the $`m-1`$ positions of type $`B`$
from the groups in nonincreasing order of $`a_i`$, taking the rest
of the positions of type $`Q`$. Process all groups through the first
one with a $`Q`$ position. Earlier groups use only $`B`$ positions.
When processed by their row they have no greater scope than before.
The first group with a $`Q`$ position also fits since removing it
leaves cost at most $`T_h`$. If $`s`$ is the total processed multiplicity,
then $`s\ge m`$, and on the processed rows the extracted scalar is

```math
P^{s-m+1}\prod_{\rm processed}a_i! .
```

Indeed the factors on such a row jointly become
$`P^{q_i}(B_i)_{a_i}`$. The processed extension costs at most $`ds-S`$,
where

```math
S=\sum_{\rm processed,\ a_i\ge2}(d(a_i-2)+1)
```

using the $`r-1`$ bound.

As in the [low-arity expansion](pointed-cyclic.md#falling-factorial-expansion),
expand the remaining groups by the falling factorial formula on
unary summands. For their unary multiplicities $`f_{ij}`$ put
$`\eta=\sum_{ij}v_p(f_{ij}!)`$. The remaining scope is at most
$`n-s-(p-1)\eta`$, and the full scalar valuation is at least

```math
A=a+v+a(s-m)-\eta.
```

Here $`A\ge a`$ since $`v\ge\eta`$. If $`d=p`$ then $`S\ge\eta`$
by the same multiplicity argument, using $`b\le m`$.
For $`R=\max(0,D-A)`$ use $`R`$ ordinary contractions
$`cL(g)\equiv pL(Bg)\bmod p^{e-a+1}`$ from above. This gains
the needed $`R`$ powers as $`R\le D-a\le e-a`$. When $`R>0`$ the maximum
external scope is at most

```math
ds-S+n-s-(p-1)\eta+d(R-1)
       \le d(m-1)+n-s+(d-p+1)\eta-S\le T_h,
```

since $`R\le\eta-a(s-m)`$. This proves the required divisibility and the upper bound for $`e>a`$.

## Upper bound when $`e\le a`$

For $`0\le n<e`$ write $`J_n=p^n F`$.
When $`d\le(p-1)F`$, we prove by induction that

```math
L(f)\equiv0\pmod{p^{n+1}}
```

for any integer test $`f`$ of scope $`s`$ when the available width is
at least $`s+r+J_n-1`$. In fact for $`n=0`$ no restriction on $`d`$
is needed.

Use the binomial addition formula

```math
\binom{C}{J_n}=\sum_{\sum l_i=J_n}\prod_i\binom{Q_i}{l_i}.
```

The left side has valuation $`e-1-n`$, by writing it as
$`C\binom{C-1}{J_n-1}/J_n`$ and noting the second binomial is
a unit. Each right-hand factor has scope cost at most $`l_i`$ by
the same formula on unary summands. Choose a positive $`l=l_i`$
in a product. Its row and all other factors fit. On its row
expand

```math
\binom{Q_i}{l}
      =\sum_{b=1}^l\binom{B_i}b
        \sum_{\substack{s_1+\cdots+s_b=l\\s_j>0}}
                              \prod_j\binom{P}{s_j},
```

by taking coefficients of $`Z^l`$ in
$`(1+((1+Z)^P-1))^{B_i}`$. The inner product has valuation
$`\nu=\sum_j(a-v_p(s_j))`$. All summands in this sum are
positive since $`s_j\le J_n\le p^{a-1}`$. Thus
$`\nu\ge e-n`$. Terms with $`\nu\ge e`$ disappear, which proves
the base case.

Otherwise apply induction at $`n'=e-1-\nu<n`$ with the other
factors, $`f`$, and the extension of $`\binom{B_i}b`$ as tester.
The latter has cost at most $`bd`$ by Vandermonde on the
small-scope summands of $`B_i`$. Since every $`s_j\ge p^{a-\nu}`$,

```math
bd+J_{n'}\le b(p-1)F+p^{a-\nu-1}\le l .
```

Thus this tester fits, and its pairing vanishes modulo $`p^{e-\nu}`$.
All terms therefore disappear. This proves the induction by the
valuation of the left side. Taking $`f=1`$ and $`n=h`$ contradicts
the mass.

For $`h=1`$ take $`J_1=pF`$ in the same argument. The only terms
that can survive the row calculation have a single positive
$`l_i=pF`$ and $`b=1`$. Their extended testers are the summands of
$`B_i`$, of cost at most $`d`$. The $`n=0`$ case therefore rules out
the witness at width $`r+\max(pF,d+F)-1`$ for any $`d`$.

For $`d\le p`$, the previous estimate applies except possibly at $`e=a,d=p`$,
since it covers $`d\le(p-1)p^{a-e}`$. Assume $`e=a,d=p`$.
Use $`W_0=0`$, $`W_1=p`$ and $`W_n=p^n-1`$ for $`2\le n<a`$.
These are the stated bounds. Indeed $`T_1=d`$ since $`m=1`$
cannot qualify, and $`T_n\le dn`$ suffices for $`n\ge2`$
except for $`p=n=2`$, where $`T_2\le2`$ by $`m=2,b=0`$.

We prove $`L(f)\equiv0\bmod p^{n+1}`$ for every test $`f`$
of scope $`z`$ at available width $`z+r+W_n`$. The cases $`n=0,1`$
were proved above, including an extra test.
For $`n\ge2`$ pair the identity

```math
\binom C{p^n}=\sum_{\sum l_i=p^n}\prod_i\binom{Q_i}{l_i}
```

with $`f`$. The scalar on the left has valuation $`a-1-n`$.
As in the earlier induction, an unprocessed factor costs at most
$`l_i`$. Any one positive group $`l_i=l`$ can be processed by row
legality, giving terms

```math
\binom{B_i}b\prod_{j=1}^b\binom P{s_j},\qquad
       s_j>0,\quad \sum_j s_j=l .
```

Their scalar has valuation $`\nu=\sum_j(a-v_p(s_j))\ge a-n`$.
For $`\nu<a`$ set $`u=a-\nu-1<n`$. Induction makes the term vanish
modulo $`p^a`$ whenever $`bp+W_u\le l-1`$, using Vandermonde on the
extension of $`B_i`$. For $`b\ge2`$ this follows from
$`l\ge b p^{u+b}`$ and $`W_u\le p^u`$. For $`b=1`$ one has
$`l\ge p^{u+1}`$ and $`p^{u+1}\mid l`$. Thus the estimate holds
except for $`l=p`$ or, when $`p=2`$, $`l=4`$.

Suppose all positive groups are exceptional. For either exceptional
size all $`b\ge2`$ terms vanish modulo $`p^a`$, since each $`s_j`$
is then below $`l`$ and $`\nu\ge a`$. The surviving factor costs at
most $`p\le l`$ and has valuation at least $`a-1`$ if $`l=p`$, and
at least $`a-2`$ if $`p=2,l=4`$. When there are at least two groups,
process two of them. The second row fits since the first did
not increase scope. Their valuations sum to at least $`a`$,
since a group of size four for $`p=2`$ with another group present
requires $`n\ge3`$ and $`a\ge4`$.

The only remaining sum is over single groups of size four at
$`p=n=2`$. It is $`\binom P4 L(fB)`$, with scalar valuation $`a-2`$.
Here $`L(fB)`$ is even by the base case. Pair the identity for
$`\binom C2`$ with $`fB`$, using $`W_2=3`$ to fit one external unary
term besides $`B`$. The products of two positive groups vanish by
legality modulo $`2^a`$, while the singleton sum is
$`\binom P2 L(fB^2)`$. This is zero modulo $`2^a`$ since
$`B^2\equiv B\bmod2`$, and $`\binom C2`$ has valuation $`a-2`$.
Thus $`L(fB)`$ is divisible by four. This proves the induction,
contradicting the prescribed mass at $`n=h`$.

## A deterministic-terminal criterion

Use the pinned graph construction of [the low-arity theorem](pointed-cyclic.md) at width
$`k`$ with the single chosen copy of $`H`$ for the pin. Inside that
copy let all input positions of the permutation system carry
either zero or one, with a fixed number $`L`$ of ones for each
choice of active source cores. The deterministic source contributes
$`E=p^{a-1}`$ ones, and an active ordinary core contributes $`P`$.
As before the correction solves the required deficit within the
chosen copy. Give all other edges zero correction. Instead of
evaluating the polynomial law at $`T=-1/p`$, we shall use signed
combinations of the laws for integer numbers $`T`$ of active cores.
For the first two laws all coefficients lie in $`\mathbb Z_{(p)}`$.
For the last law we verify integrality on the required contexts.

We explain carefully how few tests of terminal occupancy suffice
for local support after reduction modulo $`p^e`$. Keep the bound
$`B=(r+2)2k`$ on the number of copies in a small component, and
take more than $`2k`$ permutation layers and $`N>B+2k`$ inputs.
Retain the size and congruence requirements for the permutation
law through $`J=k+B`$ and the girth conditions from those proofs.
Use the same common supports $`S(U)`$.

Fix $`|U|\le k`$ and a small component $`C`$ of $`G\setminus U`$.
Correction equations always hold within the chosen copy.
A violation is possible only at the outside endpoints of its
terminal edges. If none belongs to $`C`$, a tuple contributing
to the observed table already completes there. Otherwise at
least $`r-1`$ of the observed edges lie wholly outside the chosen
copy, counting as part of the copy all its external edges.
Indeed the copies met by $`C`$ induce a tree. If the chosen copy
is present, an unchosen leaf gives at least $`r-1`$ such positions
by the core boundary bound and the girth condition. If it is absent, at most one edge
joins the copies in this tree to the chosen one by girth.
Use a leaf not incident to this edge, or the singleton bound
excluding this one edge. Thus at most

```math
k-r+1
```

observations occur within the chosen copy.

Temporarily observe also every terminal edge with outside endpoint
in $`C`$. If such an edge is unobserved in $`U`$, both its endpoints
lie in $`C`$. No permutation layer is entirely inside $`C`$. Indeed
its $`N`$ outputs have edge-disjoint routes to distinct terminal
ports, so all but at most $`k`$ would lead to distinct neighboring
copies in $`C`$. A layer meeting $`C`$ partially contains a deleted
internal edge by connectedness of its splitting and merging network.
Thus at most $`k`$ layers meet $`C`$. Choose a layer disjoint from $`C`$
and with no internal observation of $`U`$. As in the permutation
proof count entering edges as upstream and exiting edges as
downstream.

Fix the permutations strictly after that empty layer. Each terminal
edge newly observed can be traced backwards along its path to an
already observed downstream edge in $`U`$. Indeed it starts at
a vertex of $`C`$ when traced backwards, and the path must leave
$`C`$ before reaching the empty layer or at the latest on entering
it. Thus these extra observations do not increase the number
of distinct outputs read at the empty layer. Averaging over
that layer, the downstream readings are governed by the
probability that $`j`$ specified outputs are occupied, namely

```math
\binom Lj /\binom Nj.
```

The denominators are prime to $`p`$. By inclusion-exclusion, to
obtain deterministic zero on the downstream observations modulo
$`p^e`$ it suffices to show the following. For every upstream
observation on $`s`$ positions and positive $`j`$ with
$`s+j\le k-r+1`$, its signed weight multiplied by $`\binom Lj`$,
summed over the choices of source law, vanishes modulo $`p^e`$.
The upstream weight may itself depend on that choice.

Under this condition the observed terminal corrections at the
possible violation sites vanish jointly, even with all original
observations. Indeed any nonzero downstream label prescribes at
least one occupied output in the inclusion-exclusion calculation.
A contributing tuple of the enlarged observation table therefore
comes from a full flow satisfying every equation on $`C`$.
Projection verifies support on $`S(U)`$ for this component, hence
for all of them. The pin is unchanged by the construction.
Thus the reduced tables of the prescribed total mass give the
required all-pin witness, with the same addition encoding.

## The deterministic source

Suppose $`e\le a`$. Take just the deterministic source law with multiplicity $`p^h`$.
Then $`L=E`$ and for $`1\le j<J_h`$,

```math
v_p\left(p^h \binom Ej\right)
                        = h+a-1-v_p(j)\ge e.
```

The criterion applies at $`k=r+J_h-2`$ and gives the first lower
bound, also for arbitrary $`d`$. If $`J_h=1`$ simply use the
invisible-row example.

## The second source law for height one

Suppose $`e\le a`$, $`h=1`$ and $`(p-1)F<d\le(2p-1)F`$. Take $`k=r+d+F-2`$.
The active core measure from [the low-arity theorem](pointed-cyclic.md) can be used with
the following refinement. Its difference from the inactive point
on $`s<d`$ positive positions is divisible by
$`p^{a-\lfloor\log_p s\rfloor}`$. To see this use the graded
Taylor-degree construction in [the square case](pointed-square.md), replacing the
support precision by $`w(s)=a-\lfloor\log_p s\rfloor`$.
All the same lower-sum identities work since
$`v_p\binom{P}{s}=a-v_p(s)\ge w(s)`$ and the precision does
not increase with support. Here $`d\le P`$, so $`w(s)>0`$.
As before $`P`$ ports are occupied in an active source core.

Take $`p+1`$ times the law at $`T=0`$ minus the law at $`T=1`$,
the latter using a uniform choice of one active core among
$`M_0\equiv-1\pmod{p^z}`$ cores. The total mass is $`p`$.
For a fixed set of upstream permutations every observation reads
at most one source position per edge. Its weight under $`T=1`$
is its weight under $`T=0`$ plus a difference divisible by
$`p^{a-\lfloor\log_p s\rfloor}`$ if $`0<s<d`$. For $`s=0`$
the difference is zero.

Set $`J=pF`$. For $`1\le j<2J`$ we have

```math
(p+1)\binom Ej-\binom{E+P}j\equiv0\pmod{p^e}.
```

Indeed expand the last binomial by Vandermonde. The only positive
index on $`P`$ contributing modulo $`p^e`$ is $`J`$, of valuation
$`e-1`$. A remaining positive index below $`J`$ on $`E`$ contributes
at least one further power of $`p`$. Likewise $`p\binom Ej`$ can
survive only at $`j=J`$. There
$`\binom PJ\equiv p\binom EJ\pmod{p^e}`$ by extracting $`P/J`$ and
$`E/J`$ respectively and using
$`\binom{P-1}{J-1}\equiv\binom{E-1}{J-1}\pmod p`$.
This calculation includes $`j>E`$, with zero binomial understood.

Apply the terminal criterion. The common upstream weight cancels
by the last congruence since $`j\le d+F-1<2J`$. For the difference
of upstream weights, if $`s\ge d`$ then $`j<F`$, so
$`\binom{E+P}j`$ is divisible by $`p^e`$. If $`0<s<d`$, use

```math
\lfloor\log_p s\rfloor+\lfloor\log_p j\rfloor
                          \le 2(a-e)+1.
```

Indeed both are below $`2J`$ and cannot both reach $`J`$. The valuation
of the difference times $`\binom{E+P}j`$ is at least

```math
a+a-1-\lfloor\log_p s\rfloor-\lfloor\log_p j\rfloor
                        \ge 2e-2\ge e,
```

using $`v_p\binom{E+P}j\ge a-1-v_p(j)`$.
This proves the second lower bound.

## An interaction of order $`J`$

For $`a<e<a+h`$, $`d\le p`$, put $`J=p^\delta`$, where $`1\le\delta\le a-1`$.
Use the same construction with
$`k=r+J+d-3`$ and take the ordinary cores of
[the low-arity theorem](pointed-cyclic.md) with precision $`a`$.
There are $`M_0\equiv-1\bmod p^z`$ ordinary cores, taking $`z`$
large enough that the binomial coefficients with upper index
$`M_0`$ and through all used orders are units at $`p`$.
For a given $`T`$ take the uniform activation of $`T`$ cores.
The law on the number $`T`$ is now rational, given by

```math
\mu(g)=p^h g(0)+A\Delta^J g(0),\qquad
      A=-p^h\binom E J/P^J,
```

where $`\Delta`$ denotes the forward difference. Thus
$`v_p(A)=e-1-aJ\ge-a(J-1)`$ and
$`\mu(\binom Tn)`$ vanishes except at $`n=0,J`$.
Only integer counts $`0\le T\le J`$ enter this expression.
The total mass is $`p^h`$.

First retain the tables on restricted contexts of at most $`k`$
edges, the pin, and their subsets. They have coefficients in
$`\mathbb Z_{(p)}`$. Indeed fix all permutations. An activation term
on $`n`$ ordinary cores in the upstream expansion has weight
$`\mu(\binom Tn)/\binom{M_0}n`$. The only denominator to check occurs
at $`n=J`$. By the [discount on restricted contexts](pointed-scalar.md#the-discount-on-restricted-contexts)
at most one such core can have at least $`d`$ reads. In detail,
when a small component is present at most

```math
k-(r-d)=J+2d-3
```

reads are charged, counting a core at most $`d`$ times. Two full
cores would already require $`J+2d-2`$. In the case of an unchosen
leaf use the $`r-1`$ wholly outside observations from the deterministic
terminal criterion, independent of the activation count. Thus
$`J-1`$ cores each supply a factor $`P`$, as required. The pin is
deterministic.

We verify the terminal criterion for $`s`$ upstream reads and $`j\ge1`$
specified occupied outputs, with

```math
s+j\le k-r+1=J+d-2.
```

For a term on $`n\le s`$ active differences the relevant scalar,
up to a denominator prime to $`p`$, is

```math
\mu\left(\binom Tn\binom{E+PT}j\right).
```

It is multiplied by the observed projections of the differences.
If $`n>J`$ the expression is zero. For $`1\le n\le J`$ it equals

```math
A\binom Jn [Z^j]\,
                 (1+Z)^{E+Pn}\big((1+Z)^P-1\big)^{J-n}.
```

Indeed $`\Delta^J(\binom Tn g(T))|_{T=0}= \binom Jn\Delta^{J-n}g(n)`$. A contribution requires $`j\ge J-n`$.
Thus $`s-n\le d-2`$ and each participating core has fewer than
$`d`$ reads, supplying $`P^n`$ in total. Since $`j\le J-n+d-2`$,
every positive part contributed by a factor $`(1+Z)^P-1`$ has
size below $`d\le p`$, supplying $`P^{J-n}`$ altogether. Together
with $`A`$ this gives valuation at least $`e-1`$. For $`0<n<J`$,
$`\binom Jn`$ supplies the last factor of $`p`$ by Frobenius.
For $`n=J`$, $`1\le j\le d-2`$ and $`\binom{E+PJ}j`$ supplies it.

For $`n=0`$ the scalar is

```math
p^h\binom E j+
        A[Z^j](1+Z)^E\big((1+Z)^P-1\big)^J.
```

The first term vanishes modulo $`p^e`$ except at $`j=J`$
because $`j<2J`$. At $`j=J`$ the two terms cancel exactly.
For $`J<j\le J+d-2`$ the coefficient in the second term is
divisible by $`pP^J`$. Indeed each of the $`J`$ factors can be
truncated below degree $`d`$ and divided by $`P`$. Modulo $`p`$ the
$`J`$th power then has degrees only divisible by $`J`$, and $`(1+Z)^E`$
has degrees only divisible by $`E\ge J`$. Thus no such coefficient
survives. This verifies the criterion.

For clarity, the terminal argument applies also to these rational
weights. The temporarily added edges in a small component read
no extra outputs at the empty layer. Every term with a required
occupied output therefore vanishes modulo $`p^e`$ by the
calculation just given. An observation prescribing a violation
on that component can receive contributions only from such terms,
because every sampled labeling with those terminal edges zero
satisfies all its equations. For components disjoint from possible
violations, the same assertion holds before reduction. Thus all
retained tables are supported after reduction. Complete the
unrestricted contexts in increasing size by the usual tensor
basis with one default value. This preserves the pin and the
prescribed mass, and the addition encoding gives the claimed
lower bound.

## Arbitrary abelian coefficients

Continue the cyclic theorem above at
$`P=p^a`$, $`a\ge2`$, $`3\le r\le2p`$ and $`d=\lceil r/2\rceil`$.
For an arbitrary abelian coefficient group $`M`$ and prescribed
mass $`u`$ define

```math
H_\rho=h_p(p^{\rho-1}u)-(\rho-1),
                      \qquad 1\le\rho\le a ,
```

where $`h_p(v)=\sup\{j:v\in p^jM\}`$. Allow $`\infty`$ in this list.

Write $`W(h,\rho)`$ for the extra width in the cyclic theorem at
$`e=h+\rho`$, and set $`W(\infty,\rho)=\infty`$.
Then the **exact** pointed width is

```math
r+\min_{1\le\rho\le a} W(H_\rho,\rho).
```

Here infinite width means no bounded width suffices.

Indeed $`W(h,\rho)`$ is nondecreasing in $`h`$ for fixed $`\rho`$,
since the integer minimum $`T_h`$ is nondecreasing and at the
transition $`h+\rho>a`$ with $`\rho<a`$ the second term in the
maximum increases from $`p^{a-\rho}-1`$ to $`p^{a-\rho}+d-2`$.
For fixed $`h`$ the function is nonincreasing in $`\rho`$ and
constant at $`T_h`$ for $`\rho\ge a`$. At the same transition
increasing $`\rho`$ by one decreases the power of $`p`$ enough to
cover the added $`d-1`$ since $`d\le p`$. Also $`T_h`$ tends to
infinity, since a bounded cost permits only finitely many tuples.

First suppose $`M`$ is finitely generated. Split it into free
coordinates, cyclic $`p`$-power coordinates, and finite torsion of
order prime to $`p`$. For each free or cyclic $`p`$-power coordinate
with nonzero component of $`u`$ let $`h_i`$ be the height of that
component. Put $`\rho_i=\infty`$ for a free coordinate and
$`\rho_i=e_i-h_i`$ for a coordinate of order $`p^{e_i}`$. The
individual extra widths are $`W(h_i,\rho_i)`$ by the cyclic and
[integer theorems](pointed-cyclic.md), allowing multiplication of
the mass by a unit at $`p`$. For an integer mass $`m p^{h_i}`$ with
$`p\nmid m`$, the integer lower witnesses can simply be multiplied
by $`m`$.

The width for $`M`$ is the least of these widths, with empty
minimum $`\infty`$. For the upper bound project a witness to a
coordinate. For the lower bound use the common supports $`S(U)`$
from the [graph construction](pointed-cyclic.md#one-large-component)
at any positive width $`k`$ strictly below every individual bound.
For $`k<r`$ use the invisible-row example. For $`k\ge r`$, use one
graph with charge $`E=p^{a-1}`$, a deterministic source core and
the same ordinary cores in each copy. Choose the number of cores,
number of layers, number of inputs, permutation precision, base
degree and girth large enough to satisfy all finitely many
requirements. The degree and girth may be increased by spare
ports and choice of the base graph as in that construction.
The core tree size and the support definition depend only on
$`P,r,k`$ and this common graph, and all congruence conditions
on the numbers of cores and inputs require the same residue $`-1`$
to a sufficiently high precision.

For each original pin choose the root and a deterministic solution
away from it as there. On this same graph the different components
may choose different signed laws for the correction. All denominator
and support arguments still apply at smaller $`k`$, since they use
upper bounds on the number of observations only. The integer proof
uses evaluation at $`-1/p`$, and the finite components may also
use the deterministic source or the interaction law. The ordinary
cores of precision $`a`$ suffice for all these choices when $`d\le p`$.
For the prime-to-$`p`$ torsion component take the conditional uniform
witnesses on the fibers of $`S(U\cup P_0)`$ at the pin on $`P_0`$.
Their denominators are powers of $`p`$, so they may be interpreted
in that component after multiplying by its prescribed mass.
Zero components use zero tables. Taking all components together
and applying the common addition encoding proves the lower bound.
This includes the case of an empty minimum, using any $`k`$.

For this decomposition, $`H_\rho`$ is the least $`h_i`$ with
$`\rho_i\ge\rho`$, since the other $`p`$-power components vanish on
multiplication by $`p^{\rho-1}`$. Monotonicity in both arguments
and constancy beyond $`a`$ now give

```math
\min_i W(h_i,\rho_i)
                    =\min_{1\le\rho\le a}W(H_\rho,\rho).
```


For general $`M`$ any specific stable witness uses only finitely
many elements, over all its pins. It belongs to a finitely generated
subgroup containing $`u`$. The heights there are at most the corresponding
heights in $`M`$, proving the upper bound. Conversely for any proposed
width below the displayed answer choose a finitely generated subgroup
containing $`u`$ and roots realizing all the finite heights of
$`p^{\rho-1}u`$ above. For every infinite height choose also one root
deep enough that $`T_{H_\rho}`$ in the subgroup exceeds the proposed
width. This can be done simultaneously since there are only $`a`$
conditions. The finitely generated case yields a counterexample
there, and inclusion gives the same witnesses over $`M`$.

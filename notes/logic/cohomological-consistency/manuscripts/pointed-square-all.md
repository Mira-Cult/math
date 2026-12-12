# Arbitrary coefficients below twice the square exponent

Take addition of arity $`r\ge3`$ on a finite abelian group of exponent
$`P=p^2`$, with all singletons and any additional subgroup cosets of
arity at most $`r`$. Put $`d=\lceil r/2\rceil`$ and suppose

```math
p<d<P .
```

Let $`M`$ be any abelian coefficient group and $`u\in M`$ the specified
mass. Write $`h=h_p(u)`$ and $`h'=h_p(pu)`$ in the notation of the
[pointed test](pointed.md). Put

```math
T_h=\min\{d(m-1)+pb+c:m\ge1,\ b,c\ge0,\
                         m-c+v_p((m+b+c)!)\ge h+1\}.
```


**Theorem.** For $`h<\infty`$ the exact width is $`r+t`$, with

```math
t=\begin{cases}
     0,& h=0,\ h'=1,\\
     p-1,& h=0,\ h'>1,\\
     \min(d,p(p-1)),& h=1,\ h'=2,\\
     d,& h=1,\ h'>2,\\
     T_h,& h\ge2 .
   \end{cases}
```

For infinite height no bounded width suffices. Together with
[low arities](pointed-torsion-all.md) this gives all cases
$`3\le r\le2P-2`$.

We will prove the new upper bound $`T_h`$ at $`h\ge2`$ for mass
$`p^h`$ in $`\mathbb Z/p^{h+1}\mathbb Z`$, using only locally legal
compatible tables. This implies the same for mass $`p^h`$ at any
higher cyclic precision by reduction. The matching integer
lower bound in [the square theorem](pointed-square.md) works
for all $`u\in p^hM`$.

## Contraction and the minimum

Write $`e=h+1`$. Use the [cyclic contraction](pointed-torsion-all.md)
with $`C=p`$, $`Q_i=P B_i`$ on row $`i`$, $`B=\sum B_i`$ on the chosen
extensions of cost $`d`$, and $`L`$ pairing with the putative witness.
Thus

```math
L(g)=pL(Bg)\pmod{p^{e-1}}                        \tag{1}
```

for any tester of cost at most $`t=T_h`$. At cost at most
$`t-(p+d-2)`$ this holds modulo $`p^e`$. Take a lift of the functional
to the unrestricted full product over $`\mathbb Z_{(p)}`$, agreeing
modulo $`p^e`$ on all given scopes, using the usual tensor basis.
Hence a use of row legality on integral functions has error
divisible by $`p^e`$ whenever the row and other testers fit.

Take a minimizing tuple $`m,b,c`$, writing $`n=m+b+c`$. In particular
$`m\le h+1`$ by comparison with all full slots. If $`d\ge2p-1`$,
take $`c=0`$ by [the general minimum](pointed-ramified.md).
For $`d<2p-1`$ we have $`p\ge3`$ and $`b\le1`$, since replacing two
slots of price $`p`$ by one full slot and one of price one would
retain eligibility and reduce cost.

If $`b=c=0`$ use (1) successively at $`g=(B)_j`$ for
$`0\le j\le m-1`$, where $`(x)_j=x(x-1)\cdots(x-j+1)`$.
The relation becomes

```math
(1-pj)L((B)_j)=pL((B)_{j+1})\pmod{p^{e-1}} .
```

The first use has full precision since $`t\ge p+d-2`$.
Indeed $`m\ge3`$ unless $`p=2`$, when $`m\ge2`$ suffices.
The last tester $`(B)_m`$ allows extraction of $`m!`$ at width
$`dm`$ by Vandermonde. Thus $`L(1)=0\bmod p^e`$ as required.

We first describe a wider range where a mixed expansion suffices.

## A mixed expansion with raw factors

Suppose there is an integer $`s\ge2`$ with $`N=n-s>0`$ and an
integer $`V`$ such that

```math
\begin{gathered}
       N\le s,\qquad s\le h,\qquad
       2\le V\le N+1,\qquad
       D=e-s+N\le v_p(n!)+V,\\
       t\ge ds+N+(p-1)V-(2p-1),\qquad t\ge p+d-2 .
 \end{gathered}
\tag{2}
```

Iterate (1) $`s`$ times as above, the first time at full precision.
It suffices to show $`L((B)_s)`$ has valuation at least $`e-s`$.
Multiply it by $`\prod_{j=s}^{n-1}(C-Pj)`$ of valuation $`N`$.
The required valuation becomes $`D\le e`$.

As in the cyclic argument expand $`(B)_s`$ with multiplicities
$`l_i`$, followed by the other product on
$`\sum_i(Q_i-P l_i)=C-Ps`$ with multiplicities $`q_i`$.
For fixed totals $`a_i=l_i+q_i`$ we may freely exchange the
allocations using one row on a raw factor in either allocation.
Indeed with $`x^{[q]}=\prod_{j=0}^{q-1}(x-Pj)`$ the pairing

```math
L\left(\prod_i (B_i)_{l_i}(Q_i-P l_i)^{[q_i]}\right)
```

when $`q_i>0`$ equals $`P`$ times the pairing with $`l_i`$ increased
and $`q_i`$ decreased by one modulo $`p^e`$. All other factors
cost at most $`ds+N-1\le t`$. Hence the multinomial coefficients
combine to $`n!/\prod_i a_i!`$.

We use the product estimates of
[the square theorem](pointed-square.md#the-upper-bound) on
the remaining raw groups $`Q_i^{[a_i]}/a_i!`$. Every use is
multiplied by the scalar $`n!`$ after the processed rows have
supplied their factorials. Indeed the only $`p`$-denominators
in those estimates are the factorials of raw group multiplicities
and their divisors. When expanding a group into unary summands
the product of the new factorials divides its old factorial.
After a row use its binomial polynomial has integral values
when the displayed powers have been extracted. The singleton
difference $`(Q-Q^p)/p`$ used there is integer-valued even off
the row. Thus every row substitution error disappears after
the stated multiplication. Equivalently retain the scalar $`n!`$
throughout the estimates.

If all $`a_i<p`$, the local factorials are units. Keep the $`B`$
factors as testers costing $`ds`$. The others are $`N`$ singleton
residuals shifted by multiples of $`P`$. The square singleton
estimate gives valuation $`V`$ at budget $`N+(p-1)V-(2p-1)`$.

Otherwise order the groups by decreasing positive $`a_i`$, assigning
the $`s`$ slots of type $`B`$ first. Process all groups using only
$`B`$ slots and the group using both types if there is one.
A pure $`B`$ group has extension cost at most $`d a_i`$ after
extracting $`a_i!`$, by Vandermonde on the $`d`$-scope extension.
For $`a_i\ge2`$ we may instead use
$`R_{a_i}=\min(r-1,\lceil r a_i/(a_i+1)\rceil)`$.
All these row uses fit since deleting the group leaves at most
$`t`$ other positions. If a mixed group occurs the same is true
before its row use. For $`q`$ of its slots raw, the row supplies
$`P^q a_i!`$ and leaves an extension of cost at most $`2d-1`$.

The total processed cost is at most $`ds`$ even with a mixed
group. Indeed if it has at least two $`B`$ slots this is immediate.
Otherwise a preceding group has size at least $`p`$ by $`s\ge2`$
and the ordering, so saves at least $`d-1`$. For $`p\ge3`$ use
$`R_{a_i}\le2d-1`$. For $`p=2`$ here $`d=3`$ and $`R_2\le4`$.

Put $`q=0`$ if no mixed group was processed. The remaining raw
product has multiplicity $`N-q`$ and needs valuation only $`V-2q`$.
If it is nonempty use the square estimate at target
$`\max(2,V-2q)\le N-q+1`$, within the stated budget.
Otherwise $`V\le N+1\le2q`$ suffices. Thus after multiplication
by $`n!`$ the required valuation is achieved.

### Choosing $`s,V`$

Whenever $`m\ge b+c+2`$ and $`b+c>0`$, use

```math
s=m-1,\qquad V=b+2 .
```

Indeed $`N=b+c+1`$, (2) follows by eligibility and the definition
of $`t`$, and $`s\le h`$.

If $`d<2p-1`$ and $`c>0`$, removing all $`c`$ cheap slots must destroy
eligibility. Thus

```math
v_p(n!)-v_p((m+b)!)\ge c+1 .
```

This gives $`m+b\ge (p-2)c+p`$ by the factorial bound and hence
$`m\ge b+c+2`$. At $`p=3,b=1`$ use also $`v_p((m+b)!)\ge1`$ since
$`m+b\ge4`$. If $`d<2p-1`$, $`c=0`$ and $`b=1`$, then $`p\mid m+1`$ by
deletion of this last slot. Thus $`m\ge b+2`$ except possibly at
$`p=3,d=4,m=2,b=1,c=0,h=2`$. This exception is treated below.

For $`p=2`$ necessarily $`d=3`$, $`c=0`$. When $`b>0`$, $`n`$ is even
by deletion of one nonfull slot. If $`m<b+2`$ we have $`m\le b`$.
We may assume $`m\ge2`$. Indeed if $`m=1`$, then $`h\le v_2(n!)`$
and $`n\ge4`$. Taking $`m'=n/2+1`$ and no other slots works by
$`v_2(n!)=n/2+v_2((n/2)!)`$, at cost $`3n/2\le2(n-1)`$.
Now $`m\ge2`$ and $`m\le b`$ permit

```math
s=N=n/2,\qquad V=m.
```

Here $`h\ge m+v_2((n-1)!)\ge s`$ by deletion, and the
required budget is $`2n+m-3=t`$. This finishes $`p=2`$.

## Odd primes with more nonfull slots

It remains to consider $`p\ge3`$, $`d\ge2p-1`$, $`c=0`$, $`b>0`$,
$`m\le b+1`$, and the small exception above. Put

```math
\lambda=d-p,\qquad
                  t=p(n-1)+\lambda(m-1).
```

In particular $`1\le\lambda<p(p-1)`$.
We always have $`t\ge p+d-2`$. For $`m\ge2`$ this follows from
$`b\ge1`$. If $`m=1`$, then $`n\ge p^2`$. Otherwise deletion of a
nonfull slot gives $`n=kp`$ with $`2\le k<p`$ and $`h\le k`$.
Taking $`m'=2`$, $`n'=(k-1)p`$ is then eligible and cheaper,
since $`d\le p^2`$.

### Bounding the factorial jump

We have $`n<p^4`$. Otherwise take $`k\ge4`$ with $`p^k\le n<p^{k+1}`$,
put $`z=p^{k-1}`$, and delete $`u=z-1`$ positions. The factorial
loss is at most

```math
v_p(n!)-v_p((n-u)!)\le L=\frac{z-1}{p-1}+1 ,
```

since every interval of $`z`$ positions has exactly $`z/p^j`$
multiples of $`p^j`$ for $`1\le j<k`$, and at most one multiple of
$`p^k`$. We can increase $`m`$ by $`L`$ at the same time since

```math
u+L\le(pz-1)/2\le(n-1)/2\le b .
```

This is cheaper, as $`\lambda L<pu`$ by
$`\lambda\le p(p-1)-1`$ and $`z\ge p^3`$. This contradiction proves
the claim. Thus for $`0\le j<n`$

```math
v_p(n!)-v_p(j!)\le3+(n-j-1)/(p-1),                        \tag{3}
```

by deleting a term of maximal valuation from the interval.
The remaining product valuation is at most $`v_p((n-j-1)!)`$,
since each remaining term has valuation at most that of its
distance to the deleted term.

### A product estimate with cost $`p`$ per factor

Put

```math
A_i=(Q_i-Q_i^p)/p,\qquad A=\sum_i A_i,\qquad
   H_l(X)=\prod_{v=0}^{l-1}(X-pv),\qquad H_0=1 .
```

The $`A_i`$ are sums of integral tests of cost at most $`p`$ by
binomial expansion of integer-valued polynomials. On row $`i`$

```math
A_i=p B_i-p^{2p-1} B_i^p .
```

For $`j\ge1`$ and any integer $`V\le j`$, the pairing of $`H_j(A)`$
has valuation at least $`\min(e,V+v_p(j!))`$ at external budget

```math
p(j-1)+\lambda(V-1).                    \tag{4}
```

This assertion also holds with an arbitrary additional integral
tester, charging its cost separately.

To prove this expand $`H_j(A)/j!`$ by the falling factorial addition
identity into products of $`H_l(A_i)/l!`$ with total multiplicity
$`j`$. All denominators jointly divide $`j!`$. Off its row each group
of multiplicity $`l`$ expands into terms of valuation at least
$`-\eta`$ with cost at most $`pl-\lambda\eta`$, for
$`0\le\eta\le v_p(l!)`$. Indeed apply the same addition identity
to the sum of small-scope tests for $`A_i`$. A positive multiplicity
$`u`$ on one test costs $`p`$ and loses at most $`v_p(u!)`$ powers, with
$`\lambda v_p(u!)\le p(u-1)`$.

On the row a group of multiplicity $`l\ge2`$ has valuation at least
$`l`$ and remaining tester cost at most $`r-1\le dl`$. Indeed it is
$`p^l\binom{B_i-p^{2p-2}B_i^p}l`$, and the character recovery
works for any function of $`B_i`$. For a singleton the leading
term costs $`d`$, the other has valuation $`2p-1`$ at cost $`R_p`$.
In each case a term of valuation $`g\ge l`$ has cost at most
$`pl+\lambda g`$, since $`R_p\le2d-1\le p+\lambda(2p-1)`$
also in the small exception.

Process groups one by one, aiming at valuation $`V`$ before the
outer factor $`j!`$. To use the row on one group $`l`$, expand all
others off their rows. Terms with total denominator loss
$`\eta`$ there satisfying $`-\eta-v_p(l!)\ge V`$ may be ignored
both before and after the row use. In the other terms the
external cost is at most

```math
p(j-l)-\lambda\eta
       \le p(j-l)+\lambda(V-1+v_p(l!))
       \le p(j-1)+\lambda(V-1).
```

Thus the row fits. Recombine the other factors and recurse with
multiplicity $`j-l`$ and target $`V-g`$. The budget decrease
$`pl+\lambda g`$ pays for the extracted tester, and if no groups
remain $`V-g\le0`$. If a budget becomes negative there were no
terms needing the row. As in the mixed expansion all errors of
row legality vanish modulo $`p^e`$ after restoring $`j!`$. This
proves (4).

### Iteration

On each row write $`B_i^p=B_i+p(B_i^p-B_i)/p`$. Thus (1) gives,
for $`\operatorname{cost}(f)\le t`$,

```math
L((1-A) f)=\sum_\alpha p^{g_\alpha}L(Y_\alpha f)
                                                   \pmod{p^{e-1}}, \tag{5}
```

where the $`Y_\alpha`$ are the $`B_i`$ or the extensions of
$`(B_i^p-B_i)/p`$ and their respective costs $`z_\alpha`$ satisfy

```math
(g_\alpha,z_\alpha)=(2p-1,d)\quad\text{or}\quad(2p,R_p).
```


First suppose $`t<p^2+d-2`$. Then $`m\ge2`$ by the bound on $`n`$
when $`m=1`$. The budget inequality gives $`n\le p+1`$, hence
$`h\le m+v_p(n!)-1\le m\le(p+2)/2`$. All the corrections in (5)
vanish modulo $`p^e`$. For $`f=1`$ the stronger contraction suffices
at full precision. For $`f=H_j(A)`$, $`1\le j<n`$, factor out
the first $`A`$ and use its row to obtain

```math
L((1-A)H_j(A))=
       pL\left((1-A) B\prod_{v=1}^{j-1}(A-pv)\right)\pmod{p^e}.
```

The other factors cost at most $`pj\le t`$. Now apply (5) on the
right since $`d+p(j-1)\le t`$ by $`m\ge2`$. This proves (5) with
zero right side modulo $`p^e`$ on all these testers. It follows
that $`L(1)`$ equals $`L(H_n(A))`$ times a unit modulo $`p^e`$.
Estimate (4) at $`j=n,V=m`$ gives the contradiction.

Suppose next that $`t\ge p^2+d-2`$. Here $`d\ge2p-1`$ and
$`\lambda\ge p-1`$. Equation (5) holds at full precision on
$`f=H_j(A)`$ for $`0\le j<n`$. Indeed its discrepancy depends
only on $`f\bmod p`$ among integer functions of cost at most $`t`$.
If two such functions agree modulo $`p`$, their difference is $`p`$
times one of the same cost by the tensor basis. Apply (5) to
this quotient. Now $`H_j(A)`$ agrees modulo $`p`$ with $`A^j`$ and
hence with a power of $`A`$ of exponent at most $`p-1`$. This
last function costs at most $`p(p-1)`$, so the stronger contraction
applies to it.

Let $`Y`$ be a product of $`u`$ correction testers from (5), allowing
repetitions, of total gain $`G`$ and total cost $`Z`$. For
$`G<e`$ and $`0\le j\le n-u`$ we claim

```math
L(Y H_j(A))=0\pmod{p^{e-G}}.             \tag{6}
```

Use descending induction on $`G`$, and for each $`G`$ descending
induction on $`j`$. Put $`V=e-G-v_p(j!)`$.

For $`j\ge1`$ with $`u>0`$ or $`j=n`$, we have

```math
p(j-1)+\lambda(V-1)+Z\le t.                  \tag{7}
```

In fact this follows from $`e\le m+v_p(n!)`$ if

```math
\lambda(v_p(n!)-v_p(j!))-p(n-j)\le\lambda G-Z .
```

For $`j=n`$ the assertion is immediate. For $`j<n`$ the left side
is at most $`3\lambda-p`$ by (3). If $`u\ge1`$ each tester pays
that much, since

```math
\lambda g_\alpha-z_\alpha\ge3\lambda-p
```

by $`\lambda\ge p-1`$ and $`R_p\le2d-1`$. When $`u=0`$ and $`j<n`$
we do not need (7). Instead we use (5) as explained below.

At $`j=n-u`$ and $`u>0`$ we have $`V\le j`$ by (3) and
$`G\ge(2p-1)u`$, since
$`3+(u-1)/(p-1)\le(2p-2)u`$. The same holds for $`u=0`$ at $`j=n`$
by eligibility. At $`j=0`$ this forces $`G\ge e`$ if $`j=n-u`$,
so no such endpoint occurs under the hypothesis.

When $`j\ge1,V\le j`$ and (7) is available, apply (4) to get (6).
In every remaining case $`j<n-u`$ and we use (5) at
$`f=Y H_j(A)`$. Its cost fits as follows. If $`u=0`$ use
$`pj\le t`$. For $`u>0`$ and $`j\ge1`$ we have $`V\ge j+1`$ and
(7) gives $`pj+Z\le t`$ unless $`j=1,\lambda=p-1,V=2`$.
In this exception $`n-j\ge2`$, so (7) has a spare unit by
the sharper bound $`v_p((n-j-1)!)\le(n-j-2)/(p-1)`$ in (3).
For $`u>0,j=0`$ use

```math
Z\le d G/p \le d(m-1+v_p(n!))/p\le t .
```

The last inequality uses $`v_p(n!)\le(n-1)/(p-1)`$ and $`d\le p^2`$.

The right side of (5) vanishes modulo $`p^{e-G}`$ by induction
on $`G`$ or by the explicit factors alone. For $`G=0`$ the full
precision version applies, and otherwise the ordinary version
suffices. Since $`H_{j+1}(A)=(A-pj)H_j(A)`$, induction at $`j+1`$
and the unit $`1-pj`$ yield (6). Taking $`u=j=0`$ contradicts
the mass. This proves the upper bound for $`h\ge2`$.

## Arbitrary coefficients

For cyclic coefficients of order $`p^e`$, mass $`p^h`$, the cases
$`h=0`$ and $`h=1`$ follow respectively from
[abelian addition](abelian-width.md) and
[the height-one theorem](pointed-one.md). At $`h=0`$ the answer
has extra width $`p-1`$ if $`e=1`$, and zero otherwise. At $`h=1`$
the extra width is $`d`$ if $`e=2`$, and $`\min(d,p(p-1))`$ otherwise.
At $`h\ge2`$ it is $`T_h`$ by the upper and lower bounds above.
These values are nondecreasing in $`h`$ at fixed $`\rho=e-h`$, and
nonincreasing in $`\rho`$ at fixed $`h`$, constant for $`\rho\ge2`$.
Indeed $`T_2\ge d`$. This is immediate for a tuple with $`m\ge2`$.
For $`m=1`$ one needs $`v_p((1+b+c)!)\ge2+c`$, giving
$`b\ge2(p-1)+(p-2)c`$, so $`pb+c\ge p^2`$.
At $`\rho\ge2`$ the values equal the integer extra widths.
Thus the [arbitrary coefficient argument](pointed-torsion-all.md)
applies using the two heights of $`u,pu`$. The common graph uses
graded source measures of precision two below $`p`$ reads and one
below $`d`$ reads as in the square lower bound and height-one proof.
The case $`h=0`$ with $`\rho=1`$ uses the deterministic source.
This gives the stated formulas.

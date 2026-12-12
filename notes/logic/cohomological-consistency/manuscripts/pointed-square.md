# Exact prescribed-mass width on abelian groups of exponent $`p^2`$

Use the notation and constructions of the
[low-arity argument](pointed-cyclic.md)
and the [elementary case](pointed-scalar.md).

**Theorem.** Assume the finite abelian input group has exponent $`P=p^2`$,
the coefficient group $`M`$ has no $`p`$-torsion and the prescribed
mass has finite $`p`$-height $`h`$. Take $`x_1+\cdots+x_{r-1}=x_r`$,
singletons and any further subgroup cosets of arity at most $`r`$, with

```math
3\le r\le2p^2-1.
```

Put $`d=\lceil r/2\rceil`$. Then the exact width equals $`r+t`$,
where the minimum is over integers

```math
t=\min\{ d(m-1)+pb+c:m\ge1,\ b,c\ge0,
                 \quad m-c+v_p((m+b+c)!)\ge h+1\}.              \tag{1}
```

As before only ordinary local legality is needed for the upper
bound. The lower bound holds for any mass in $`p^h M`$ regardless
of torsion. For $`d\le p`$ one can take $`b=0`$, recovering the
low-arity case by replacing $`(m,b,c)`$ by $`(m+b,0,c)`$
at no higher cost.

## The upper bound

Work in $`M\otimes\mathbb Q`$ using its submodule
$`M'=M\otimes\mathbb Z_{(p)}`$, which embeds there by the
$`p`$-torsion hypothesis. The height of the mass is unchanged in
$`M'`$, by clearing denominators prime to $`p`$ and using coprimality.
Say a pairing has valuation at least $`v`$ if it belongs to
$`p^v M'`$. All testers in the proof are $`p`$-integral unless
explicit scalar factors are displayed.

Use the lifted contradiction of the low-arity argument with residuals
$`Q_i`$ and constant $`C`$ of valuation $`e\le1`$. Write

```math
A_l(Q)=\frac1{l!}\prod_{j=0}^{l-1}(Q-Pj).
```

For a minimizing tuple in (1) put $`n=m+b+c`$, $`V=2m+b`$.
Expanding $`A_n(C)`$ by the falling factorial addition identity
gives products of $`A_{l_i}(Q_i)`$ with $`\sum l_i=n`$, each with
coefficient one. We will show each product has pairing of
valuation at least $`V`$. Indeed this suffices since

```math
v_p(A_n(C))=en-v_p(n!),\qquad
    V-en+v_p(n!)\ge m-c+v_p(n!)\ge h+1 .
```


### Scope and divisibility rules

On its row $`Q`$ is a multiple of $`P`$. Write $`B=Q/P`$ there.
Any integral binomial polynomial in $`B`$ of degree at most $`l`$
has an integral extension that is a sum of tests on at most

```math
R_l=\min(r-1,\lceil rl/(l+1)\rceil)
```

positions. The bound $`r-1`$ holds by recovering one character
value on the row as in the low-arity argument. For the second bound
split $`Q`$ into $`l+1`$ sums of unary terms on
as equally sized blocks as possible, allowing empty blocks.
Write each sum as $`P`$ times its quotient plus its residue in
$`\{0,\dots,P-1\}`$. On the row $`B`$ equals the sum of the
quotients plus the sum of residues divided by $`P`$. The latter
integer can be read while omitting any one block, by recovering
its residue from the others. Expand $`\binom Bl`$ by Vandermonde.
Any term needs quotients from at most $`l`$ blocks, so one block
can be omitted. Use the same argument in each lower degree.
In particular $`R_1=d`$. Any rational polynomial integer-valued
on the integers is an integral binomial polynomial, by taking
successive forward differences at zero.

A factor $`A_l(Q)`$ on a legal row therefore has valuation $`2l`$
and costs $`R_l`$ after extracting this power. Here and below an
asserted valuation is a lower bound. Without the row the factor
costs at most $`l`$ positions. More precisely it expands as a sum
of terms of valuation at least $`-\delta`$ and scope at most
$`l-(p-1)\delta`$, for various $`0\le\delta\le v_p(l!)`$.
Apply the same falling factorial addition identity to the unary
summands with multiplicities $`f_i`$. Then
$`\delta=\sum_i v_p(f_i!)`$ works by
$`(p-1)v_p(f_i!)\le f_i-1`$ for positive multiplicities.

Groups with $`l<p`$ may simply be treated as $`l`$ singleton factors
$`Q-jP`$, up to a scalar unit. Such residuals retain every property
of $`Q`$ used here. We call $`l\ge p`$ a large group. All statements
allow repeated factors and repeated rows. When stating an external
budget $`s`$, we mean that the valuation holds even in the presence
of an arbitrary extra tester on $`z`$ positions, as long as
$`r+s+z`$ fits the available width. Thus each full-row substitution
is legitimate when the other current factors together cost at most
$`s`$, besides the extra tester.

### Products of large groups

Let a product consist only of large groups with total multiplicity
$`n>0`$. For

```math
\lambda=p-1\quad\text{or}\quad
  \lambda=\min(p-1,(d-1)/2), \qquad D=1+2\lambda,
```

and any integer $`1\le V\le 2n`$, its pairing has valuation at
least $`V`$ at external budget

```math
n+\lambda V-D.                      \tag{2}
```

The following bounds will be used for $`l\ge p`$:

```math
l\ge1+\lambda,\qquad
            R_l\le Dl-\lambda v_p(l!).                          \tag{3}
```

For $`D=d\le2p-1`$, the second bound follows since
$`R_l\le 2d-1`$ and $`\lambda v_p(l!)\le l-1`$.
For $`D=2p-1`$ and $`l=p`$, use
$`R_p\le2p^2-2p+1`$ by the arity hypothesis.
For $`l\ge p+1`$, use
$`R_l\le2p^2-1\le(2p-1)l-(l-1)`$.

A single group follows by row legality, since (2) is nonnegative
by (3). Otherwise reserve a largest group of multiplicity $`L`$,
and consider any other one of multiplicity $`l`$. If
$`V+v_p(l!)\le 2L`$, expand this group without its row as above.
For a term with parameter $`\delta`$ use induction on the other
groups with target $`V+\delta\le2L`$. The other groups still include
the reserve. The costs fit because the new target requires at
most $`\lambda\delta`$ extra and the expansion saves at least that
much in addition to releasing $`l`$ from the multiplicity budget.

If $`V+v_p(l!)>2L`$, use the full row on the chosen group.
This fits since the other groups cost at most $`n-l`$ and
$`l+\lambda V\ge D`$. Extract valuation $`2l`$ and apply induction
with target $`V'=\max(1,V-2l)`$ on the remaining groups. This is
within twice their total multiplicity. Since $`L\ge l`$ and the
targets are integral, one has $`V-V'\ge2l-v_p(l!)`$. Hence

```math
R_l+(n-l)+\lambda V'-D\le n+\lambda V-D
```

by (3). This proves (2).

### Singleton products

For a product of $`n`$ singleton residuals and
$`2\le V\le n+1`$, the pairing has valuation at least $`V`$ at
external budget

```math
n+(p-1)V-(2p-1).                       \tag{4}
```

It suffices to treat $`V=n+1`$, giving budget $`p(n-1)`$.
For smaller $`V`$ keep $`V-1`$ factors and use the remaining
$`n-(V-1)`$ as extra tester positions.

Induct on $`n`$. The first case is a single row. In general
replace the first factor $`Q`$ by $`Q^p`$. The difference has
valuation one without using legality, and after dividing by $`p`$
costs at most $`p`$ since it is an integer-valued polynomial of
degree $`p`$ in the unary sum. This last scope assertion follows
also by binomial expansion in the unary terms. Hence the
difference is handled by induction with target $`n`$ on $`n-1`$
residuals and cost $`p+p(n-2)`$.

Now use the first row on $`Q^p`$, keeping the other $`n-1`$ unaries.
On this row the factor is

```math
p^{2p}B^p=p^{2p}B+p^{2p+1}(B^p-B)/p .
```

The two terms have costs $`d,R_p`$ respectively after extracting
the displayed powers. A term with valuation $`g=2p`$ or $`2p+1`$
needs no further work when $`g\ge n+1`$. Otherwise apply induction
with target $`V'=\max(2,n+1-g)`$ to the remaining $`n-1`$ factors.
The new target is at most $`n`$. The cost of the extracted factor
fits because

```math
d\le 1+(p-1)(2p-1),\qquad
       R_p\le 1+(p-1)2p.
```

Indeed the external budget (4) decreases by at least
$`1+(p-1)(g-1)`$ when passing to $`n-1,V'`$. This proves (4).

### Combining the two estimates

The same claim (4) holds for arbitrary products of singletons
and large groups with total multiplicity $`n`$, for
$`2\le V\le n+1`$. Use induction on the number of factors.
The all-large and all-singleton cases are proved. When $`V\le n`$
use one singleton as one external tester position and induct.
Otherwise $`V=n+1`$. Let $`l`$ be the least large multiplicity.
Use that row, extracting $`2l`$ at cost $`R_l`$, with the remaining
$`n-l`$ positions as testers.

If $`n-l<l`$, there are no other large groups and the extracted
valuation already suffices. Otherwise the target
$`V'=\max(2,V-2l)`$ is at most $`n-l+1`$ and
$`V-V'\ge2l-1`$. Since $`R_l\le (2p-1)l-(p-1)`$ by (3)
and $`v_p(l!)\ge1`$, the cost fits in (4). This finishes the
induction.

Finally for the specified $`m,b,c`$, while $`m>1`$ and a singleton
is present, use its row for a gain of two at cost $`d`$. This
fits since $`d(m-1)+pb+c\ge n-1`$. Reduce $`m`$ by one, $`V`$ by
two and the external budget by $`d`$. For $`m=1`$ the mixed claim
(4) applies with $`n=1+b+c,V=2+b`$ at precisely budget $`pb+c`$.
If instead only large groups remain, apply (2) at
$`\lambda=\min(p-1,(d-1)/2)`$. This fits because

```math
n+\lambda V-D=D(m-1)+(1+\lambda)b+c
                      \le d(m-1)+pb+c .
```

This proves the upper bound.

## The lower bound

Use the [low-arity proof](pointed-cyclic.md#one-large-component), including the unique large component,
with one refinement to its source polynomial. For a support
size $`1\le s<d`$ put

```math
w(s)=\begin{cases}
                    2,&s\lt p,\\ 1,&p\le s\lt d.
                  \end{cases}
```

In every positive Taylor degree $`j`$ of $`F(\mathbf1+Y)`$ require
coefficients of support size $`s<d`$ to vanish modulo $`p^{w(s)}`$.
Eliminate in increasing degree and, within each degree, increasing
support as before. The correction in a degree $`j`$ is still a
degree-$`j`$ polynomial in differences multiplied by $`X_1^{P-j}`$.

For completeness the array on the $`l`$ linear slots now has all
lower sums zero modulo $`p^{w(s)}`$ even when $`l\ge p`$.
Indeed for $`1\le m\le l`$ the coefficient of $`z^m`$ in
$`F_j(Y+z\mathbf1)`$ is

```math
\binom{P-j+m}{m}F_{j-m}(Y)
```

by homogeneity, with $`P=p^2`$. Look at the monomial retaining
the heavier slots and $`l-m`$ specified linear slots. Terms
from smaller supports in $`F_j`$ have already been killed at
this precision. All others contributing must add exactly $`m`$
fresh linear slots. The displayed expression vanishes at this
monomial by the lower-degree induction when $`j>m`$, and when
$`j=m=s`$ by $`v_p\binom{P}{s}=2-v_p(s)\ge w(s)`$.
This gives all the required subset sums. Apply the same proof
of signed-pair spanning over $`\mathbb Z/p^{w(s)}\mathbb Z`$.
The path lifts to homogeneous differences can be subtracted
with arbitrary integer lifts of their coefficients.

The resulting exponent measure has marginals on $`s<d`$ positions
equal to the zero point modulo $`p^{w(s)}`$. Indeed on retaining
at most $`s`$ variables and setting the others to one all
nonconstant Taylor terms vanish to this precision. The required
pure powers vanish modulo $`P`$ because $`w(1)=2`$.
Use the resulting ordinary cores with $`P`$ outgoing occupied
ports as in the low-arity argument.

In the valuation count let $`m`$ active differences each see at
least $`d`$ positions, $`b`$ see at least $`p`$ but fewer than $`d`$,
and $`c`$ see fewer than $`\min(p,d)`$ nonempty positions.
The valuation is at least

```math
-m+c-v_p((m+b+c)!).
```

Indeed the interpolation parameter $`T=-1/p`$ is unchanged,
and the latter two classes supply one and two powers of $`p`$,
respectively.

If $`m\ge1`$, the usual discount bounds
$`dm+pb+c\le d+t-1`$ on restricted contexts, giving valuation
at least $`-h`$ by (1). If $`m=0`$ one may add a formal full slot
or upgrade a slot to full at no cost outside the cut. More
explicitly use the same nonempty small component and fixed
permutations in the [discount argument](pointed-scalar.md#the-discount-on-restricted-contexts).
If the component meets only one chosen copy and intersects an
ordinary core, at least $`r`$ observations belong to that one
core or are deterministic. The term can thus have at most
$`t-1`$ cost outside that core, charging $`p`$ per medium slot and
one per smaller slot. Count this core as one full slot even if
it is absent from the term. The denominator bound can only
increase. If it meets a deterministic source or only routers,
at least $`r`$ deterministic observations or $`r-1`$ savings are
available. For the latter case there are at least three ordinary
boundary positions in addition to $`r-3`$ spare ports, and the
ordinary positions on active paths occur in pairs. If there is
an unchosen copy leaf, at least $`r-1`$ observations are deterministic.

In either last case the remaining cost is at most $`t`$. If it
is positive, upgrade any occupied slot to a full slot, leaving
at most $`t-1`$ outside it. When it is zero there is no denominator
to check. In every case (1) now gives valuation at least $`-h`$.
This proves the claimed lower bound. $`\square`$

# Exact widths for powers of the cyclic wreath product

Fix a prime $`p`$, integers $`s\ge1`$, $`r\ge2`$, and a nonzero associative
unital ring $`R`$. Write $`W=C_p\wr C_p`$. Use all subgroup cosets of
arity at most $`r`$ on $`W^s`$. Let $`\lambda_R`$ be the least sufficient
[full saturated affine level](nilpotent.md#from-tables-to-a-functional)
and $`\omega_R`$ the least sufficient
[iterated cohomological width](fixed-point.md) on original variables.
Both use tables over $`R`$ of mass one.

**Theorem.** If $`p`$ is a unit then both quantities are infinite.
Otherwise

```math
\begin{aligned}
 \lambda_R&=
 \begin{cases}
 1& sr=2,\ p\text{ odd},\\
 2& 3\le sr\lt p,\ pR\ne p^2R,\\
 p&\text{otherwise},
 \end{cases}\\[4pt]
 \omega_R&=
 \begin{cases}
 r& sr=2\ \text{or}\ (sr\lt p,\ pR\ne p^2R),\\
 r+p-1&\text{otherwise}.
 \end{cases}
 \end{aligned}
```

At arity one both values are one over every such ring, by the common
unary support. For integers and odd $`p`$, the change at $`sr=p`$ is caused by a
degree-$`p`$ identity. It persists even though $`W`$ has an abelian
normal subgroup of index $`p`$. At $`p=2`$, $`W`$ is the dihedral group
of order eight.

## Reduction of the proof

Put $`A=\mathbb F_p[T]/(T^p)`$. Write

```math
E(X)=\sum_{h=0}^{p-1}X^h/h!,\qquad K(X)=(E(X)-1)/X .
```

Take $`W=A\rtimes\mathbb F_p`$ with law
$`(v,s_0)(v',s')=(v+E(s_0T)v',s_0+s')`$. This is the stated wreath
product, since $`E(jT)`$ for $`j\in\mathbb F_p`$ form a basis by
Vandermonde, cyclically permuted by $`E(T)`$. Its lower central
subgroups from the second onward are the successive powers of
$`T`$ times $`A`$, since $`E(T)-1`$ is $`T`$ times a unit. Its class is $`p`$,
the derived subgroup has exponent $`p`$ and the group exponent is
$`p^2`$ by (1) below.

If $`p`$ is a unit, use the subgroup $`C_p^2\le A`$ and the
[binary abelian obstruction](binary-abelian.md#lower-bound) at
arbitrarily large width. This also rules out any finite saturated
level $`l`$, since raw tables at width $`rl`$ give saturated level $`l`$.
One can use any subgroup in a lower bound, imposing membership by
unary constraints and using the cosets within it.

Suppose $`p`$ is a nonunit. By [additive reduction](abelian-width.md#upper-bound)
we may send table entries to $`\mathbb F_p`$, preserving all linear
laws and the unit. When $`pR\ne p^2R`$ we may similarly send them to
$`\mathbb Z/p^2`$. Over $`\mathbb F_p`$ the
[class argument](nilpotent.md#sharper-prime-specific-bounds)
gives level $`p`$ and its [block refinement](block-magnus.md) gives
width $`r+p-1`$, since $`D=p`$. Width is always at least $`r`$, by
pinning distinct variables to violate a single $`r`$-ary coset. The
row is invisible at lower widths.

* If $`sr=2`$, the [binary arguments](wreath-binary.md) prove all
  assertions. For odd $`p`$, saturated level one gives width two.
  The binary obstruction at $`p=2`$ also gives level at least two
  whenever $`s\ge1`$ and $`r\ge2`$.
* If $`3\le sr<p`$ and $`pR\ne p^2R`$, the interpolation below gives
  level at most two and width $`r`$. The [level-one obstruction](#failure-of-level-one)
  uses integer tables and so applies over every $`R`$.
* If $`sr\ge3`$ and $`pR=p^2R`$, the [abelian lower bounds](#the-abelian-lower-bounds)
  give level at least $`p`$ and width at least $`r+p-1`$.
* If $`sr\ge\max(3,p)`$, the [wreath product obstruction](wreath-obstruction.md)
  gives saturated integer tables through level $`p-1`$ and all pinned
  witnesses through width $`p`$. For $`r\ge3`$ the
  [longer rows](flow-width.md) give all pinned witnesses through
  width $`r+p-2`$. Sending integer weights to $`R`$ preserves them.

## Blocking

A saturated level-$`k`$ obstruction with relations of arity at most
$`rs`$ over a group $`H`$ gives one over $`H^s`$ at arity at most $`r`$.
Keep the variables in the first factor by unary membership. At
each occurrence split positions into at most $`r`$ nonempty blocks
of size at most $`s`$. Use a fresh variable in $`H^s`$ per block.
Require the list of blocks to belong to the original coset under
concatenation and identity padding. This is a coset since the
padding is an injective homomorphism. Equate each occupied block
coordinate to the original variable by a binary constraint.
Satisfiability is unchanged.

Each original variable and its membership row read the old
variable vertex. Each block, list row and projection row reads
the old tuple vertex. Every new arrow uses either the same old
vertex or the original arrow. Thus pushing forward the original
saturated tables preserves all the laws, including duplication.

## The abelian lower bounds

Use $`C_{p^2}\le W`$ as in (1), with $`pR=p^2R`$ and $`p`$ a nonunit.
For $`r\ge3`$ apply the [addition formula](abelian-width.md).
For $`r=2`$, $`s\ge2`$ use the
[binary formula](binary-abelian.md) on $`C_{p^2}^2`$. These give the
width assertion.

For saturation it suffices to use ternary addition on $`C_{p^2}`$,
blocking if necessary. Use the
[bipartite instance](abelian-width.md#a-bipartite-instance-and-its-canonical-variables)
at $`t=2`$, $`h=1`$, $`d=p-1`$, over $`\mathbb F_p`$. Each variable and
each constraint tuple is read at one star, using either endpoint
for shared edges. The [design construction](abelian-width.md#witnesses-at-arbitrary-pins)
gives consistent tables through $`d`$ stars. Under an arrow replacing
an edge read by the one from its opposite endpoint, keep at most
$`d-1`$ other readings. Expand their indicators and the edge indicator
in matching bits. In each reading all the edges involved meet its
chosen star, so each consistent monomial uses at most $`d`$ edges.
Its value is the same design weight regardless of the endpoint.
This proves the saturated laws. The same laws over $`\mathbb Z[1/p]`$
hold for uniform tables on legal stars, by extending to both
endpoints simultaneously. Combine the two systems by the
[additive maps into R](abelian-width.md#transfer-to-the-given-template).
The inconsistent charge total excludes a solution.

## The carry

For $`a\in\mathbb F_p`$ put $`\langle a\rangle=\widehat a^p\bmod p^2`$
for any integer lift $`\widehat a`$, independent of lift. In the cyclic
subgroup generated by $`w=(K(T),1)`$ one has

```math
w^n=\left(sK(sT)+\frac{\langle s\rangle-n}{p!}T^{p-1},s\right),
 \quad s=n\bmod p .                                           \tag{1}
```

Dividing by $`p!`$ here denotes division by $`p`$ followed by multiplication
by the inverse of $`(p-1)!`$ modulo $`p`$. For $`n\ge0`$ calculate over
$`\mathbb Z_{(p)}`$ using the polynomial
$`(E(T)^n-1)/T`$ before reduction. Comparison of $`E(T)^n`$ with
$`\exp(nT)`$ through degree $`p`$ gives the top coefficient
$`(n^p-n)/p!`$ and all lower coefficients of (1). This also gives
$`w^p=(T^{p-1},0)`$ by Wilson's theorem, so the formula extends to all
integers by periodicity.

From here through the interpolation assume $`3\le sr<p`$. Work
over $`\mathbb Z/p^2`$. Use the [saturated diagram](nilpotent.md#from-tables-to-a-functional)
with unary weights $`m_i`$ at alphabet $`D`$. We will use either level
two with pair tables $`M_2`$ or the iterated test at width $`r`$.

In the latter case restrict the vertex alphabets to surviving unary
labels and surviving assignments on each row, in argument order.
This uses at most $`r`$ variables even for repeated positions.
Take the unary weights from the empty pin by pushforward. Every
label at every vertex also has its **own** system with unary table
there the point mass at that label, by choosing that pin on the
original variables. All these systems satisfy the arrow laws.

For functions $`t:D\to\mathbb F_p`$ set

```math
z=\sum_i m_i t_i\pmod p,\qquad
 c_D(t)=\frac{\langle z\rangle-\sum_i m_i\langle t_i\rangle}{p!}
 \pmod p .
```

This carry commutes with pullbacks and $`c_D(at)=a c_D(t)`$ by
multiplicativity of the lifts. We need linear forms $`L_{D,t}`$ on
$`\mathbb F_p^D`$ with

```math
L_{D,t}(t)=c_D(t),\quad L_{D,0}=0,\quad L_{D,at}=L_{D,t}
 \ (a\ne0),\quad
 L_{D,t\circ\alpha}(b\circ\alpha)=L_{F,t}(b)\quad(\alpha:D\to F).
                                                               \tag{2}
```


Form a diagram with vertices $`(D,t)`$ and arrows as displayed in (2).
In each connected component take the direct sum of the unary function
spaces over $`\mathbb F_p`$, identifying functions with their pullbacks
along these arrows. The several functions $`t`$ represent a common class
in this quotient, with a common prescribed value $`c_D(t)`$. We must show
that if the class is zero then the prescribed value is zero.

For the iterated test, reduce each system from a single pin modulo
$`p`$. Its unary evaluations descend to a functional on the component
quotient by the arrow laws. Thus if the class is zero, every label
$`i`$ has $`t_i=0`$ by using its own pin. This gives $`c_D(t)=0`$.

For saturated level two, if the class is zero then so is the
class of $`t^{p-1}`$, since multiplication
at each vertex by its $`t^{p-2}`$ respects the identifications. Forget
the extra labels $`t`$ and lift the identifications to $`\mathbb Z/p^2`$.
It follows that in the corresponding unary quotient for the original
diagram both $`t`$ and $`t^{p-1}`$, with any lifts, are divisible by $`p`$.
Indeed reducing that quotient modulo $`p`$ just gives the quotient over
$`\mathbb F_p`$. The pair form descends to this original quotient in
each slot, so $`M_2(\widehat t,\widehat t^{p-1})=0\bmod p^2`$.
By duplication this equals $`\sum_i m_i\langle t_i\rangle`$, and $`z=0`$.
Thus $`c_D(t)=0`$ as required. Extend the prescribed value on the common
class linearly to the component quotient, using the zero functional
when that class is zero. Pull these functionals back and average over
the $`p-1`$ simultaneous nonzero scalings of the $`t`$ indices. This gives
(2), since $`a^{-1} c_D(at)=c_D(t)`$.

## Word interpolation

At a vertex $`D`$ use the following operation on inputs
$`(b_i,t_i)\in W`$, writing $`b_i^0`$ for the constant coefficient of $`b_i`$.

```math
F_D(b,t)=\left(
 K(zT)\sum_i m_i K(t_i T)^{-1}b_i+
 T^{p-1}L_{D,t}(b^0),z
 \right).                                                       \tag{3}
```

The operation commutes with all arrow substitutions by (2). We show
that for any list of at most $`p-1`$ input families on the same alphabet
it agrees on all these families with a single group word, having
exponent of each letter equal to a fixed integer lift of $`m_i`$.

First, independently of the list, start a word with those exponents
and correct the coefficients through degree $`p-2`$ one after another.
For fixed $`t`$, every word acts linearly over $`A`$ on the module inputs.
For constant module inputs $`b_i`$, the coefficient at $`T^j`$ is linear
in $`b`$ with coefficients homogeneous polynomials of degree $`j`$ in
the $`t_i`$, by expanding each signed letter and its preceding action.
This also holds for (3), ignoring its $`L`$ term. At degree zero the
values agree by the exponents. If lower degrees agree universally and
$`1\le j\le p-2`$, their discrepancy at degree $`j`$ vanishes at $`b=t`$.
Indeed one may evaluate instead at $`b_i=t_iK(t_iT)`$, since all lower
coefficients agree. These inputs are the powers $`w^{\langle t_i\rangle}`$
by (1), and (1) also gives agreement through degree $`p-2`$ on such
inputs. Vanishing at $`b=t`$ holds as a polynomial since $`j+1<p`$.

Consequently the discrepancy is a sum of

```math
P(t)(t_i b_l-t_l b_i)                                         \tag{4}
```

with $`P`$ homogeneous of degree $`j-1`$. To see this, group its terms
by the monomial obtained after replacing $`b`$ by $`t`$. Their coefficients
sum to zero, and pairwise differences within the group factor as (4).
These corrections are all realized by multiplying the word on the left
by iterated commutators. The commutator of two inputs gives module
leading coefficient $`t_i b_l-t_l b_i`$ at degree one. Further
commutation on the left by a letter multiplies the module by
$`E(t_hT)-1`$, raising degree and multiplying the leading coefficient
by $`t_h`$. Such commutators have zero exponents. This proves the
induction and gives a word $`W_0`$.

At the remaining degree $`p-1`$ the discrepancy between (3) and $`W_0`$
depends only linearly on $`b^0`$. For each $`t`$ it vanishes at $`b^0=t`$,
now by (1) and the carry correction (2). It vanishes for $`t=0`$, and
it is unchanged for $`t\mapsto at`$ with $`a\ne0`$, by homogeneity
of degree $`p-1`$ and (2). Thus it is enough to interpolate the
desired discrepancy on at most $`p-1`$ distinct nonzero projective rays.
For each chosen representative $`t`$, the forms $`t_i b_l-t_l b_i`$
span all linear forms annihilating $`t`$. To isolate this ray, take
a product of one linear form vanishing on each other ray and nonzero
on this one, extend to degree $`p-2`$ by additional factors nonzero here,
then normalize to value one here. Using these products in (4) with
$`j=p-1`$ realizes the needed discrepancy by commutators, simultaneously
on the entire list.

## Cosets

At each vertex use the [anchor map](nilpotent.md#normalizing-the-anchor)
with (3) coordinatewise in place of the word, using the ambient $`W`$
factors. It preserves the original
coset by word interpolation on the list of at most $`sr`$ factors.
Even if the alphabet was restricted, the anchor ranges over this
whole coset. If two anchors agree modulo $`\gamma_j`$ in each ambient factor, their images agree
modulo $`\gamma_{j+1}`$ in each factor. Indeed for a single factor
use word interpolation on the two input families from those anchors.
The word's exponent sum is one modulo $`p^2`$, an exponent of $`W`$ as
the quotient and module each have exponent $`p`$. Thus the central
difference cancels as in the anchor argument. After $`p`$ iterations
the value is independent of the initial legal anchor and the arrow
laws hold by (3). This gives both upper bounds. Isolated variables
may be assigned arbitrarily.

## Failure of level one

For $`sr\ge3`$ use [blocking](#blocking) if necessary. Take $`u=(1,1)`$.
It has $`u^p=(T^{p-1},0)`$ by summing the actions
$`E(jT)`$ over $`j\in\mathbb F_p`$. Require $`x_1,\ldots,x_p=u`$ by unary
pins and compute $`z=\prod_i x_i`$ by ternary multiplication graphs
on the cyclic subgroup generated by $`u`$. Require $`y_1=\cdots=y_p`$
by binary equalities and compute the same $`z`$ by iterating the
ternary subgroup graph

```math
((v,s),(v',s),(v+v',s))
```

on the $`y_i`$. This is impossible because its module output is zero.

Nevertheless use signed masses $`1-p,1,\ldots,1`$ on
$`d\in\{0,1,\ldots,p\}`$. Read
$`x_i=u^{[d=i]}`$, $`y_i=([d=i],[d\ne0])`$, and the partial graph
outputs by evaluation. Both chains end at
$`z=([d\ne0],[d\ne0])`$. Push the masses to all variables and
to all graph occurrences. For the other occurrences, the marginal of
each $`x_i`$ is $`\delta_u`$ and the marginals of the $`y_i`$ coincide,
so legal tuple tables on pins and equalities are immediate. This is a
saturated integer level-one witness.

# Polynomial-size templates with large integer width

**Theorem.** For every odd prime $`p`$ there is a template with all
singletons, a Mal'tsev polymorphism, $`5p^3`$ elements and maximum
arity three for which integer cohomological width is at least $`p+1`$.
With only unary and binary relations, $`O(p^5)`$ elements suffice for
the same lower bound. Thus in terms of domain size $`n`$ we get
$`\Omega(n^{1/3})`$ at arity three and $`\Omega(n^{1/5})`$ at arity two
along these families.

We use the [probe diagram](prime-class.md#probe-diagram) and
[facet completion](prime-facets.md). The new part is the encoding of
a degree-$`p`$ identity using operations on five small sorts. The
bounds count domain elements, independently of the total volume
of the relation tables.

## The basic operation

Write $`F=\mathbb F_p`$ and

```math
\beta(m)= (m^p-m)/p\bmod p,\qquad m\in\mathbb Z/p^2.
```

This is well-defined by integer lifts, and
$`m\mapsto(m\bmod p,\beta(m))`$ is a bijection because replacing $`m`$
by $`m+p`$ subtracts one in the second coordinate. Put

```math
Q(x,y,z)=((x-y+z)^p-x^p+y^p-z^p)/p,\qquad
 C(x,y,z)=Q(x,y,z)/(x-y).
```

Both are integral polynomials. The first numerator is zero modulo
$`p`$ identically and $`Q`$ is divisible by $`(x-y)(z-y)`$ by setting
$`x=y`$ and $`z=y`$. Reduce their coefficients modulo $`p`$. In particular
$`C`$ is homogeneous of degree $`p-1`$ and vanishes when $`z=y`$.

Use the first sort $`A=F^3`$ with elements $`(s,v,u)`$. Its ternary
operation takes the signed sum of the three inputs (first minus second
plus third) in every coordinate and adds to the last coordinate

```math
(v_1-v_2) C(s_1,s_2,s_3).
```

It is Mal'tsev, since the correction is zero when the first two
inputs agree or the last two agree. Where $`v_i=s_i`$ this is the
ordinary signed sum modulo $`p^2`$ in the coordinates $`(s_i,u_i)`$
via the bijection above. Indeed
$`\beta(m_1-m_2+m_3)=\beta(m_1)-\beta(m_2)+\beta(m_3)+Q(s_1,s_2,s_3)`$.

Take $`S\in\mathrm{GL}_2(F)`$ inducing a single cycle of the $`p+1`$
projective directions, for example multiplication by a primitive
element of $`\mathbb F_{p^2}`$ on its two-dimensional $`F`$-space.
Its $`(p+1)`$-st power is $`cI`$ for some $`c\ne0`$. The first rows of
$`S^j`$, $`0\le j\le p`$, run once through all directions up to nonzero
scale. Indeed $`S^d`$ has no eigenvalue in $`F`$ for $`1\le d<p+1`$,
since the corresponding element of the extension field lies outside
$`F`$. For a triple of column vectors $`z_i=(s_i,h_i)\in F^2`$ put
$`f(z_1,z_2,z_3)=C(s_1,s_2,s_3)`$ and let $`S`$ act on all three.
By homogeneity,

```math
\sum_{j=0}^{p} f(S^j z)
 =\sum_{\lambda\in F} C(s+\lambda h)+C(h)=0.
```

Here $`s,h`$ denote the triples of the respective components. The sum
over $`F`$ of a polynomial of degree at most $`p-1`$ is minus its
coefficient of degree $`p-1`$. Set

```math
P(z)=(p+1)^{-1}\sum_{j=0}^{p}j f(S^j z).
```

The preceding identity gives $`P(Sz)-P(z)=f(z)`$. Also $`P(cz)=P(z)`$,
and $`P`$ vanishes if $`z_2=z_3`$.

## Constraints

At every vertex with alphabet $`D`$ of the probe diagram, for all
functions $`a,b:D\to F`$, use variables in $`A`$ written

```math
g(a,b)=(t(a),t(b),L_b(a)).
```

Enforce the indicated dependencies and agreement of the first two
projections with the corresponding first projections of $`g(a,a)`$ and
$`g(b,b)`$ by binary projection equalities. Impose equality of $`g`$
under every arrow pullback. For $`a,b,b'`$ require the triple
$`g(a,b),g(a,b'),g(a,b+b')`$ to have common first coordinate and
coordinatewise addition on the last two. The relation is preserved
because the correction is linear in the second coordinates with the
same triple of first coordinates. Thus $`t`$ is linear and $`L_b(a)`$
is linear in the marker $`b`$. Also require

```math
L_b(d a)=L_b(a)\qquad(d\in F^\times).
```

This uses binary equalities with first coordinates scaled by
$`d`$ and other coordinates fixed. These are preserved by homogeneity
of $`C`$. For **all** functions $`a:D\to F`$, use the diagonal
$`g(a,a)`$ as a variable $`m(a)`$ over $`\mathbb Z/p^2`$, meaning the
first coordinate is its reduction modulo $`p`$ and the last is
$`\beta(m(a))`$. Require

```math
m(1_D)=1,\qquad m(d a)=\widehat d\,m(a),\qquad
 m(a+a')=m(a)+m(a')\quad\text{if }a,a'\text{ have disjoint supports},
```

where $`\widehat d=d^p\bmod p^2`$ on integer lifts. These are all
preserved by the signed sum modulo $`p^2`$. For $`x\in D`$ the canonical point
assignment $`g(a,b)=(a(x),b(x),0)`$ works because $`\beta(\widehat d)=0`$
and $`\widehat{de}=\widehat d\,\widehat e`$.

All these choices on compatible labels respect the arrow equalities.

## A projective line of tests

Impose the following equation

```math
\sum_{\lambda\in F}L_b(a+\lambda b)+L_b(b)=0                  \tag{1}
```

for all $`a,b:D\to F`$. To implement it using arity three and four
more sorts of size $`p^3`$, write $`z=(z_1,z_2,z_3)`$ for a triple
of top vectors $`z_i\in F^2`$, and set

```math
\mathbf P(z)=(z_1-z_2)P(z),\qquad
 \mathbf P'(z)=(z_1-z_2)(P(z)+f(z)).
```

Then $`\mathbf P(Sz)=S\mathbf P'(z)`$ and
$`\mathbf P(cz)=c\mathbf P(z)`$. Use four sorts $`(Z,u)\in F^2\times F`$ with Mal'tsev
operations taking the signed sum plus, respectively, the first or
second component of $`\mathbf P`$ or of $`\mathbf P'`$ added to the
last coordinate. The corrections vanish when the first two inputs
coincide or the last two do.

For $`0\le j\le p+1`$ write $`(a_j,b_j)^t=S^j(a,b)^t`$. Use pairs of
variables with common top $`Z_j=(t(a_j),t(b_j))^t`$ and separate
bottom coordinates making a column $`U_j`$ in the two $`\mathbf P`$
sorts. Likewise use $`U'_j`$ in the $`\mathbf P'`$ sorts with common
top $`Z_j`$ for $`0\le j\le p`$. Top equalities are binary by
projections. For those $`j`$ impose

```math
U'_j= U_j+
 \binom{L_{a_j}(a_j)}{L_{b_j}(a_j)},\qquad
 U_{j+1}=S U'_j,\qquad U_{p+1}=cU_0.                            \tag{2}
```

The last equation is imposed once at the end. Use a ternary
relation per scalar addition in the first equation, involving
one variable in each of the corresponding sorts and one $`g`$
variable. Impose that both auxiliary tops agree, and that the
$`g`$ top is the first component of the common top together with
its first or second component as appropriate. This relation is
preserved because $`\mathbf P'-\mathbf P=(z_1-z_2)f(z)`$. For the
second equation each scalar output uses the two input variables
in one ternary relation, requiring their tops equal and the
output top to be $`S`$ times that common top. This is preserved
by $`\mathbf P(Sz)=S\mathbf P'(z)`$. The closing equation uses two
binary relations, scaling top and bottom by $`c`$. Their preservation
uses $`\mathbf P(cz)=c\mathbf P(z)`$. All added variables are evaluated
on a single label by the indicated tops and zero bottom coordinates.

Telescope $`S^{-j}U_j`$. By linearity in the marker,

```math
S^{-j}\binom{L_{a_j}(a_j)}{L_{b_j}(a_j)}
   =\binom{L_a(a_j)}{L_b(a_j)}.
```

Thus the lower coordinate of the telescoping sum gives (1), since
the directions of the $`a_j`$ run through the projective line and
nonzero scaling does not change $`L`$.

Take the disjoint union of the five sorts. Impose sort memberships by
unary relations. Extend the operations to a single Mal'tsev operation
on the union by satisfying the two forced identities on mixed triples
and choosing arbitrary values on other mixed triples. Each column of
a relation is in one fixed sort. Thus all constraints, including all
singleton relations, are preserved. Only finitely many relations are
used, and they have arity at most three.

## Retrieving the distinguished argument

Write $`[\lambda_1\cdots\lambda_p]`$ for a coefficient of the unique
polynomial with exponents below $`p`$ representing a function on the
field. For pairwise disjoint indicators $`e_1,\dots,e_p`$, let
$`a=\sum_{i=1}^p\lambda_i e_i`$. Then

```math
[\lambda_1\cdots\lambda_p] L_a(a)=(p-1)!\prod_i t(e_i).
```

Indeed $`L_a(a)=\beta(\sum_i \widehat{\lambda_i}\,m(e_i))`$. In
the integer expansion of the $`p`$-th power minus the sum, divided
by $`p`$, pure terms are functions of individual $`\lambda_i`$ only.
In mixed terms the multinomial coefficient is divisible by $`p`$
and the marked scalars can be replaced by $`\lambda_i`$ modulo $`p`$.
Every exponent is then below $`p`$. The only mixed term using every
position has coefficient $`p!/p`$ times the displayed product.

On the other hand, $`L_a(a)=\sum_j\lambda_j L_{e_j}(a)`$. In the
$`j`$-th summand, after reducing powers by $`\lambda_j^p=\lambda_j`$,
the desired coefficient could come only from the constant and
degree-$`p-1`$ powers of $`\lambda_j`$ in $`L_{e_j}(a)`$. The latter
coefficient equals $`L_{e_j}(e_j)`$ by (1), independent of all
other scalars. Thus only the constant term contributes and we have

```math
\sum_{j=1}^p D(e_1,\dots,\widehat e_j,\dots,e_p;e_j)
   =(p-1)!\prod_i t(e_i),                                       \tag{3}
```

where

```math
D(f_1,\dots,f_{p-1};b)=
 [\lambda_1\cdots\lambda_{p-1}]L_b(\sum_i\lambda_i f_i).
```

This is natural under arrows, symmetric in the first $`p-1`$
arguments and linear in its last argument.

Since $`(p-1)!`$ is nonzero, dividing the tensor $`D`$ by this scalar gives exactly
the identity excluded by the [matching contradiction](prime-class.md#matching-contradiction),
using $`t`$ in place of $`\mu`$. That argument uses linearity only in the
last slot. Here $`t`$ is natural by the arrow equalities and normalized
by $`m(1_D)=1`$. The instance is unsatisfiable.

## Integer witnesses and binary encoding

Every variable reads just one old vertex, giving all visible relations
on the local supports. We verify the extra hypothesis of
[facet completion](prime-facets.md) on the assigned sorts. On a
finite nonempty closed set $`H`$ of tuples, fixing the second and third
inputs gives a permutation in the first, by triangularity and
finiteness. Fibers of the projection to any group of coordinates
therefore have equal size. Indeed writing $`M`$ for the operation,
for tuples $`b,c`$ in $`H`$ the map
$`x\mapsto M(x,b,c)`$ carries the fiber through $`b`$ injectively into
the one through $`c`$, and conversely after interchanging $`b,c`$.
The same applies to projection onto all but the last coordinate
of each sort. This top image is an affine space over $`F`$. Over each
top point the remaining coordinates also form an affine space since
the correction vanishes on three identical top inputs. Thus every
such $`H`$ has size a power of $`p`$, as does every nonempty pin fiber
(which is closed). Conditional uniform witnesses accordingly have
denominators powers of $`p`$. They combine with the localized ones by
Bézout as in that proof. Facet completion thus gives a stable
family with integer witnesses through width $`p`$.

For binary conversion introduce a sort for each ternary relation,
consisting of its tuples with the coordinatewise operation. Replace each
occurrence by one tuple variable in that sort with three projection
arrows. Every such occurrence involves just one diagram vertex. Thus all
new variables are still single-vertex readings and the fiber proof holds
by expanding the tuple sorts into their coordinates. Extend the operation
on mixed triples as before.

There are only constantly many ternary relations. The common-first
addition has size $`p^5`$ from the one shared first coordinate and two
independent pairs of other coordinates. The cyclic addition and each
ternary relation in (2) have size $`p^4`$, since in (2) the top vector
and two bottom entries determine the tuple. Scaling relations involving
varying scalars were already binary. This gives the binary bound.
$`\square`$

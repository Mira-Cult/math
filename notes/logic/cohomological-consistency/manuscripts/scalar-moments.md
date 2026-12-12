# Exact unary moment width of scalar affine systems

**Theorem.** Fix a finite field $`F=\mathbb F_Q`$ with $`Q=p^s`$, an arity
bound $`r\ge3`$ and a nonzero abelian coefficient group killed by $`p`$.
For satisfiable systems of affine equations over $`F`$ on scalar
variables, with constraint scopes of size at most $`r`$, the least
width at which compatible tables on true solution projections admit a
single global measure realizing their unary marginals is

```math
r+\lceil\log_2(s(p-1))\rceil .
```

The [moment problem](moments.md#statement) here allows arbitrary common
mass. The lower examples use integral mass-one tables before reduction.
All equations use $`F`$-linear forms, so for $`s>1`$ this class need not
contain all affine systems on the additive group of $`F`$.

## Upper bound

First take coefficients in $`F`$. Translate by one solution so that the
solution space $`S`$ is linear. Write $`x_i`$ for the coordinate forms on
$`S`$. For $`1\le e<Q`$ let $`E_e`$ consist of the vectors
$`(\varphi(x_i^e))_i`$ for linear functionals $`\varphi`$ on the homogeneous
polynomials of degree $`e`$ on $`S`$. Write $`e=\sum_{j=0}^{s-1} e_j p^j`$
in base $`p`$ and let $`w(e)=\sum_j e_j`$. We claim that at width
$`r+\lceil\log_2 w(e)\rceil`$ the vector of unary moments
$`(\mathbb E x_i^e)_i`$ belongs to $`E_e`$. The expectation symbol denotes
pairing with the given table, with no restriction on its mass.

If $`w(e)=1`$ then $`e=p^j`$. All linear identities among the $`x_i`$ are
spanned by the primitive equations by Gaussian elimination. Applying
the field automorphism $`z\mapsto z^{p^j}`$ to coefficients gives the
corresponding spanning statement for identities among the $`x_i^e`$.
Each transformed equation holds under expectation by its row table.
The assignment $`x_i^e\mapsto\mathbb E x_i^e`$ therefore extends to a
linear functional as required.

If $`w(e)\ge2`$, split $`e=a+b`$ without carries by partitioning the
$`w(e)`$ powers of $`p`$ in its digit expansion into two parts of sizes
$`\lceil w(e)/2\rceil`$ and $`\lfloor w(e)/2\rfloor`$. Form

```math
M_{ik}=\mathbb E(x_i^a x_k^b).
```

Each column lies in $`E_a`$ by induction. Indeed take the tables on
$`U\cup\{k\}`$, weight by $`x_k^b`$ and project to $`U`$. These are compatible on
true projections at width one less, including when $`k\in U`$. Similarly each
row lies in $`E_b`$. Over a field this implies $`M\in E_a\otimes E_b`$, as seen
by extending bases of the two subspaces to full bases.

The diagonal of such a matrix belongs to $`E_e`$. In a basis of $`S^*`$,
write $`x_i=\sum_t c_{it}Y_t`$. Then

```math
x_i^e=\prod_{j=0}^{s-1}
           \left(\sum_t c_{it}^{p^j}Y_t^{p^j}\right)^{e_j}.
```

Thus $`E_e`$ is spanned by the vectors
$`(\prod_t c_{it}^{\sum_j n_{tj}p^j})_i`$ over all $`n_{tj}\ge0`$ with
$`\sum_t n_{tj}=e_j`$ for every $`j`$. Distinct arrays yield distinct
monomials in the $`Y_t`$ by uniqueness of base-$`p`$ digits, and the
multinomial factors are nonzero since $`e_j<p`$. The same descriptions
hold for $`a,b`$. Products of their spanning vectors lie in $`E_e`$ by
adding the arrays, since $`a+b`$ is carry-free. This proves the claim.

Homogeneous polynomial spaces of degrees $`0,\dots,Q-1`$ on $`S`$ are
independent as spaces of functions since each individual exponent is
below $`Q`$, by interpolation. At the stated width choose the functional
realizing the moments in each degree, using the common mass at degree
zero. Extend their direct sum to all functions on $`S`$ by completing a
basis. Its values on point indicators form the desired measure, since
the first $`Q`$ powers span all functions on a scalar coordinate.

For $`\mathbb F_p`$ coefficients, embed the entries into $`F`$ and apply
an $`\mathbb F_p`$-linear retraction $`F\to\mathbb F_p`$ fixing $`1`$ to the
resulting measure. For the given coefficient group work coordinatewise
on a basis of the finite $`\mathbb F_p`$-span of its table entries.

## Lower bound

For $`Q=2`$ a single homogeneous row of arity $`r`$ with all coefficients
nonzero has all proper projections full. The restrictions of an
inconsistent assignment give the lower bound, since their unary
expectations violate the row equation.

For $`Q>2`$ put

```math
b=\lceil\log_2(s(p-1))\rceil-1,\quad B=b+1,\quad
 q=2^b+1\le s(p-1),\qquad K=r+b .
```

Choose $`a_1,\ldots,a_q\in\{0,\ldots,s-1\}`$ with each value repeated
at most $`p-1`$ times and put $`e=\sum_{h=1}^q p^{a_h}`$. Thus $`e<Q`$,
and its digits $`e_j`$ count occurrences of $`j`$.

We first give a signed table construction on a grid of $`q`$ rows.
An observation of a whole row or of a whole column costs one unit
in this construction. The remaining steps implement suitable
observations by scalar variables and encode the code of a row by
equations of arity $`r`$.

## Signed tables on a grid

Let $`C\subseteq F^I`$ be a linear code on a nonempty finite
set of sites $`I`$, projecting onto every set of at most $`B`$ sites.
Call a $`q`$-row array true if every row is in $`C`$. There is a signed
integer measure $`M`$ of mass zero on **unrestricted** arrays such that

1. on the union of $`R`$ whole rows and $`S`$ whole columns, where
   $`|R|+|S|\le B`$, its marginal is the marginal of a signed measure
   on true arrays depending on $`S`$,
2. for one anchor site $`a\in I`$ its marginal on column $`a`$ is
   $`(\delta_1-\delta_0)^{\otimes q}`$, and on every other individual
   column the marginal is zero.

Write $`V`$ for the free abelian group of zero-mass integer measures
on $`C`$, and $`K_T`$ for the kernel of its projection to the sites $`T`$.
Thus $`K_\varnothing=V`$. Inside $`V^{\otimes q}`$ write $`F_l(K_T)`$ for
the span of elementary tensors with at least $`l`$ factors in $`K_T`$.
For every fixed $`S`$, $`|S|\le B`$, all the $`K_T`$ for $`T\subseteq S`$
are simultaneously spanned by subsets of one basis, and

```math
K_T+K_U=K_{T\cap U}
                 \qquad(T,U\subseteq S).                       \tag{1}
```

Indeed the projection onto zero-mass measures on the full space
$`F^S`$ is split by any section of the code projection.
Take a basis of its kernel. On that full space use the tensor basis
obtained at each site from $`\delta_0`$ and all
$`\delta_x-\delta_0`$ with $`x\ne0`$, omitting the product with only
$`\delta_0`$ for the zero-mass subspace. A basis element survives
projection to $`T`$ exactly when all its differences lie inside $`T`$,
and the surviving images are independent. Lifting this basis proves
both assertions. It follows from (1) by expanding tensors that

```math
F_{l+l'-1}(K_{T\cap U})\subseteq F_l(K_T)+F_{l'}(K_U).        \tag{2}
```


For $`0\le t<B`$ put $`L_t=2^{B-t-1}+1`$, so $`L_0=q`$.
Construct $`M_S\in V^{\otimes q}`$ for all $`|S|\le B`$, satisfying

```math
M_S-M_T\in F_{L_{|T|}}(K_T)
                        \qquad(T\subsetneq S).                 \tag{3}
```

Start with $`M_\varnothing=0`$. Take $`M_{\{i\}}=0`$ for $`i\ne a`$,
and $`M_{\{a\}}=(\delta_v-\delta_0)^{\otimes q}`$ for any $`v\in C`$
with $`v_a=1`$. This fulfills (3) since $`F_q(K_\varnothing)=V^{\otimes q}`$.

Proceed by increasing $`|S|`$. In the simultaneous basis above, (3)
just prescribes individual coefficients, so it suffices to check
that any two prescriptions agree where both apply. Equivalently for
proper $`T,U\subset S`$, we need

```math
M_T-M_U\in F_{L_{|T|}}(K_T)+F_{L_{|U|}}(K_U).
```

For nested sets this follows from the earlier prescriptions. For
incomparable sets use (3) for their intersection, then (2), since

```math
L_{|T\cap U|}\ge L_{|T|}+L_{|U|}-1 .
```

This proves existence over the integers.

On the union of rows $`R`$ and columns $`S`$, $`|R|+|S|\le B`$, prescribe
the projection of $`M_S`$. These prescriptions agree on every cell
intersection, even for nonnested choices of rows and columns. In
fact compare $`(R,S)`$ and $`(R',S')`$, writing $`T=S\cap S'`$. When
$`S=S'`$ use the same measure. Otherwise (3) implies that
$`M_S-M_{S'}\in F_{L_{|T|}}(K_T)`$. If $`S=T\subsetneq S'`$, the
intersection reads at most $`|R|\le B-|T|`$ rows outside the columns
in $`T`$. The reverse nesting is identical. For incomparable column
sets it reads at most $`|R|+|R'|\le 2(B-|T|-1)`$ rows outside them.
Both bounds are strictly less than $`L_{|T|}`$, since for $`h\ge1`$
one has $`2^{h-1}+1>\max(h,2h-2)`$. Hence some $`K_T`$ factor vanishes
on projection to the intersection, proving agreement.

These consistent signed measures extend to an integer measure on
all unrestricted cells. Use the same tensor basis of point masses
and differences on the full array. For each difference set of cells,
take the coefficient specified by any containing context if there
is one and otherwise take zero. Agreement on intersections makes
this well defined and projection recovers all the prescriptions.
This gives $`M`$ with both asserted properties.

## A sparse description of each row

Choose $`m`$ with $`m(Q-1)>eK`$, put $`I=F^m`$, and take $`C`$ to consist
of evaluations on $`I`$ of all polynomials of degree at most $`K`$. Then

```math
\sum_{i\in I}\prod_{h=1}^q x_{hi}^{p^{a_h}}=0
                     \quad\text{on true arrays}.               \tag{4}
```

Indeed every monomial of degree at most $`eK`$ has an exponent less
than $`Q-1`$, so summing over that variable gives zero. Moreover $`C`$
projects onto any at most $`K+1`$ sites. For a chosen point of such
a set, multiply at most $`K`$ affine linear forms separating it from
the other points. Thus every nonzero dual word has weight at least
$`K+2`$.

We use the following encoding, proved here for completeness.
There is a code $`\widehat C`$ projecting onto $`C`$ on its public
sites $`I`$, with additional private coordinates and homogeneous
equations of arity $`r`$. Every nonzero dual word of $`\widehat C`$ has
weight at least $`r`$, and every such word of weight at most $`K`$
contains at least $`r-1`$ private coordinates.

Use a spanning family of support-minimal nonzero words $`w\in C^\perp`$.
They span by subtracting a suitable multiple of a smaller word and
inducting on support size. To encode $`\sum_i w_i x_i=0`$ use one
vertex for each nonzero term and, if $`r-1`$ and the number of terms
are both odd, split one term into two nonzero terms on the same
coordinate. This is possible since $`Q>2`$. No nonempty proper
subset of the terms sums to a dual word, including zero. Before
splitting this is minimality. After splitting, a nonempty subset
with smaller support still has nonzero sum as a coefficient vector.
If a proper subset has full support, it contains all other terms
and one split term. Subtracting the original word would give an
impossible singleton dual word.

On the resulting vertices take an $`(r-1)`$-regular multigraph every
nontrivial cut of which has at least $`r-1`$ edges. If $`r-1`$ is even,
use $`(r-1)/2`$ parallel copies of a cycle. If $`r-1`$ is odd, use
$`(r-2)/2`$ copies of a cycle and the antipodal matching on that
even cycle. Any cut with only two crossing cycle edges cuts off a
cyclic interval, which has a matching edge leaving it. All other
nontrivial cuts already have at least four crossing cycle edges.
Orient the edges, use one new private coordinate per edge and impose
at each vertex that its divergence equals its assigned public term.
These equations have arity $`r`$. They admit a flow precisely when
the total is zero, by solving on a spanning tree. Use disjoint
private coordinates for all graphs.

Every dual word of $`\widehat C`$ is a linear combination of these
vertex equations. In a graph on which the multipliers are nonconstant,
the private coefficients are nonzero precisely on edges with unequal
endpoint multipliers. There are at least $`r-1`$ such edges by the cut
bound. In case of equality the multipliers have just two levels,
since summing cut sizes over all nonempty level sets counts every
such edge twice. If all multipliers are constant on their graphs,
the result is a public dual word. If exactly $`r-1`$ private coefficients
occur, there is just one nonconstant graph with two levels. Modulo
the public dual, its public part is a nonzero multiple of the sum
over a proper nonempty subset of its terms. Thus this public part
cannot vanish. This proves both weight properties.

## From grid observations to scalar observations

Use $`q`$ independent copies of $`\widehat C`$ for the rows. At each
public site include a variable for every nonzero linear form in the
$`q`$ public entries there, using the entries themselves for the
coordinate forms. Enforce scalar multiples by binary equations and
build every other form recursively by ternary additions. Relaxed
assignments have arbitrary words on all public and private
coordinates, with the linear forms still computed correctly. True
solutions require the words to lie in $`\widehat C`$.

Extend the signed measure $`M`$ on public arrays by a fixed function
lifting each public row to a word with its private coordinates,
chosen to land in $`\widehat C`$ whenever that row is in $`C`$. Such
a function exists by the encoding. Also calculate all linear forms.
We claim the marginals on every context of at most $`K`$ variables
are supported on the true projections.

If the true and relaxed projections coincide there is nothing to
check. Otherwise, by taking a linear functional separating the two
images, some linear combination of the observed readings on the
unrestricted words is a nonzero tuple of dual words. Let $`J`$ be the
nonempty set of rows with nonzero dual word. Each has at most $`K`$
nonzero coefficients, since an observation reads at most one
coordinate per row. We can read all the observations using full
public rows and public columns as in the grid construction.
Take all rows in $`J`$, take every other row on which any private
coordinate was observed, and take each public column where a reading
uses a row outside $`J`$.

If $`|J|\ge2`$, at least $`(r-1)|J|`$ observations are private within
$`J`$. The cost of the indicated grid choices is therefore at most

```math
|J|+K-(r-1)|J|\le b+1=B ,
```

since $`r\ge3`$. If $`J`$ is a singleton, its dual word has weight
at least $`r`$. Each nonzero coefficient requires one observation at
its position. At a public position with such a coefficient, if any
reading uses a row outside $`J`$, at least two observations at this
position are needed because those other coefficients must cancel.
Thus at most $`K-r`$ observations remain to account for extra public
columns or private coordinates in other rows. Including the one
full row in $`J`$, the cost is at most $`B`$ again.

By the grid property the measure on the selected rows and columns
is the marginal of an integer measure on true public arrays. Our
fixed lift takes these arrays to true solutions and reads all the
observations from the selected cells. Their table is consequently
supported on the true projection, as claimed.

## Separation

At each public site $`i`$, given $`\lambda\in F^q`$, the unary
observations can test the polynomial

```math
\left(\sum_{h=1}^q \lambda_h x_{hi}\right)^e .
```

For $`\lambda=0`$ the test is zero. Interpolation in $`\lambda`$ expresses
the coefficient of $`\prod_h \lambda_h^{p^{a_h}}`$ as an $`F`$-linear
combination of these tests, since each individual degree is below $`Q`$.
By the digit expansion used in the upper bound, this coefficient is

```math
\left(\prod_j e_j!\right)\prod_{h=1}^q x_{hi}^{p^{a_h}} .
```

Summing over all sites gives zero on every solution by (4), whereas
the pairing with our marginals reduced into $`F`$ gives
$`\prod_j e_j!\ne0`$ by the single-column prescriptions.

Multiply the integer tables by any nonzero element of the coefficient
group. An $`\mathbb F_p`$-linear map from that group to $`F`$ sending the
element to $`1`$ would take any global realization to one contradicted
by the preceding test. Adding the marginals of a true point measure
first gives integer input of mass one with the same obstruction.

For any $`d\ge1`$ this gives the lower bound

```math
r+d-1+\lceil\log_2(s(p-1))\rceil
```

for realization on all contexts of size at most $`d`$. Use the
zero-mass version of the obstruction, subtracting the marginals of
a true point if necessary. Introduce $`d-1`$ free variables and on
contexts containing all of them tensor with $`\delta_1-\delta_0`$
in each free variable. Take zero on contexts missing any free
variable. This gives compatibility at width one below the claimed
bound. Filtering a global realization on every free variable equal
to one would give the impossible unary realization. Again one may
add the marginals of a true point to prescribe the common mass.

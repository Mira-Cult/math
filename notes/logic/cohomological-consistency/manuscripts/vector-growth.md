# Integer width for central extensions of vector spaces

Consider templates formed from a disjoint union of finite sorts
$`V_i\times W_i`$ carrying operations

```math
((x,u),(y,v),(z,w))\longmapsto
 (x-y+z,u-v+w+f_i(x,y,z))
```

with $`f_i(x,x,z)=f_i(x,y,y)=0`$. The spaces $`V_i,W_i`$ are over a
prime field $`F_i`$ which may depend on the sort. Zero-dimensional
spaces are allowed. Each relation designates one sort at each
argument and is preserved by the indicated operations. Include
all singleton relations. Extending the operations on mixed triples
so that the Mal'tsev identities hold makes this a Taylor template. A variable
occurring in several rows must have a consistent sort under a stable
family at width at least the arity, by unary support.

**Theorem.** Among these templates of size at most $`n\ge2`$, the largest integer
cohomological width is

```math
\Theta(r+n^{1/3})\quad(r\ge3),\qquad
 \Theta(n^{1/5})\quad(r=2),
```

for maximum arity bound $`r`$, with absolute constants. The lower bounds apply
also to exactly
$`n`$ elements by adding singleton sorts. The same growth holds for
[arbitrary finite abelian groups in both layers](abelian-extensions.md).
The matching upper bound for arbitrary Taylor templates remains open.

The special cases that control the exponents are as follows.
If every sort has total dimension at most two, the maximum relation
arity suffices. For binary languages, width two suffices even when
each sort has total dimension at most four. Both statements concern
the integer [fixed-point test](fixed-point.md). The lower bounds use
the [five-sort example and its binary encoding](small-templates.md).

## Row structure

After testing nullary rows and identifying repetitions, ignore isolated
variables, which can be assigned arbitrarily. A variable involved in
rows has a designated sort, since conflicting requirements already give
empty support at the width of those rows.

In a product of sorts, every nonempty closed relation has an affine top
projection, meaning a coset in the product of the additive groups $`V_i`$.
Indeed the top operation is $`x-y+z`$. Every bottom fiber is also a coset,
since with three equal tops the correction vanishes. The direction
subgroup $`W`$ of the bottom fiber is independent of the top tuple.
The difference of two bottoms in a fiber translates every other fiber
into itself, by using them in the first two arguments. This gives both
inclusions between any two direction subgroups.

Every row splits as a product of relations on its prime components.
In fact its affine top projection and its common bottom direction
subspace are cosets and subgroups of finite abelian groups, so they
split into prime components. The bottom coset label modulo that
direction subspace is a function on the top projection. Its
$`p`$-component is constant as the other top components vary with
the $`p`$-part fixed. Indeed it preserves the heap under such variations
because $`f_i`$ vanishes on constant top triples at all the $`p`$-sorts.
An affine map from a coset of a group of order prime to $`p`$ to an
elementary abelian $`p`$-group is constant. This proves splitting.

Project the stable family and tables separately to each prime,
extending a context to a full original row when needed to justify
local legality. Taking a greatest stable family first guarantees
closure under the given operations. Thus each prime component can be
treated with its own effective dimension and field.

## An elementary field upper bound

The direct polynomial calculation here is useful when the
corrections have low degree. The
[cyclic tensor argument](central-affine.md#prime-field-tables-on-vector-spaces)
gives width $`r+p-1`$ even without a degree or dimension bound.

Fix a single prime field $`F=\mathbb F_p`$, and consider compatible
rows of arity at most $`r`$. We allow different sorts at the variables.
Let $`d`$ be the largest dimension of the top spaces $`V_i`$. Define

```math
D=1+d(p-1).
```

A single compatible mass-one system of $`F`$-tables on locally legal
assignments through width $`r+D-1`$ gives a solution. Repeated positions may
first be identified
by diagonal pullback. Empty rows already reject and genuine nullary
rows can be removed.

Write $`\mathbb E`$ for expectation. Each row projects to a nonempty
affine subspace of the product of the top spaces, since the top
operation is the ordinary heap. The global system of these affine
constraints has a solution $`b_i=\mathbb E x_i`$ by unary consistency.
Denote its solution space by $`T`$.

The tables yield a linear functional on top polynomials of total
degree at most $`D`$, by evaluating each monomial on its own variable
scope. This functional depends only on values on $`T`$. Indeed it kills
every product of a row's top affine equation and a polynomial of
degree at most $`D-1`$, by evaluating each product term on the whole
row together with at most $`D-1`$ other variables. Use invertible
affine coordinates in the full top space so that $`T`$ is defined by
setting chosen coordinates to zero, taking those coordinates from
independent row equations. A polynomial vanishing on $`T`$ expands
in these coordinates as a sum of the killed products plus a
polynomial on the remaining coordinates which vanishes identically
on their entire space. This remaining polynomial vanishes identically
also when expressed in the original variables. Reducing individual
exponents by $`x^p=x`$ does not change expectation, and the reduced
polynomial is zero by interpolation. This proves the assertion.

The bottom fibers of a row are cosets of a common subspace. For each linear
functional
$`\alpha=(\alpha_i)`$ vanishing on this subspace, write

```math
\sum_i \alpha_i u_i = g(t)
```

for the resulting scalar equation on the row, where the row tops
are parameterized by affine coordinates $`x_i=b_i+L_i t`$. These
equations characterize the row over its affine top projection.

The function $`g`$ has a reduced polynomial of total degree at most $`D`$.
Indeed, by compatibility,

```math
g(a+t)-g(a)-g(t)+g(0)=
 \sum_i\alpha_i f_i(b_i+L_i a,b_i,b_i+L_i t).
```

The right side has degree at most $`d(p-1)`$ in $`t`$ alone, by
using the reduced polynomial in the third input of each $`f_i`$ and
reducing again after substitution.
On the left a monomial of reduced $`g`$ of degree $`q\ge2`$ gives a
nonzero mixed term of degree $`q-1`$ in $`t`$. For example move one copy of a
variable into $`a`$ and leave the rest in $`t`$. Its coefficient
multiplier is an exponent between $`1`$ and $`p-1`$ and no other
monomial can contribute. No individual exponent needs reduction in
this expansion. Hence the indicated degree bound follows. By extending
the affine parameter inverse to all row tops, view $`g`$ as a polynomial
on those tops of the same degree bound. Its expectation by the top
functional agrees with its expectation on the full row.

Consider any linear combination of the bottom equations in which
all bottom coefficients cancel. The same combination of their
right sides defines a function $`G`$ on $`T`$ satisfying

```math
G(x-y+z)-G(x)+G(y)-G(z)=0
```

because the error contributions of $`f_i`$ cancel, variable by
variable. Thus $`G`$ is affine on $`T`$. The top functional gives
$`G(b)=\mathbb E G`$, by the dependence only on $`T`$ and the choice
of $`b`$. On the other hand $`\mathbb E G=0`$ by the row equations and
the common unary bottom expectations. This proves consistency of
all the linear bottom equations at $`b`$ and gives the desired solution.

## An integer correction on scalar projections

Fix $`F=\mathbb F_p`$. Later we need the correction on a chosen quotient
as well as the original sorts. We formulate it as a linear functional.

Write

```math
\delta h(x,y,z)=h(x-y+z)-h(x)+h(y)-h(z).
```

For a finite-dimensional space $`C`$ with a mass-one signed integer
distribution $`\mu`$ of mean zero in $`C`$, let $`\mathbb E`$ denote its
expectation. We define a linear functional $`D_{C,\mu}`$ on the space
of $`F`$-valued functions on $`C^3`$. It is prescribed on the subspace
spanned by the following two families.

* $`D_{C,\mu}(\delta h)=\mathbb E h-h(0)`$.
* For a scalar linear form $`l:C\to F`$ and any $`\varphi:F^3\to F`$,
  take the reduced polynomial of $`\varphi`$ and write

```math
(\partial_1\varphi)(0,0,X)=H'(X)+cX^{p-1},
   \qquad H(0)=0,\quad\deg H\lt p.
```

  Prescribe

```math
D_{C,\mu}(\varphi\circ l)=
    \mathbb E H(l)+c\frac1p\mathbb E\big[\widetilde l^{\,p}\big]
    \pmod p .
```

  Here $`p=|F|`$, composition on triples is coordinatewise, and tildes
  are arbitrary integer lifts of values. The last numerator is
  divisible by $`p`$.

**Consistency.** A relation between the prescriptions has the form
$`\delta g=\sum_i\varphi_i\circ l_i`$, absorbing signs and coefficients.
Write $`h_i(X)=(\partial_1\varphi_i)(0,0,X)=H_i'(X)+c_iX^{p-1}`$ as
above. Set the middle argument to zero and differentiate in the first
argument at zero. With $`l_i`$ also denoting its column of coefficients,
this gives

```math
\nabla g(t)-\nabla g(0)=\sum_i l_i h_i(l_i(t)).
```

The differentiation is legitimate in characteristic $`p`$. In the
reduced polynomial of $`g`$ the substitution $`g(a+t)`$ has all powers
of each coordinate of $`a`$ and $`t`$ separately below $`p`$. Likewise the
first and third scalar arguments of $`\varphi_i`$ each occur with degree
below $`p`$, and use linear forms in separate variables. Thus the original
identity at $`(a,0,t)`$ holds formally by interpolation.

Subtract $`\sum_i H_i(l_i(t))`$ and $`\nabla g(0)\cdot t`$ from $`g(t)`$
to obtain the reduced polynomial $`g_0(t)`$. Then

```math
\nabla g_0(t)=\sum_i l_i c_i\,l_i(t)^{p-1}.
```

The $`j`$-th derivative has coefficient zero at $`t_j^{p-1}`$, so
$`\sum_i c_i l_{ij}^p=0`$ for each $`j`$. Choose integer lifts of the
scalars and linear forms. Put

```math
Q(t)=\frac1p\sum_i\widetilde c_i\,\widetilde l_i(t)^p.
```

The coefficients are integers. Pure powers use the preceding vanishing
and mixed multinomial coefficients are divisible by $`p`$. Its gradient
modulo $`p`$ equals that of $`g_0`$. Thus the difference of these two
polynomials over $`F`$ has only monomials with all exponents divisible
by $`p`$. As $`g_0`$ is reduced and $`Q`$ has degree at most $`p`$, only the
constant and pure $`p`$-th powers can occur. As a function this difference
is affine. In evaluating $`Q`$, arbitrary lifts of $`l_i(t)`$ may be used,
since congruent integers modulo $`p`$ have equal $`p`$-th powers modulo
$`p^2`$. Taking expectation at mean zero gives

```math
\mathbb E g-g(0)
  =\sum_i\left(\mathbb E H_i(l_i)+
                 c_i\frac1p\mathbb E[\widetilde l_i^{\,p}]\right)
 \quad\text{in }F.
```

The divisibility by $`p`$ before reducing uses the integer tables and
$`\mathbb E l_i=0`$. This proves consistency of the prescriptions.
The argument also allows a sum of terms of the form $`\delta h`$ by linearity.

We call functions of the form $`\delta h`$ coboundaries.
Extend the functional linearly in any way to all functions on $`C^3`$. For
vector-valued
functions apply it by coordinates, so application commutes with
linear maps on the values.

One consequence is important. If $`q:C^3\to F`$ is a coboundary plus
a pullback of a scalar function along a linear form, the value
$`D_{C,\mu}(q)`$ commutes with every linear pullback from another
space whose distribution pushes forward to $`\mu`$. This follows
termwise from the two prescriptions.

### Rounding on scalar tops

Suppose every sort with nonzero bottom has top dimension at most one.
This includes total dimension at most two. Even a mass-one integer
table per row with common unary marginals suffices. Write
$`b_i=\mathbb E x_i`$ as before and translate top origins to $`b_i`$,
changing $`f_i`$ accordingly. The top row projections are now linear.
Write $`\mu_i`$ for the signed unary distribution on $`V_i`$ and choose

```math
x_i^*=0,\qquad
 u_i^*=\mathbb E u_i-D_{V_i,\mu_i}(f_i).
```

On any row let $`R`$ denote the linear top projection, $`r_i:R\to V_i`$
its coordinate maps and $`\mu`$ the signed top table there. A bottom
equation $`\sum_i\alpha_i u_i=g(x)`$ on $`R`$ gives
$`\delta g=\sum_i(\alpha_i f_i)\circ r_i`$ by compatibility.
All summands are scalar pullbacks or zero. Applying $`D_{R,\mu}`$ and
the pullback rule gives

```math
\mathbb E g-g(0)=\sum_i \alpha_i D_{V_i,\mu_i}(f_i).
```

Since $`\mathbb E g=\sum_i\alpha_i\mathbb E u_i`$, this solves the
bottom equation at the chosen point. All such equations characterize
membership in the row. The formula also honors any unary point masses
since the centered top is then zero and the prescribed scalar
corrections are zero on the point distribution.

## Binary constraints through total dimension four

This is the elementary abelian case of the
[binary small-order proof](abelian-extensions.md#binary-rows-of-small-order).
For each prime, total dimension at most four limits the order of
each sort to $`p^4`$. Synchronizing the top quotients along paths
uses the unary pinned witnesses, and the scalar correction used
there is proved above.

## Growth

For each prime component, put $`e=\max_i(\dim V_i+\dim W_i)`$ over
the sorts used there. Let $`s=3`$ for $`r\ge3`$ and $`s=5`$ for $`r=2`$.
The small-dimension arguments give width $`r`$ when $`e<s`$.
Otherwise reduce the integer empty-pin tables modulo $`p`$ and use
the field bound. Since $`d\le e`$ and $`p^e\le n`$,

```math
d(p-1)\le ep\le e\,2^{1-e/s} n^{1/s}=O(n^{1/s}).
```

This proves the upper bounds, uniformly in the prime.

For the lower bounds use the [small templates](small-templates.md).
They have stable integer families through width $`p`$ and orders
at most $`C p^s`$ with an absolute constant $`C`$. The additional sorts
in the binary encoding belong to our class. They are closed subsets
of products over one prime, so the [row structure](#row-structure)
gives the required operations after choosing affine coordinates on
the top and a bottom origin in each fiber. Padding by singleton sorts
preserves the lower bound because every variable has a unary sort
restriction. Choosing odd primes within a constant factor of
$`(n/C)^{1/s}`$ from below proves the lower bound in $`n`$.
For the $`r`$ term, one equation of arity $`r`$ over the two-element field
with all variables pinned inconsistently is invisible to the test at
width $`r-1`$ except for the consistent pins.

Here is an elementary prime estimate to make the parameter choice
explicit. Write $`\theta(m)=\sum_{p\le m}\log p`$. The primes in
$`(a,2a]`$ divide $`\binom{2a}a`$, so summing on dyadic intervals up
to the next power of two gives $`\theta(m)\le4m\log 2`$.
Each prime power in the valuation formula for $`\binom{2a}a`$
contributes at most one to the corresponding valuation. Terms beyond
the first powers contribute at most $`\sqrt{2a}\log(2a)`$ in total to
the logarithm. Thus

```math
\theta(2a)\ge 2a\log 2-\log(2a+1)-\sqrt{2a}\log(2a)
             >\theta(\lfloor a/4\rfloor)
```

for large $`a`$, using $`\binom{2a}a\ge 4^a/(2a+1)`$. Take
$`a=\lfloor(n/C)^{1/s}/2\rfloor`$. $`\square`$

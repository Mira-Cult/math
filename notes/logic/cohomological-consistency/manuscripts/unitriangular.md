# Straightening two subgroups of a unitriangular group

We give a linear width bound for the prime-field part of
[Taylor-template question](../README.md#model). The layer method of
[Goel, §2.3](../references.md#goel) motivates working with polynomial
coordinates. Here we express the instance as an intersection of two
cosets and simultaneously make the two subgroups linear by a polynomial
change of coordinates. A single polynomial separates disjoint cosets.

## Statement

Consider a finite set of variables, partitioned into blocks. Each variable
$`x`$ takes values in a finite $`p`$-group $`G_x`$, for a common prime $`p`$.
Assume $`G_x`$ is a section of the symmetric group $`S_n`$ for $`n\ge1`$, i.e.,
a quotient of a subgroup. Each constraint on variables $`C`$ is a coset of a
subgroup of $`\prod_{x\in C}G_x`$. Suppose each such $`C`$ meets at most $`r`$
blocks, $`r\ge1`$. The number of variables in a block is unrestricted.

Contexts at width $`k`$ are **all subsets** of variables meeting at most $`k`$
blocks. Tables on contexts are compatible if summing over the fibers of
restriction gives the smaller table. Local legality means satisfying all
constraints whose scopes are contained in the context.

**Proposition.** Put $`L=0`$ for $`n<p`$, and otherwise take $`L`$ to be the
largest power of $`p`$ at most $`n/p`$, allowing $`p^0`$. Write

```math
P_p(n,r)=r+\max(0,L-1).
```


* Compatible $`\mathbb F_p`$-tables of mass one on locally legal tuples at
  width $`P_p(n,r)`$ imply a solution.
* Suppose there is a solution. For $`d\ge1`$, compatible $`\mathbb F_p`$-tables
  of arbitrary common mass on locally legal tuples at width
  $`\max\{d,r+L+d(n-1)L-2\}`$ have the same marginals through $`d`$
  **individual variables** as some $`\mathbb F_p`$-table on solutions.

The first assertion uses just one system of tables. If $`L=0`$, all $`G_x`$
are trivial and both statements follow immediately. We prove the case
$`L\ge1`$.

## A truncated permutation representation

Write $`n=\sum_t b_t p^t`$ in base $`p`$. On a set of size $`p^t`$, identified
with $`\mathbb F_p^t`$, take the group of permutations

```math
u_a\longmapsto u_a+f_a(u_0,\ldots,u_{a-1}),\qquad 0\le a\lt t ,
```

where the $`f_a`$ are arbitrary functions. This triangular form is preserved
under composition and inversion. Its order is
$`p^{1+p+\cdots+p^{t-1}}`$, interpreted as $`1`$ at $`t=0`$. Take $`b_t`$ disjoint
copies for each $`t`$. The exponent of $`p`$ in their product order is
$`\sum_t b_t(p^t-1)/(p-1)=\sum_{i\ge1}\lfloor n/p^i\rfloor=v_p(n!)`$,
so the product is a Sylow subgroup of $`S_n`$.

Use its representation on functions by pullback along inverse permutations.
In each copy order the reduced monomials $`\prod_a u_a^{e_a}`$, $`0\le e_a<p`$,
by increasing weight $`\sum_a p^a e_a`$. These are a basis with consecutive
weights $`0,\ldots,p^t-1`$. Replacing $`u_a`$ by a function of earlier variables
uses weight at most $`p^a-1`$. Reduction using $`u_a^p=u_a`$ never increases
weight. Hence in the concatenated bases the matrices are upper unitriangular.
Truncating after superdiagonal $`L`$ remains faithful. Any nonidentity
element changes some $`u_a`$, and the change has a nonzero coefficient on
a basis element of smaller weight in the same copy. The distance between
the two indices is at most $`p^a\le L`$.

If $`G_x=Q/N`$ for $`Q\le S_n`$, a Sylow $`p`$-subgroup of $`Q`$ maps onto $`G_x`$,
since its image has index prime to $`p`$. Conjugating inside $`S_n`$, we thus
have surjections $`P_x\to G_x`$ with $`P_x`$ in the represented Sylow subgroup.
Let $`U`$ be the group of all upper unitriangular matrices over $`\mathbb F_p`$
truncated after superdiagonal $`L`$. Take each new variable in $`U`$, impose
$`P_x`$ as a unary constraint, and pull the old constraints back inside the
products of the $`P_x`$. These are still cosets. Tables lift by arbitrary
coordinatewise set sections, preserving compatibility and local legality.
Solutions project back to the old instance.

## Polynomial coordinates

Layer $`a`$ consists of the entries on superdiagonal $`a`$, called digits of
weight $`a`$. The product rule

```math
(uv)_{i,i+a}=u_{i,i+a}+v_{i,i+a}
 +\sum_{c=1}^{a-1}u_{i,i+c}v_{i+c,i+a}
```

explains the truncations through layers $`j\le L`$. In the group truncated
at $`j`$, layer $`j`$ is a central vector group. We work with polynomial
functions on digits, reducing exponents to at most $`p-1`$ when needed.

## Simultaneous polynomial coordinates

Fix $`1\le j\le L`$, a product $`P`$ of copies of the group of upper
unitriangular matrices over $`\mathbb F_p`$ truncated after layer $`j`$, and
subgroups $`H,K\le P`$. Write $`P_{\ge a}`$ for elements trivial below layer
$`a`$ (that is, in layers $`1,\dots,a-1`$), and $`V_a`$ for the layer-$`a`$ vector
space. Write $`H_a,K_a\le V_a`$ for the images of $`H\cap P_{\ge a}`$ and
$`K\cap P_{\ge a}`$ there.

For $`a\le b\le j`$ let $`E_{a,b}`$ be the vector space of layer-$`a`$ vectors
of pairs $`h\in H\cap P_{\ge a}, k\in K\cap P_{\ge a}`$ that agree through
layer $`b`$. Indeed such pairs form a subgroup and their common leading
vector is additive. For every $`a`$ we have a decreasing flag

```math
H_a\cap K_a=E_{a,a}\supseteq E_{a,a+1}\supseteq\cdots\supseteq E_{a,j}.
```

Choose a basis compatible with this flag by extending from right to left.
For each basis vector $`v`$ choose representative pairs $`(h_v,k_v)`$ matching
through the largest $`b`$ with $`v\in E_{a,b}`$. If $`b=j`$ then $`h_v=k_v`$.
Otherwise put $`d_v=b+1`$ and define its difference $`w_v`$ as the
layer-$`d_v`$ vector of $`k_v-h_v`$. Also extend the common basis separately
to bases of $`H_a`$ and $`K_a`$, lifting each new vector to a representative
in the corresponding subgroup trivial below $`a`$.

For each layer $`d`$, the $`w_v`$ with $`d_v=d`$ are linearly independent modulo
$`H_d+K_d`$. If a nontrivial linear combination belonged to $`H_d+K_d`$,
take the ordered products of the corresponding $`h_v`$, and separately of
the $`k_v`$ in the same order, with exponents the coefficients in
$`\{0,\dots,p-1\}`$. They agree below $`d`$ and the difference at $`d`$ is the
claimed combination, since products add differences first appearing at
$`d`$. Correct the two products by elements of $`H\cap P_{\ge d}`$ and
$`K\cap P_{\ge d}`$, respectively, so they agree through $`d`$. Let $`a<d`$
be the smallest layer of a participating basis vector. Their common
layer-$`a`$ vector is a nontrivial combination of basis vectors added
when extending $`E_{a,d}`$ to $`E_{a,d-1}`$. It therefore does not belong
to $`E_{a,d}`$, contradicting the corrected pair.

Thus in each layer we have independent directions from the two ordinary
bases (count their common part once) and from these differences. Complete
to a basis by adding arbitrary extra directions. Give each direction a
scalar parameter of weight its layer. For an ordinary direction with
representative $`h`$ and parameter $`\theta`$, use the factor $`h^\theta`$.
This includes each $`h_v=k_v`$, and for extra directions use arbitrary
representatives in the ambient group trivial below their layer. For a
paired direction at $`a`$ with $`d=d_v\le j`$, use one matrix
factor

```math
B_v(\theta,t)=h_v^\theta
       + t\,\frac{k_v^\theta-h_v^\theta}{\theta},
```

in place of both its ordinary factor and the factor for $`w_v`$. Here
$`\theta,t`$ have weights $`a,d`$ respectively, and division denotes formal
polynomial division in $`\mathbb F_p[\theta]`$, component by component in
the truncated matrix algebra. Namely use

```math
h^\theta=I+\sum_{s=1}^{p-1}\binom{\theta}{s}(h-I)^s.
```

All nonconstant terms are divisible by $`\theta`$. As $`h_v-I,k_v-I`$
are zero below layer $`a`$ and $`k_v-h_v`$ is zero below $`d`$, telescoping
shows $`(k_v-I)^s-(h_v-I)^s`$ zero below layer $`d+(s-1)a`$. Thus each
layer-$`c`$ entry of $`B_v`$ has weighted degree at most $`c`$. Its $`t`$ term
first appears at layer $`d`$, with coefficient $`w_v`$, and its $`\theta`$
term first appears at layer $`a`$, with coefficient $`v`$. Every value is
unitriangular. Importantly,

```math
B_v(\theta,0)=h_v^\theta,\qquad B_v(\theta,\theta)=k_v^\theta
```

even for $`\theta=0`$.

Form the ordered product of all these factors in any fixed order. Its
layer-$`c`$ output is the linear combination of the chosen basis of $`V_c`$
with its weight-$`c`$ parameters, plus a polynomial in lower-weight
parameters of weight at most $`c`$. It follows that the product is bijective
and inverse parameters are polynomials in raw digits of weight at most
their respective layers. In these coordinates $`H`$ is given by setting to
zero all extra parameters, all $`K`$-only ordinary parameters, and all $`t`$.
Similarly $`K`$ sets to zero all extra parameters and all $`H`$-only ordinary
parameters, and imposes $`t=\theta`$ on each paired factor. Indeed the
specified sets map into the respective subgroups, and have the right
cardinalities by the layer basis counts. In particular both subgroups
are linear in these coordinates.

## Two disjoint cosets

Suppose $`H,yK`$ are disjoint and $`j`$ is the first layer where this
occurs, working throughout after truncation there. Choose $`h_0\in H`$ and
$`k_0\in K`$ with $`h_0,y k_0`$ agreeing below $`j`$. Replacing the coset by
$`h_0^{-1}yK=zK`$, where $`z=h_0^{-1}y k_0`$, leaves disjointness unchanged.
The element $`z`$ is central, supported only at $`j`$. Its layer vector is
independent of $`H_j+K_j`$ and the differences $`w_v`$ at $`j`$: every vector
in that sum is realized as the layer-$`j`$ vector of $`h^{-1}k`$ for $`h\in H,k\in K`$ agreeing below $`j`$, by taking ordered products as before.
If $`z=h^{-1}k`$ then $`h^{-1}=zk^{-1}`$, contrary to disjointness.

Choose $`z`$ as an extra basis direction at $`j`$. Its inverse parameter
$`F`$ of weight at most $`j`$ is zero on $`H`$ and on $`K`$. Translation by
$`z`$ adds one to it because all earlier layers stay unchanged. Thus
$`F(h_0^{-1}x)`$ distinguishes the original $`H`$ and $`yK`$, taking values
zero and one respectively. This is still a polynomial of weight at most
$`j`$ by the multiplication rule.

## From local tables to separation

The simultaneous coordinates also provide a polynomial retraction onto
any one coset without increasing weights. Translate it to a subgroup
$`H`$, use the construction with $`K=H`$, set the extra parameters to zero
and undo the coordinate change and translation. Here and below a map
preserves weight bounds if each digit of layer $`a`$ has polynomial weight
at most $`a`$ after substitution.

Let $`I_m`$ be the linear span, in functions on all assignments in $`U`$, of
functions depending on a context of at most $`m`$ blocks and vanishing on
its locally legal tuples. The context here may exceed the set of variables
actually used by the function. Multiplication by a polynomial of weight at
most $`d`$ sends $`I_m`$ into $`I_{m+d}`$, since each monomial touches at most
$`d`$ additional blocks.

Compatible tables define a linear functional on the span of functions
depending on at most the available width in blocks. To see this, expand
each summand in the unique reduced polynomial basis in all digits. Each
monomial has a well-defined pairing by marginal compatibility on its own
variables. Consequently sums of the pairings depend only on the sum of
the functions. This functional vanishes on $`I_m`$ within the available
width and sends $`1`$ to the common mass.

After the reduction to $`U`$, each variable has at least its unary
subgroup constraint. Make one copy of the variable for
every constraint in which it occurs. The product $`P`$ on these copies
has a subgroup $`H`$ equating copies of the same variable and a coset
$`yK=\prod_C y_C K_C`$ for the independent constraint scopes. Original
assignments embed as $`H`$ by duplication, and solutions correspond to
$`H\cap yK`$. If there is no solution apply the
[disjoint coset argument](#two-disjoint-cosets) at the first failing
layer and pull its separator back to the untruncated product.

A polynomial $`G`$ of weight at most $`m\ge1`$ on $`P`$ vanishing on $`yK`$
becomes an element of $`I_{r+m-1}`$ under duplication. For each constraint
take a weight-preserving polynomial retraction $`R_C`$ onto $`y_C K_C`$ as
above. Substitute all raw digits by the corresponding entries of
$`R_C`$, doing this simultaneously for all constraints. The resulting function
is zero identically. Telescope this substitution, monomial by monomial
and occurrence by occurrence, without substituting within any newly
introduced factor. Each change is a raw digit of weight $`a`$ minus its
retracted value, times a polynomial of weight at most $`m-a`$. On
duplication the difference depends on the constraint scope and vanishes
on legal assignments there, and the multiplier adds at most $`m-a`$
blocks after expanding into monomials. This proves the assertion.

In particular the separator minus one pulls back to $`-1`$ on $`H`$ and
vanishes on $`yK`$. Thus $`1\in I_{r+j-1}`$, impossible with compatible
mass-one tables at width $`r+L-1`$. This proves the decision bound.

## Moment extension

Assume $`H\cap yK`$ nonempty. Left-translate by a solution to reduce to
$`H,K`$ without increasing weighted degrees. Consider a polynomial $`G`$
of weight at most $`D\ge1`$ vanishing on $`H\cap K`$. In simultaneous
coordinates its weight is still at most $`D`$. The intersection sets all
parameters to zero except those for $`h_v=k_v`$, which are free. Setting
these forbidden parameters to zero in each monomial therefore gives
the zero function. Each discarded monomial contains at least one
forbidden variable. A forbidden parameter vanishes on either $`H`$ or $`K`$,
except possibly a paired $`\theta`$. For that parameter use
$`\theta=t+(\theta-t)`$, with $`t`$ vanishing on $`H`$, $`\theta-t`$ on $`K`$.
Thus $`G`$ is a sum of polynomials vanishing on $`H`$ or on $`K`$ with
weights at most $`D+L-1`$. Invert the simultaneous coordinates and undo
the translation, retaining these bounds. By the previous paragraph
the pullback lies in $`I_{r+D+L-2}`$.

Each $`P_x`$ in the permutation representation has
$`e_x=\log_p |P_x|\le v_p(n!)\le(n-1)/(p-1)`$ free scalar parameters of
weight at most $`L`$, by the coordinates for one subgroup. Any function on
$`G_x`$ pulled back to $`P_x`$ extends to a polynomial of weight at most
$`(p-1)e_x L`$ on $`U`$, by reduced interpolation in these parameters and
the inverse coordinate formulas. Joint functions on $`d`$ variables use
weight at most $`D=d(n-1)L`$.

Take a sum of such joint functions vanishing on all original solutions.
Use one incidence per variable to read their polynomial extensions.
The sum vanishes on $`H\cap yK`$, so the preceding argument puts its
pullback under duplication in $`I_{r+D+L-2}`$. Its pairing with the lifted
tables is zero and equals the original sum of pairings. Thus the local
pairings define a linear functional on the span of these tests restricted
to solutions. Extend it to all functions on solutions by extending a basis.
Evaluating on point indicators gives the required global table. $`\square`$

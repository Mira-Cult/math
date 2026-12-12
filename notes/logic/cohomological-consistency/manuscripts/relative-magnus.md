# Removing an abelian quotient from the Magnus bound

Fix a prime $`p`$ and integers $`a,D\ge1`$. Put $`q=p^a`$. We allow different
finite $`p`$-groups $`G_x`$. Suppose each has a normal subgroup $`N_x`$
with abelian quotient of exponent dividing $`q`$, and each $`N_x`$
is a section of a group of upper unitriangular matrices over
$`k=\mathbb F_p`$ truncated after superdiagonal $`D`$.
Sections of products with this property are allowed too.
Use arbitrary subgroup cosets as constraints. A row meets at
most $`r`$ blocks of variables, and we count width in blocks.

**Theorem.** Compatible integral tables of mass one on locally
legal tuples through width $`a(r+10pD)`$ suffice for a solution.

Only the empty pin is needed in this assertion. In a stable
family one may prescribe a surviving tuple on one block at an extra
cost of one block by slicing.

For the [Taylor application](relative-taylor.md) take $`a=2`$.
The proof builds walks on the free abelian quotients and matches
the Magnus coefficients of their edge words through degree $`D`$.
We need two filtrations, by the cost of observing labels and by
the length of edge words. This is why it is useful to work with
a formal ring of states.

## Label tests

Group each block into one variable with its product group,
pulling rows back to its blocks as in [the block argument](block-magnus.md). Assume
no offending nullary relation, and use only nonempty scopes.
Each variable is one vertex with its group as alphabet, and each
row is another with its coset as alphabet. The arrows from a row
to its variables are block projections. Alphabets are nonempty
by local legality and the mass hypothesis.

Write $`\Omega`$ for the unrestricted product of the variable groups.
Use the given tables as a functional $`\mu`$ on sums of functions
of at most the available width in variables. We may extend it to
an integer measure on $`\Omega`$ using the tensor basis of constants
and nondefault point indicators. For any set of variables up to
the width this extension has the given marginal by construction.

For $`1\le t\le D`$ take all $`k`$-functions of cost at most $`t`$,
meaning sums of functions of at most $`t`$ variables. Quotient by
the subspace of functions with zero pairing modulo $`p`$ against
every compatible system of $`p`$-adic integer tables of arbitrary
common mass supported on locally legal tuples through width $`r+t`$.
Call the result $`A_t`$. The pairing uses any integral lifts of the
summands. It is unambiguous by the tensor basis argument over $`k`$.
Use $`A_0=k`$ for constants. There are transition maps $`A_t\to A_{t+1}`$
and products $`A_s\otimes A_t\to A_{s+t}`$ in range.
Indeed a further tester of cost $`s`$ may be treated one summand
at a time by conditioning on at most $`s`$ variables. After fixing
a test and retaining these variables in each joint table before
marginalization, what remains is a compatible system with the
corresponding available width, of arbitrary mass. These products
are commutative, associative and compatible with transitions.
Also $`a^p`$ is the image of $`a`$ at level $`pt`$, whenever in range.

For a vertex $`v`$ let $`A_t(v)`$ be the span over $`k`$ of functions
on its alphabet of at most $`t`$ individual readings, meaning
block projections at a row and the identity at a variable.
Include all products in the sense of the preceding cost definition.
These spaces have inclusion transitions, and there are maps
$`A_t(v)\to A_t`$ preserving transitions and products, by reading
each summand on its original variables. To verify well-definedness
for a row, a relation among the readings on the legal row
integrates to zero by using that whole row at cost at most $`r`$.
The maps commute with pullback by every arrow.

## Formal states and edges

Write $`U_t=A_t^*`$ and take the commutative algebra

```math
R_t=\operatorname{Sym}_k(U_t)/(u^q:u\in U_t),
```

writing $`X_u`$ for the linear element for $`u\in U_t`$.
In any basis the monomials with every exponent below $`q`$ form a
basis, by Frobenius. Its augmentation ideal is spanned by
nonconstant monomials. Use the following conventions also for
each vertex filtration separately. All transitions on dual
objects go from higher to lower cost.

The duals of products on $`A`$ give maps
$`\Delta:U_{s+t}\to U_s\otimes U_t`$. We denote the transition
images of $`u`$ by $`u_s,u_t`$. Define the algebra map
$`R_{s+t}\to R_s\otimes R_t`$ on the linear generators by

```math
X_u\ \longmapsto\
 X_{u_s}\otimes 1+1\otimes X_{u_t}
                   +\sum X_{u'}\otimes X_{u''},
                  \qquad \Delta u=\sum u'\otimes u''.
```

This respects $`q`$th powers by Frobenius. The map is symmetric
and coassociative. On more than two outputs the formula simply
sums over every nonempty set of outputs, using the dual of the
corresponding product with transitions, and ones elsewhere.

Use $`B_t=R_t^*`$ for state tests and $`E_t=B_t\otimes A_t`$ for
edge tests. The preceding maps define their products, using also
the label product for edges. We use only positive costs for these
two systems and allow a constant at any positive cost. In each
case $`b^p`$ is the image of $`b`$ at cost $`pt`$ in range. To see
this for states evaluate on any product of linear elements of
$`R_{pt}`$. In a basis of $`U_t`$ expand the iterated map on each
linear element. Rotate the $`p`$ tensor factors simultaneously.
Unless every linear element contributes the same basis element
in all slots, the orbit gives zero by symmetry. For each linear
element the surviving sum of diagonal coefficients is its
transition to $`U_t`$ in that basis, by $`a^p=a`$ with transitions
on labels. This proves the assertion since the field is $`k`$.

There are two maps $`b\mapsto b_-,b_+`$ from states to edges, for
the tail and head. On a dual element $`P\otimes u\in R_t\otimes U_t`$
the maps to $`R_t`$ are

```math
P\otimes u\longmapsto u(1)P,\qquad
       P\otimes u\longmapsto P\big(u(1)+X_u\big)
```

respectively. Both preserve the products on tests. For the second
this follows from the displayed coproduct formula and taking a
constant as one factor of a label product. All constructions commute
with transitions. Write $`\partial b=b_+-b_-`$. Its kernel consists
of just the constants by surjectivity of multiplication
$`P\otimes u\mapsto P X_u`$ onto the augmentation ideal.
The constant state test is augmentation, with tail and head both
the constant edge test.

For the full filtration at a single vertex with alphabet $`S`$, the
algebra is the group algebra of $`C_q^S`$, by sending
$`X_{\delta_i}`$ to $`u_i-1`$ for the standard generators $`u_i`$.
Indeed the group algebra is generated this way and dimensions agree.
Its state tests are all functions on this group and its edges
are all pairs $`(v,i)`$ going from $`v`$ to $`v u_i`$.
This identification gives the usual pointwise products, tails
and heads by the formulas above. A vertex filtration $`A_t(v)`$
sits inside this full one with injective maps on state and edge
tests, since an inclusion of label spaces dualizes to a surjection
and the algebras are generated by their linear parts.

## Compatible complements

We may split $`E_t=\partial B_t\oplus C_t`$ with the transitions
preserving the summands. Moreover both summands have bases
carried by each transition to distinct basis vectors or zero,
allowing several zero images. Indeed choose such bases for the
chain of spaces $`U_D\to\cdots\to U_1`$. For completeness, build
them starting at $`U_D`$ adapted to the nested kernels of all
composites to the right. At each new space the surviving images
are independent and adapted to its kernel flag by intersection.
Extend them to an adapted basis and continue. Give all persistent
basis vectors distinct indices retained on transition.
Use monomials in these bases on the state side. A natural section
of the dual differential on the augmentation ideal removes
one occurrence of the least index in a monomial, placing that
index in the $`U_t`$ factor. This commutes with transition even
when a factor dies. A basis of the kernel of multiplication
is obtained by subtracting this section from each nonselected
monomial tensor, using zero section for a truncated product.
The resulting bases are again carried to basis vectors or zero.
Dualizing gives the claim.

At an individual vertex all the bases can be chosen inside
the full test spaces, with a single complement there restricting
to these complements. Use an adapted basis of the full label dual
for its quotient flag. In this case the maps on tests are inclusions.

## The two endpoints

Take the initial functional on $`B_t`$ to be evaluation on
$`1\in R_t`$. We construct a terminal functional by an element
$`Z_t\in R_t`$ of augmentation one. Choose a basis $`a_i`$ of $`A_t`$
and any lifts $`f_i`$ to integral sums of functions on at most
$`t`$ variables. Write $`X_i`$ for the linear variables of the dual basis.
Put

```math
Z_t=\prod_{\omega\in\Omega}
              (1+\sum_i f_i(\omega)X_i)^{\mu(\omega)}
                      \pmod {p,\ X_i^q}.
```

Negative powers use the geometric expansion at one.

We claim independence of the lifts. It suffices to show that
a term $`\ell(\omega)Y`$ added inside the parentheses has no effect
if $`\ell`$ is of cost at most $`t`$ and represents zero in $`A_t`$,
with $`Y`$ a new variable, $`Y^q=0`$. We may replace each $`f_i`$
by a sum of individual indicator functions with separate formal
variables. Indeed afterwards substitute arbitrary linear combinations
for the variables over $`k`$, permitted by Frobenius. Use the letter
$`f_i`$ now for an individual indicator.

Work before reduction modulo $`p`$, truncating the variables at
exponent $`q`$. In the formal logarithm of the ratio of the two
products the coefficient at $`Y^b\prod_i X_i^{a_i}`$, with $`b>0`$
and $`n=b+\sum_i a_i`$, is

```math
(-1)^{n-1}\frac{(n-1)!}{b!\prod_i a_i!}
                      \mu\Big(\ell^b\prod_{a_i>0}f_i\Big).
```

Consider just the terms where the factorial quotient has
nonpositive valuation $`-m`$. Writing it as an ordinary multinomial
divided by any one positive exponent shows that all positive
exponents are divisible by $`p^m`$, so $`m<a`$ and $`b\ge p^m\ge m+1`$.
The number $`l`$ of positive exponents satisfies $`l<8ap`$. Indeed
using base-$`p`$ digit sums in Legendre's formula gives

```math
l\le1+s_p(n-1)\le1+(p-1)(a+1+\log_p l)
```

since $`n<p^a l`$. The last quantity is strictly below $`l`$ for
$`l\ge8ap`$ by substitution at $`8ap`$ and differentiation, using
$`\log_p(8ap)\le4+\log_2 a`$.

The expectation in this formula is divisible by $`p^{m+1}`$
within that support bound. Here are the precision details. On the free $`p`$-adic module of compatible
legal tables through width $`r+t`$, the form for $`\ell`$ is divisible
by $`p`$ by definition. The module is a direct summand of the
ambient free module of tables since it is the kernel of homogeneous
linear equations with torsion-free target. Divide the pairing by
$`p`$ and extend the quotient to the ambient module. Thus one
factor $`\ell`$ is replaceable in expectations by $`p`$ times a sum
of observations of cost at most $`r+t`$, also with further testers
when they fit, by conditioning. Apply this $`m+1`$ times, leaving
the remaining power of $`\ell`$ represented modulo $`p^a`$ by a
polynomial of degree below $`ap`$ in $`\ell`$. Such a representative
exists for any nonnegative power by reducing the polynomial modulo
$`\prod_{j=0}^{p-1}(X-j)^a`$, whose value is always divisible by $`p^a`$.
Use this polynomial from the outset in the expectation modulo
$`p^a`$. The width expenditure is at most
$`a(r+t)+(ap-1)t+8apt\le a(r+10pD)`$.
This proves the assertions on the expectation.
Every coefficient of the logarithm is therefore divisible by $`p`$.
Exponentiating gives the desired equality modulo $`p`$, since
$`v_p(j!)<j`$ for $`j>0`$.

The formula for $`Z_t`$ consequently works for any expression
for the $`A_t`$-valued linear polynomial $`\sum_i a_i X_i`$, including
after linear substitutions into a larger set of truncated variables.
Indeed any two lift lists differ by null forms and may be changed
one coefficient at a time. In particular the formula commutes with
transitions to lower cost and change of basis. More generally one
may substitute polynomials with zero constant term for the variables,
since they too have $`q`$th power zero. The terminal functionals are
multiplicative on products of state tests. Equivalently the state
coproduct sends $`Z_{s+t}`$ to $`Z_s\otimes Z_t`$. Under the coproduct
the linear polynomial becomes the sum of the two lower linear
polynomials and their product, by duality of the label multiplication.
One may therefore use the actual sums and products of the lower
lifts in the formula, representing the terms initially with distinct
variables before substitution. The parenthesis factors, proving
the identity.

At a vertex take the actual terminal state

```math
\prod_{i\in S} u_i^{\mu_v(i)}
```

with $`\mu_v`$ the given table on that vertex or row. This agrees on
all its filtered tests with $`Z_t`$ after mapping the tests to the
global spaces. Indeed take a basis of $`A_t(v)`$ from individual
reading indicators. Each basis element has cost at most $`t`$ when
read on $`\Omega`$, and all are read on the same row of size at most
$`r`$. Hence the product formula reduces to evaluation on the row
marginal. This is exactly the projection of the displayed group
element to the algebra for $`A_t(v)`$ by the group-ring description.

The initial and terminal functionals will be denoted by
$`\epsilon_0,\epsilon_1`$. We also require a length-one functional
on $`E_t`$ satisfying

```math
F_1(\partial b)=\epsilon_1(b)-\epsilon_0(b).
```

Use the section of multiplication above on $`Z_t-1`$.
It gives a tensor in $`R_t\otimes U_t`$ with precisely this property,
commuting with transitions.

## Path identities

A list of edge tests has cost the sum of their positive costs.
We construct multilinear forms $`F_j`$ on lists of length $`j`$ of
cost at most $`D`$, agreeing under changes of costs by the transition
maps whenever both costs fit. Set $`F_0=1`$. The required laws are
as follows.

* Values multiply by quasi-shuffling the lists. Interleave them
  preserving both orders, also allowing two letters from the two
  inputs to merge to their product in one slot. Add all such
  values with their multiplicities.
* When a slot is $`\partial b`$, delete that slot and take the
  value with its right neighbor multiplied by $`b_-`$ minus
  the value with its left neighbor multiplied by $`b_+`$.
  With no right neighbor use $`\epsilon_1(b)`$ multiplying the
  value and with no left neighbor use $`\epsilon_0(b)`$.

All products and deletions above respect the cost budget.
These are the identities for coefficients of Magnus expansions
of edge words of paths with the two given endpoints. The first
is the group-like identity of [the class argument](nilpotent.md#words-and-ordinary-shuffles). For a positive path
the second is a telescoping sum of changes in $`b`$ between two
chosen adjacent letters. In general both identities hold by the
following direct argument. Use noncommuting variables $`X_e`$ for
the oriented edges, with positive letter $`1+X_e`$ and inverse
$`(1+X_e)^{-1}`$. The second identity is preserved on concatenating
paths, by splitting the list at every cut. At the two cuts adjacent
to the differentiated slot the intermediate endpoint terms cancel.
On a single reversed edge $`e`$ the coefficients on a list of length
$`j`$ are $`(-1)^j`$ times evaluation of the product of the tests at
$`e`$. The tail and head at its neighbors in the deletion law
contribute the reversed difference, as do the swapped endpoints.
Thus the signs agree.

### Extension in the number of slots

Assume all lower lengths constructed, starting at the specified
$`F_1`$. Use the deletion law to define every value with a differential
slot at the new length. This depends only on $`\partial b`$, since
a constant contributes zero. The definition agrees at two such
slots. For nonadjacent slots the deletions commute, including
when they multiply the same test. For adjacent slots the difference
uses

```math
\partial(bc)=b_-\partial c+c_+\partial b.
```

In detail, deleting $`b`$ first contributes $`b_-\partial c`$
at the pair and a subtraction on the left, while deleting
$`c`$ first contributes $`-c_+\partial b`$ at the pair and an
addition on the right. The difference of those pair terms
is the deletion of $`bc`$, cancelling the terms outside the pair
after the other deletions. At endpoints this uses multiplicativity
of the endpoint maps. Thus the values are well defined by
multilinearity and the complements, and agree under transitions.

The shuffle law already follows for two lists containing a
differential in at least one input. Fix the interleaving with
mergers after omitting that differential. Between the two
neighbors from its own list is a run of letters from the other
list alone, possibly empty. Insert the differential separately
in each gap of this run or merge it with any one letter of the
run. The deletions in the gaps and the mergers cancel at every
interior letter since $`\partial b=b_+-b_-`$. The terms at the
ends are just the deletion in the original list, including a
possible multiplication on an already merged neighbor. Summing
now uses the lower shuffle identity.

It remains to prescribe values at length $`j`$ on the complements.
For each fixed multiset of complement basis letters charge their
least costs. A letter present only through some last cost cannot
have a nonzero value on a list if taking it to its first zero
cost would still fit the total budget. In this case set the whole
multiset to zero. All the prescribed shuffle sums on it are
zero, because at the higher cost the product of the two shorter
values has a zero argument, as do the proper mergers of the
shuffle, and the lower values respect transitions.

For any other multiset the desired value on an ordinary shuffle
of two nonempty lists is the product of their lower values minus
the known values on all the terms with mergers. These prescriptions
are bilinear, symmetric and satisfy the associativity relations
for ordinary shuffles. Indeed in a triple product evaluate the
lower shuffles with mergers, then expand the last product into
ordinary shuffles and proper mergers. The two associations of
the full quasi-shuffle give the same lower terms after subtracting
their common ordinary part. Associativity of quasi-shuffling follows
by grouping letters from distinct lists while preserving strict
order on each input.

For clarity, over $`k`$ the ordinary shuffle algebra on the basis
letters is a commutative polynomial algebra truncated at the $`p`$th
power of each generator. By the integral Lie basis calculation of
[the class argument](nilpotent.md#words-and-ordinary-shuffles), its basis $`z_a`$ has products

```math
z_a\mathbin{\mathrm{sh}}z_b
                   =\prod_i\binom{a_i+b_i}{a_i}z_{a+b}.
```

Take $`z_{p^h e_i}`$ as generators, for $`h\ge0`$. By Lucas's formula
the products with powers below $`p`$ give all basis elements up to
units, while the $`p`$th powers are zero. All these generators are
homogeneous in the letter counts.

In a prescribed multiset, bilinearity, symmetry and associativity
therefore suffice for the shuffle prescription to be well defined
provided it is zero also on the product of $`p`$ copies of each
one generator. Indeed write both inputs as products of generators.
All ways of splitting the same formal product into two nonempty
parts give the same prescription by reassociation and swaps, even
when one part is zero. If an exponent reaches $`p`$ and there are
other factors besides those $`p`$, split off those $`p`$ as one part
to get zero. This leaves precisely the stated checks. All steps
in a fixed multiset have the same cost.

For such a check first use a single word $`u`$. Expand the product
of its $`p`$ values using lower shuffles and the prescription at
the last step. This asks for the value on the ordinary $`p`$-fold
shuffle, which is zero as a formal sum, to be $`F(u)^p`$ minus
the contribution of all proper mergers in the $`p`$-fold quasi-shuffle.
Rotation of the copies kills every orbit of size $`p`$. The sole
fixed grouping merges corresponding positions across all copies
since it is ordered and no two letters within a copy may merge.
Its value is $`F(u)`$ by the $`p`$th-power rule and transitions.
Thus the prescription is zero. For a linear combination of words
of the same multidegree, multilinearity and symmetry of the
prescription on products again cancel all nonconstant orbits.
This checks each generator.

Extend the resulting linear form on the ordinary shuffle subspace
arbitrarily to the span of all words of this multiset. Repeating
for each multiset and using the complement bases gives the desired
values, compatible under transitions. This finishes the induction.

### Extension at one vertex

For one vertex, the forms restrict along its filtered state and
edge maps to the global spaces. On the full edge alphabet at this
vertex we can extend them through length $`D`$ to satisfy both
laws without cost restrictions, retaining every value already
given. Use the same length induction, including length one with
the same deletion condition, in the full spaces. The full
complement bases are adapted to the increasing filtration, and an
exact basis letter of a given cost is the differential of a state
test of that cost. Hence deletion gives the required filtered
values wherever already prescribed. On complement multisets of
cost at most $`D`$ retain all prescriptions, which obey the laws
there. On any other multiset use the extension just proved with
the full spaces and no cost bound. The ordinary shuffle never
mixes different multisets, and the proper mergers already have
their full values by lower length. This proves the extension.

## Realization by words

At a vertex $`v`$ start with any path in its Cayley graph from
the identity to the prescribed terminal state. Its Magnus expansion
on the edge alphabet gives the path functionals above. Suppose
the expansion is correct through length $`j-1`$ and take its
discrepancy from the desired functionals at length $`j`$. This
tensor kills every ordinary shuffle by the first law since all
proper mergers have lower length. By the deletion law it vanishes
on every list with a differential argument. It is therefore
a primitive tensor on the vector space of cycles in the graph.
Indeed the annihilator of the differentials in the edge module
is exactly the cycle space by the incidence pairing. Extend a
basis of that space to see the tensor assertion.

The cycle space is spanned by the edge counts of loops based at
the identity, by a spanning tree. By the field primitive argument
of [the class argument](nilpotent.md#words-and-ordinary-shuffles) the primitive tensor is the leading term of an
edge word formed by products, commutators and $`p`$th powers of such
loops, with no positive coefficients at lower degrees. In detail,
use loops with counts forming a cycle basis for the linear terms.
Commutators realize Lie brackets at their combined degree, while
$`p`$th powers realize the additional restricted powers of Lie
elements by Frobenius on the single series. These span all
primitive tensors by the same shuffle basis calculation.
Prepend this loop to correct the discrepancy. Continue through
length $`D`$. No endpoint changes.

Reading the generator letter of each traversed edge with the
sign of traversal gives a group word at each vertex. For every
arrow, projecting the walk at the source gives a walk at the
target, with the same endpoint as the chosen target walk,
and with the same edge expansion through degree $`D`$.
Indeed each target vertex is a variable. All its edge tests
cost one and pull back to tests at cost one. Both evaluations
agree by the construction through total cost $`D`$.

For any substitution of letters in the variable group $`G_x`$, the
values of the two words therefore agree. The quotient values in
$`G_x/N_x`$ define a homomorphism from the free abelian state group
at that vertex. Lift each state value to a representative $`t_v`$
with $`t_1=1`$. The label $`g_i`$ of a step gives the kernel element
$`t_v g_i t_{v u_i}^{-1}`$ on its directed edge. The word value
is the ordered product of these elements, inverted at reverse
steps, followed by the terminal representative. The kernel products
agree because the edge expansions agree through degree $`D`$ over
$`k`$. For a truncated unitriangular group substitute the strictly
upper part of each edge matrix for its Magnus variable, so all
higher products vanish. For a section, lift the finitely many
edge elements to the subgroup first, then project.

The total exponent sums of the vertex words agree modulo $`p`$ along
arrows and are one modulo $`p`$ by the terminal states and mass one.
More precisely, edge expansion through degree one gives congruence
modulo $`p`$ and the endpoints give congruence modulo $`q`$.
To use the anchor argument we need normalization modulo a common
exponent of all variable groups. Equality on every substitution
across an arrow implies congruence of the two exponent sums
modulo the exponent of its target variable group by substituting the
same element for all letters. Hence one may raise each vertex
word to an integer power inverse to its own exponent sum modulo
the common group exponent. These powers agree modulo the exponent
of each arrow target, so the word identities persist.

Use the [anchor argument](nilpotent.md#normalizing-the-anchor) at all vertices. For an
alphabet of elements $`g_i`$ of its indicated coset and the normalized
word $`W`$, the map

```math
b\longmapsto b W((b^{-1}g_i)_i)
```

preserves the coset, and iterating through a common nilpotence-class
bound gives a constant map. Its constant is in the coset and
commutes with every arrow by the word identities. These constants
give a solution. $`\square`$

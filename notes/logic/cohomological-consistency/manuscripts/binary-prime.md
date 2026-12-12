# Binary group cosets over a prime field

Fix a prime $`p`$ and take all unary and binary subgroup cosets
of a finite group $`G`$. Use the [full saturated affine
levels](nilpotent.md#from-tables-to-a-functional), with one
vertex per variable and per row occurrence.

**Theorem.** A finite level over $`\mathbb F_p`$ suffices if and
only if every Sylow $`q`$-subgroup of $`G`$ with $`q\ne p`$ is cyclic.
The same criterion holds over every nonzero unital ring of
characteristic a positive power of $`p`$.

Indeed, at such a ring $`R`$ one can map tables additively to
$`\mathbb F_p`$, sending one to one. Take a linear functional
on $`R/pR`$, in which one survives by nilpotence of $`p`$.
Conversely at a noncyclic Sylow $`q`$-subgroup with $`q\ne p`$
the [section obstruction](binary-hall.md#sections-and-necessary-conditions)
applies since $`q`$ is a unit. We prove sufficiency over $`\mathbb F_p`$.

Our proof also yields uniform moment realization on binary cosets.
Only local legality is needed in the input to that assertion.

## Rows and moments

Work over $`\mathbb F_p`$. Variables have their own groups $`G_i`$
of size at most $`n`$, with every Sylow $`q`$ cyclic for $`q\ne p`$.
There may be extra passive variables of arbitrary finite nonempty
domains, occurring in no rows. An allowed row on a set of distinct
active variables is a coset $`K b`$ in their product, with the following
condition for every prime $`q\ne p`$.

* A Sylow $`q`$-subgroup of $`K`$ is determined by its unary and binary
  projections. That is, a tuple satisfying all these projections
  belongs to the Sylow subgroup.

Conjugacy gives the condition for every such Sylow subgroup. This
includes all rows of arity at most two and places no arity bound in
general. Empty rows are inconsistent and need no further treatment.

Write $`A_t`$ for the linear span of functions on all assignments
each reading at most $`t`$ variables, including passive variables.
Thus $`A_u A_v\subseteq A_{u+v}`$. We use a functional $`m`$ on $`A_t`$
with $`m(1)=1`$. Require for each row separately that

```math
m(F)=0\quad\text{for every }F\in A_t
 \text{ vanishing on the assignments satisfying that row}.       \tag{1}
```

For example, compatible signed tables of mass one supported on
locally legal assignments through width $`t+r`$ give such data for
rows of arity at most $`r`$. Use the tensor basis of constants and
nondefault indicators to define the functional from the tables.
For $`F`$ in (1), multiply each summand by the row indicator at no
change in pairing, by legality on the union of the two scopes. The
resulting sum is identically zero.

**Moment assertion.** For each $`n,d\ge1`$ some $`t=t(n,d,p)\ge d`$
suffices in (1) to obtain a signed measure on the actual solutions,
including arbitrary passive labels, realizing $`m`$ on $`A_d`$.

This gives the stated sufficiency. At saturated level $`t+2`$ a
row on two distinct variables has legal variable tables in the
presence of any $`t`$ other labels. Read the two positions from
a duplicate of their row vertex, using the arrows. For a repeated
position use the two arrows on two copies with the other $`t`$
slots retained. The two resulting variable coordinates agree
on the support by duplication, so the diagonal unary restriction
is legal in the presence of those $`t`$ slots. The restriction is a
unary coset if nonempty, and an empty restriction is impossible
by mass one. Ordinary unary rows need just one copy. This suffices
for the multiplication by row indicators proving (1).

See the [local moment criterion](local-moments.md) for arbitrary
coefficient groups and the passage to arbitrary mass in binary
instances.

### Closure facts

Subgroups satisfying the Sylow condition are closed under finite
intersections in the same product. Take a Sylow $`q`$ of the intersection
and extend it to one of each group. The intersection of the latter
subgroups is exactly the original Sylow subgroup, by maximality.
Products on disjoint sets of coordinates also work, so this covers
systems of rows on different scopes. Their common solutions, when
nonempty, form one allowed coset by translation. A subgroup of
$`p`$-power index in a group satisfying the condition inherits it,
since its Sylow $`q`$-subgroups already have full size.

The condition also passes to images under coordinate homomorphisms,
where an input can supply several outputs and any inputs may be
forgotten. Indeed a Sylow $`q`$ maps onto a Sylow $`q`$ of the image.
On that Sylow subgroup the assertion is just elimination on
cyclic $`q`$-groups. Start with its binary and unary projections and
add the individual homomorphism graphs as binary constraints.
Eliminating a variable from such a system again gives a system of
unary and binary subgroup constraints. For fixed other labels the
conditions on the removed label are cosets of subgroups in a single
chain. A common choice exists precisely when each is nonempty
and each pair meets. These requirements are projections of one
or two incident constraints, hence subgroup conditions on at most
two remaining labels. Iterating proves the image assertion.
Affine identifications of cosets with groups are harmless, since
translations and isomorphisms preserve these properties.

Throughout, if new variables are each read at one old variable by
fixed functions, pullback preserves $`A_t`$. A new row that holds
under the readings whenever a particular old row holds therefore
inherits (1) at the same level. One may extend readings arbitrarily
on unused labels.

## Two facts on small group coordinates

We record the degree bounds used in the induction. The term
degree for functions on products of labels means membership in $`A_b`$
at degree $`b`$. On vector spaces we also use ordinary polynomial
degree in scalar coordinates. Substitution of functions in $`A_b`$
into polynomials of degree $`a`$ gives functions in $`A_{ab}`$.

**Products in $`p`$-groups.** In a product of groups each of order
at most $`n`$, let $`P`$ be any $`p`$-subgroup. For a fixed ordered list
$`g_j\in P`$, each label indicator of any one coordinate of
$`\prod_j g_j^{t_j}`$ is a polynomial of degree at most $`n`$
in the digits $`t_j\in\mathbb F_p`$, interpreted as integers from
zero to $`p-1`$. Indeed in the regular permutation representation
of that coordinate the image of $`P`$ is upper unitriangular in
a suitable basis. A nonzero fixed vector exists by orbit counting,
and one continues on the quotient by its span. For a matrix $`1+N`$
use

```math
(1+N)^t=\sum_{a=0}^{p-1}\binom ta N^a .
```

A product of $`n`$ strictly upper triangular factors vanishes.
Change basis back and read an entry of the column at the identity.

Moreover $`P`$ has ordered generators $`g_j`$ giving unique expressions
of this form with every digit in $`A_n`$ on $`P`$, meaning a restriction
of such a function on the ambient product. In all the upper
unitriangular coordinates together, successively require the first
$`k-1`$ superdiagonals to vanish. The $`k`$-th superdiagonal on this
subgroup is additive. Choose a basis of its image and lifts there,
using the generators in increasing $`k`$. Successive extraction gives
the unique digits. For the degree statement assign a matrix entry
on superdiagonal $`k`$ weight $`k`$, and a digit from that step weight
$`k`$. Multiplication and inversion at distance $`k`$ have weighted
degree at most $`k`$, by matrix multiplication and the finite
geometric series. A generator from distance $`j`$ has $`N^a`$ zero
below distance $`ja`$, so its powered entries satisfy the same bounds.
After removing the previous factors on the left, each next digit
is read by a linear form on the next superdiagonal. Induction gives
weighted degree at most $`k`$ for this digit in the original entries.
Each input entry reads one coordinate.

**Lifting a row.** Let $`K\le\prod_i G_i`$ and let
$`\pi_i:G_i\to H_i`$ have $`p`$-group kernels. Put $`J=\pi K`$.
There is a section $`J\to K`$ whose individual output indicators
have degree at most $`n^2+1`$ in the $`J`$ labels. The same holds on
cosets by translation. No Sylow condition is needed here.

First suppose $`J`$ solvable. Then $`K`$ is solvable. Take a Sylow
$`p`$-subgroup $`P`$ and a Hall $`p'`$-subgroup $`T`$ of $`K`$, using
[the elementary Hall argument](group-moments.md#the-coprime-part).
Multiplication gives a bijection $`\pi P\times\pi T\to J`$, also
after projection to each position by coprimality and surjectivity.
Thus the two factors can be read separately at every label.
The lift on $`\pi T`$ is unique even locally, since the kernels are
$`p`$-groups. For $`\pi P`$ use the ordered generators just proved,
choose lifts in $`P`$ and take the same product of powers. The two
degree bounds give $`n^2`$ for this factor. Combining proves the claim.

For the general case adapt the [removal of nonsolvable
factors](group-moments.md#removing-nonsolvable-factors). Take a
nonsolvable quotient $`\alpha:J\to D`$ of smallest possible order.
The last stable derived subgroup $`M`$ of $`D`$ is nontrivial, perfect,
and contained in every nontrivial normal subgroup of $`D`$.
Call a position visible if $`\alpha`$ factors through its projection
in $`J`$. At every other position $`i`$ the kernel of the projection
of $`K`$ to $`G_i`$ maps onto a subgroup containing $`M`$ under $`\alpha\pi`$.
Indeed this holds for the kernel of projection to $`H_i`$, and its
quotient by the former kernel is a $`p`$-group, hence solvable.
The intersection of all the indicated kernels at nonvisible
positions still maps onto a subgroup containing $`M`$, by taking
commutators and using perfection.

Choose a proper subgroup $`R<D`$ with $`D=MR`$. For instance take
the normalizer of a Sylow subgroup of $`M`$ not normal there and
use Sylow conjugacy in $`M`$. Such a Sylow subgroup exists since
$`M`$ is nontrivial perfect. For each left coset $`\lambda`$ of $`R`$
choose $`k_\lambda\in K`$ trivial at the nonvisible positions
and mapping into $`\lambda`$. Given $`y\in J`$, set
$`\lambda=\alpha(y)R`$ and replace $`y`$ by $`\pi(k_\lambda)^{-1}y`$.
At every position both the replacing operation and the lift
factor $`k_\lambda`$ are read from that single label. Apply the
argument recursively to the preimage of $`\alpha^{-1}R`$ in $`K`$.
The output section is the lifted factor times that recursive lift.
To see the uniform degree bound, the entire sequence of reductions
before reaching the solvable case acts coordinatewise, including
the accumulated lift factors. For a fixed coordinate one may
combine the final $`\pi T`$ lift and these outside factors into
the same unary reading, on either side of the lifted $`p`$-factor.
Thus the bound $`n^2+1`$ still holds.

## An affine orbit lemma for the induction

Assume the moment assertion for groups of order less than $`n`$,
at every requested output degree. Use such groups for the active
labels $`y_i`$ below, and allow arbitrary passive labels $`z`$.
Let $`S=U y^0`$ be an allowed coset on all the active labels.
Let $`V`$ be an $`\mathbb F_p[U]`$-module that is a quotient of a
direct sum of modules, each of dimension at most $`n`$ and each
acted on through a single coordinate of $`U`$. The number of
summands is unrestricted.

Suppose $`v:S\to V`$ has scalar coordinates of degree at most $`b`$
on $`S`$, and

```math
v(u y)=\rho(u)v(y)+f(u)                         \tag{2}
```

where $`\rho`$ is the module action and $`f`$ a cocycle, meaning
$`f(ua)=f(u)+\rho(u)f(a)`$. For any desired $`d`$ there exists
$`a=a(n,p,b,d)`$ with the following property. Suppose a signed
measure $`\mu`$ of mass one on $`S`$ with passive labels satisfies

```math
\int v(y) F(y,z)\,d\mu=0\qquad (F\in A_a).       \tag{3}
```

Then its moments through $`A_d`$ can be realized by a signed measure
on

```math
S_0=\{y\in S:v(y)=0\}
```

with passive labels. Moreover $`S_0`$ is an allowed coset.

The coset assertion will be proved at each step. In any case,
once nonempty the inverse image of zero is a coset of the
stabilizer of zero in the affine action (2). On such a restriction
we may continue with the stabilizer acting on the left. All
degrees on restricted sets refer to ambient extensions, so the
degree bound $`b`$ persists for linear projections, including maps
from subspaces by linear extension.

### Corrections on a transitive affine space

If the affine action on $`V`$ is transitive, a Sylow $`p`$-subgroup
$`P`$ of $`U`$ is also transitive. Indeed the stabilizer
has index $`|V|`$, a power of $`p`$, so its intersection with $`P`$
has index exactly $`|V|`$ in $`P`$ by the order bounds. This also
proves the Sylow condition for the stabilizer at all $`q\ne p`$.

We can send each $`w\in V`$ to zero by $`g(w)\in P`$, with $`g(0)=1`$
and with each label indicator of $`g(w)`$ a polynomial in $`w`$
of degree bounded in terms of $`n`$ alone. The same argument works
on any invariant vector subspace on which the restricted affine
action is transitive, provided all products of $`n`$ linear
differences $`\rho(s)-1`$, $`s\in P`$, vanish there. This last
condition holds on the given modules by simultaneous upper
unitriangular form on each summand and passage to the quotient.

Put $`V_0=V`$ and $`V_{j+1}=\sum_{s\in P}(\rho(s)-1)V_j`$, so
$`V_n=0`$. The subgroup of $`P`$ preserving $`V_j`$ in the affine action
is transitive on $`V_j`$, since the linear action preserves this space
and any element sending zero into it preserves it. On
$`V_j/V_{j+1}`$ the action is by translations. Choose elements of
this subgroup translating by a basis, and take their ordered
product with exponents the negatives of the coordinates of the
current vector modulo $`V_{j+1}`$. This sends it into $`V_{j+1}`$.
For this step, label indicators of the chosen product have degree
at most $`n`$ by the product calculation. The updated vector has
degree at most $`n+1`$ in the current one. Indeed the block matrices

```math
\begin{pmatrix}\rho(s)&f(s)\\0&1\end{pmatrix}
```

have all products of $`n+1`$ differences from the identity zero.
Expand their ordered powers by the same binomial formula and
apply to the vector with last entry one. Composing at most $`n`$
steps gives the required bound, including for the accumulated
product. Every exponent is zero throughout when $`w=0`$.

Push $`\mu`$ forward under $`(y,z)\mapsto(g(v(y))y,z)`$. For a test
on at most $`d`$ positions, subtract the original test from its
pullback. The result on $`S`$ is a sum of products of the form
$`\ell(v(y)) F(y,z)`$ for linear forms $`\ell`$ and $`F`$ of degree
bounded in terms of $`n,b,d`$. In fact each changed label indicator
expands in the old indicator and polynomials in $`v`$ of bounded
degree. Subtracting its value at $`v=0`$ removes the constant part.
Products of $`d`$ indicators give the assertion by expansion.
Thus (3) preserves all requested moments. This proves the lemma in
the transitive case.

### Visible restrictions and the general proof

We give a finite recursion. Bound by $`m`$ the orders of the linear
action images on the presenting summands of $`V`$, and by $`l`$ their
dimensions. Both bounds are at most $`n`$. Induct lexicographically
on $`(m,l)`$, with zero space immediate.

First handle a direct sum of simple modules with these bounds.
Separate all possible pure translations as follows. In the affine
action on $`V`$, the kernel of the linear action acts by translations
forming an invariant subspace. Factor out that space whenever
nonzero and repeat on the quotient, obtaining $`\widehat V=V/T`$
where the affine action factors through the linear action.
No moments are used in these steps. The action on every fibre
of $`V\to\widehat V`$ is transitive under the stabilizer of its
image point. Indeed at each step the translations are transitive
on each fibre of that step. To carry one point to another over
the same final image, first match their images at the first step
by induction and then use a translation there.

The quotient $`\widehat V`$ is again a direct sum of simple modules
of the indicated kind. Take successively the images of the simple
summands in the quotient, retaining one when not contained in
the sum so far. It then meets that sum trivially. If $`\widehat V`$
is zero we have the transitive case. Otherwise write
$`\widehat V=\bigoplus_j W_j`$, with actions $`\rho_j`$, cocycles
$`f_j`$ and kernels $`D_j=\ker\rho_j`$.

For every $`i`$ maximizing $`|\rho_i(U)|`$, we have $`f_i(D_i)=0`$.
Indeed $`f_i`$ restricted to $`D_i`$ is an additive homomorphism,
equivariant for conjugation in $`U`$. Its image if nonzero is
$`W_i`$ by simplicity. Intersect $`D_i`$ successively with all
the $`D_j`$. The final image is zero by the construction of
$`\widehat V`$. Thus at some step a normal subgroup $`H\le D_i`$
with image $`W_i`$ has $`f_i(H\cap D_j)=0`$.
Since $`[H,D_j]\le H\cap D_j`$, equivariance implies $`D_j`$ acts
trivially on $`W_i`$. Hence $`D_j\le D_i`$, strictly as $`H`$ is not
contained in $`D_j`$, contrary to maximality.

It follows that these components of the projected $`v`$ can each
be read from a single label. Indeed both $`\rho_i`$ and $`f_i`$
factor through the action image, itself read from one coordinate
of $`u`$ in $`y=u y^0`$. Requiring this component to vanish is
therefore a unary coset constraint inside the corresponding
projection of $`S`$, as the inverse image of a point under
an affine orbit map on that projected group. Its nonemptiness
follows from (3). More precisely, the weight of any single label
with a nonzero component vanishes even against every $`A_{a-1}`$
test. Apply (3) to the label indicator times the test and use
the fixed nonzero value of the component there. Thus (1) holds
for this unary constraint at degree $`a-1`$, by summing over
the bad labels. Labels outside the projection already have zero
weight against every test.

Use the assumed moment assertion on the smaller groups, with
$`S`$ as one row and all these unary conditions. We obtain a measure
on their actual intersection realizing arbitrarily many fixed
moments if $`a`$ is taken large enough. The intersection is an
allowed coset by closure. For the remaining simple summands of
$`\widehat V`$ the linear action orders were strictly smaller than
$`m`$. Restriction to the new acting subgroup cannot increase them.
These summands need no longer be simple. The general induction
with smaller first parameter applies and realizes the required
moments on the zero set of the whole projected $`v`$ in $`\widehat V`$.
The remaining values of $`v`$ lie in $`T`$, with the stabilizer of
zero in $`\widehat V`$ acting transitively on that fibre as shown
above. Use the transitive case once to finish.

For general presenting summands, take in each nonzero one a
maximal proper submodule. Let $`V'`$ be the image of the sum of
these submodules. Then $`V/V'`$ is a direct sum of simple modules
as above, so the preceding argument applies. On the resulting
zero set of that projection, $`v`$ takes values in $`V'`$ and
satisfies (2) there for the new group. Its presenting summands
now have dimensions at most $`l-1`$ and action orders at most $`m`$.
Finish by the induction with smaller second parameter.

All these compositions use finite moment bounds. For a later
step requiring (3) through degree $`a'`$, ask earlier steps to
preserve at least $`\max(d,a'+b)`$ moments. This retains (3) by
the degree bound on $`v`$. The number of translation quotients
in constructing $`\widehat V`$ does not enter the bound. The
recursion on $`(m,l)`$, including only one simultaneous unary
restriction per simple-sum step, completes the lemma.

## Proof of the moment assertion

Induct on $`n`$. If there are no active variables or $`n=1`$, extend
the functional linearly to all functions and apply it to point
indicators. We give three simultaneous reductions at order $`n`$,
retaining the smaller groups until their use in induction. We
may always retain a passive copy of each removed label, including
in the data passed to later steps.

### Multiple minimal normals

For every variable of order $`n`$ with distinct minimal nontrivial
normal subgroups $`N,M`$, replace its group by two variables in
the two quotients. Their joint reading is injective, since
$`N\cap M=1`$. Impose the image as a binary subgroup and take images
of all rows. The closure facts apply and (1) transfers by pullback.
A solution reconstructs the original labels using two new labels
each. Thus moments through $`2d`$ in this system suffice to recover
the old ones through $`d`$.

### A unique minimal normal away from the prime

Consider all variables whose group has order $`n`$ with a unique
minimal nontrivial normal subgroup $`N_i`$ that is not a $`p`$-group.
It is either perfect or cyclic of prime order $`q\ne p`$. Indeed
its derived subgroup is characteristic, and an abelian minimal
normal is elementary abelian, hence cyclic here.

In a row $`K b`$ write down every pair projection that is the graph
of an affine isomorphism involving such a variable at a position
with full projection. Here affine means a group isomorphism
followed by translation. The other position then also has order
$`n`$, full projection, and the same kind of minimal normal.
Use the resulting graph edges to identify positions within this
row, taking one representative of each component and projecting
to those positions. Call the projected subgroup $`K'`$.
There is no remaining such graph between distinct representatives.

For each of these full representatives $`i`$, the subgroup $`K'`$
contains $`N_i`$ supported at $`i`$ alone. Indeed for every other
representative $`j`$ the kernel $`L_j`$ of projection to $`j`$ maps
onto a normal subgroup at $`i`$. It is nontrivial there, since
otherwise the $`j`$ label determines the $`i`$ label, forcing a full
isomorphism by the order bound. Thus its image contains $`N_i`$.
In the perfect case intersect the $`L_j`$ using commutators as
before. In the cyclic case take a Sylow $`q`$ of $`K'`$. Every
projection of it to $`i,j`$ contains $`N_i\times 1`$, since this is
a normal $`q`$-subgroup of the pair projection of $`K'`$.
The Sylow condition therefore gives the assertion. When there
is no other representative it follows from full projection.

Thus, with the graph equalities imposed, the row can be read
using just the quotient by $`N_i`$ at every full position of
the indicated type. The isomorphisms transport the unique
minimal normals, so the freedom on each representative suffices.
At every proper projection of such a variable use a separate
position variable in the projected coset, identifying the latter
with its subgroup of order less than $`n`$. In detail, create a
quotient variable $`h_i`$ for every variable being removed, and
a separate variable as just stated for every proper position.
Replace the rows by their images with these readings. The new
rows are allowed by closure, and satisfy (1) at the old level
by pullback.

It remains to enforce the graph equalities and agreement among
the different readings. Use the graph of all the extracted
edges across all rows, allowing isolated vertices. In each
component choose a representative $`i_0`$ and transport its label
to every $`i`$ by an affine map $`T_i`$ along a tree. Let $`C`$ be the
set of representative labels for which all graph edges hold
and all labels belong to every corresponding proper projection.
If nonempty this is a coset, by intersection and inverse images
of translated diagonals.

Every nonzero entry of the tables defined by $`m`$ on at most
$`t-1`$ labels obeys all these conditions at the displayed
positions, with consistent representative labels in $`C`$.
Indeed fix such an entry, meaning a product of point indicators
with nonzero value under $`m`$. The remaining slot at a displayed
variable has the point distribution of that weight. Along each
graph edge, its transport equals the distribution at the other
end by (1), since the difference of two corresponding unary
indicators times the fixed product belongs to $`A_t`$ and vanishes
on the relevant row. Likewise a proper projection has no weight
outside it. This proves the assertion and in particular
nonemptiness of $`C`$ by taking a nonzero unary entry.

If $`C`$ is proper, introduce a variable in $`C`$, read at the old
representative. Require every reading in the component to equal
the prescribed function of that variable by unary or binary
cosets. If $`C`$ is full there were no proper projections. Require
the quotient labels to equal the quotient transports from
$`h_{i_0}`$. All these new constraints satisfy (1) through
$`t-3`$, since each joint table through $`t-1`$ obeys them when
displayed, and they have scope at most two.

For a solution of the reduced system, lift from $`C`$ in the
proper case and transport. In the full case lift $`h_{i_0}`$
using the passive copy of the old representative if it has
that image, and otherwise an arbitrary fixed lift of the
given quotient label. Transport this lift. The row analysis
proves legality. Each reconstructed label uses at most two
new labels. To check moment recovery, evaluate the reconstruction
on the old readings. On any nonzero old entry displaying the
old label and the representative through $`t-1`$, it gives back
the old label by transport. Thus realizing the new moments
through $`2d`$ realizes the original ones through $`d`$, taking
$`t\ge 2d+3`$.

### Elementary abelian lifting

All remaining groups of order $`n`$ now have a normal elementary
abelian $`p`$-subgroup $`N_i\ne1`$. At smaller groups take $`N_i=1`$.
Write $`\pi_i:G_i\to H_i=G_i/N_i`$ and choose arbitrary sections
$`s_i`$. Express an old label as

```math
x_i=z_i s_i(y_i),\qquad y_i=\pi_i(x_i),\quad z_i\in N_i
```

using additive notation for the $`N_i`$ among themselves.
Take the projected rows and retain passive copies of all old
labels. The induced functional satisfies (1) at the same level.
By induction on $`n`$ there is a measure $`\mu`$ on actual solutions
of the projected rows with these passive labels, realizing the
induced functional through any fixed degree by taking $`t`$
sufficiently large. Write $`S=U y^0`$ for the solution coset in
the active coordinates. It is allowed by closure.

For a row $`R=K b`$ on positions $`I_R`$ put

```math
B_R=K\cap\prod_{i\in I_R}N_i,\qquad
 W_R=\left(\bigoplus_{i\in I_R} N_i\right)/B_R.
```

On its projected labels the remaining row condition is

```math
[z_{I_R}]=d_R(y_{I_R})\in W_R .
```

Indeed the lifts form one coset of $`B_R`$ in the increment
coordinates. Use the section in the row lifting fact to choose
one lift. Taking the increments and passing to $`W_R`$ gives scalar
coordinates of degree at most $`b_0=n^2+2`$, since each increment
uses the lifted label and its quotient label. Extend these
functions to all assignments with that degree.

Put $`W=\bigoplus_R W_R`$, let $`D=(d_R)_R`$, and take the linear
map

```math
\Delta:\bigoplus_i N_i\to W,\qquad
                 z\longmapsto ([z_{I_R}])_R .
```

A projected solution $`y`$ lifts exactly when

```math
v(y)=[D(y)]=0\quad\text{in }V=W/\operatorname{im}\Delta .
```


This is an affine orbit as in (2). The action of $`u\in U`$ on
$`N_i`$ is conjugation by any lift $`g_i`$ of $`u_i`$, well defined
since $`N_i`$ is abelian. For each row choose $`k_R\in K`$ over
$`u_{I_R}`$. It exists since $`U`$ preserves the projected row
at the projected solution $`y^0`$. This shows $`B_R`$ invariant
under the indicated action, and $`\Delta`$ is equivariant. More
explicitly, write

```math
k_{R,i}=a_{R,i}g_i,\qquad
  g_i s_i(y_i)=c_i(u,y)s_i(u_i y_i),\qquad a_{R,i},c_i(u,y)\in N_i .
```

Multiplying a row lift by $`k_R`$ on the left at all positions
gives

```math
D(uy)=\rho_W(u)D(y)+([a_R])_R+\Delta c(u,y) .
```

Passing to $`V`$ leaves a translation depending only on $`u`$.
Composition yields the cocycle identity. The module $`V`$ is a
quotient of a direct sum of copies of the indicated $`N_i`$, each
of dimension at most $`n`$ and acted on through one coordinate.

The measure $`\mu`$ satisfies (3) to any fixed required degree $`a`$
if the induction preserved $`a+b_0`$ moments. Indeed in the old
variables each scalar component of $`D-\Delta z`$ vanishes on its
own row, and has degree at most $`b_0`$. Its product with the
pulled back tester is killed by (1). Take linear combinations
in $`V`$ to get (3), also with the passive labels. The affine orbit
lemma therefore gives a measure supported at $`v=0`$ retaining any
fixed requested degrees.

Choose a linear map $`\tau:W\to\bigoplus_i N_i`$ such that
$`\Delta\tau`$ is the identity on $`\operatorname{im}\Delta`$.
Use the passive old labels to read their original increments $`z`$
and put

```math
z'=\tau D(y)+(1-\tau\Delta)z,\qquad
            x'_i=z'_i s_i(y_i).
```

These labels solve every row wherever $`v(y)=0`$.

Finally each lifted label indicator is a quotient label indicator
times a product over at most $`n`$ scalar increment coordinates of
indicators $`1-(z'_{ij}-a)^{p-1}`$. Hence tests through $`d`$ labels
read with these lifts have degree at most
$`d(1+n(p-1)b_0)`$. Ask the preceding steps to retain this many
moments. Pull the resulting tests back to the original readings.
Replacing $`z'`$ by $`z`$ does not change their value under $`m`$.
Indeed telescope in the scalar factors, using
$`z'-z=\tau(D-\Delta z)`$. Each difference is a sum of terms
containing a scalar row discrepancy, multiplied by tests of the
remaining factors. Each term has degree within the same bound
and vanishes on that row, so (1) applies. With $`z`$ the tests
are exactly the old ones. Pushing forward by $`x'`$ now gives
the required realization.

The three reductions act on all variables of the indicated
types at once. The last one uses the moment assertion only at
orders less than $`n`$, including its calls in the affine orbit
lemma. All requested degrees depend only on $`n,p,d`$, which
closes induction and proves the theorem.

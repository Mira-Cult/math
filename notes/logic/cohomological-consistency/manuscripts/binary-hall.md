# Binary cosets of abelian-by-nilpotent groups of coprime orders

Use all unary and binary subgroup cosets of a finite group $`G`$.
Write $`\lambda_R(G)`$ for the [least sufficient saturated affine
level](binary-levels.md) over a nonzero associative unital ring $`R`$.
In arity at least three the finite-group criterion over the integers
requires nilpotence by [Gkantzounis, Theorem 3.7](../references.md#gk).
In arity two nontrivial coprime actions may even give level one.

Let $`G=A\rtimes H`$ with $`A`$ abelian, $`H`$ nilpotent and
$`\gcd(|A|,|H|)=1`$. Write $`A_p,H_q`$ for their Sylow subgroups.
Call $`H_q`$ active if it acts nontrivially on $`A`$. Let $`q^{e_q}`$
be the exponent of its action image on $`A`$.

For $`q\mid |H|`$ define sets of primes $`p\mid |A|`$ by

```math
\begin{aligned}
 \mathcal M(q)&=\{p:H_q\text{ acts nontrivially on }A_p\},\\
 \mathcal J(q)&=\{p:\text{some }x\in H_q\text{ has a repeated
       eigenvalue other than one on }A_p[p]\}.
 \end{aligned}
```

Here $`A_p[p]`$ is the subgroup killed by $`p`$, and eigenvalues are
taken over the algebraic closure of $`\mathbb F_p`$.

**Theorem.** A finite level suffices precisely when both conditions
hold.

1. Every prime whose Sylow subgroup of $`G`$ is noncyclic is a
   nonunit in $`R`$.
2. For each $`q`$ with $`\mathcal J(q)\ne\varnothing`$, the group
   $`H_q`$ is cyclic and $`|\mathcal J(q)|=1`$.

Assume both conditions. If $`H`$ is abelian then $`\lambda_R(G)`$
is the maximum of the [two abelian levels](binary-levels.md)
$`\lambda_R(A),\lambda_R(H)`$ and the following terms, when applicable.

* Include two for any active $`H_q`$ with
  $`|H_q|>q`$ or $`|\mathcal M(q)|>1`$.
* For any active noncyclic $`H_q`$ let $`s`$ be the index of its
  second largest cyclic summand, of order $`q^s`$, and put
  $`h=\min\{a\ge0:q^aR=q^{a+1}R\}`$, allowing infinity.
  If $`e_q\ge s`$, include

```math
D+1,\qquad D=q^{s-\min(s,h)}.                \tag{1}
```


In particular, under the finiteness conditions the integer answer
for abelian $`H`$ is two if the first extra term applies, and one
otherwise. For the dihedral group $`C_m\rtimes C_2`$ with inversion
and odd $`m>1`$, the conditions always hold. Its level is one over
the integers if $`m`$ is a prime power and two otherwise. Over
general $`R`$ it is one just when $`m`$ is a prime power and all
primes dividing $`2m`$ are nonunits, and two otherwise.

For general nilpotent $`H`$ the finite-level conditions give

```math
\lambda_R(G)\le
 \max\{2,\lambda_R(A),\lambda_R(H),
          1+\max_{H_q\ {\rm active\ noncyclic}}\lambda_R(H_q)\},
                                                               \tag{2}
```

using zero for the inner maximum if empty. The noncyclic $`H_q`$
have finite levels by the [prime-field bound](nilpotent.md#sharper-prime-specific-bounds)
and the [coefficient reduction](abelian-width.md#upper-bound) to
$`\mathbb F_q`$. The cyclic levels are at most two by the abelian result.
A direct factor
of coprime order takes just the maximum of levels, since every
subgroup and hence every row splits by powering. Thus we can
remove inactive $`H_q`$ throughout the proof.

## Sections and necessary conditions

We may work with sections, meaning quotients of subgroups. In
fact each variable can use its own section. Require membership
in the specified subgroup by a unary row, and pull back every
coset along the product of the chosen quotient maps. For any
diagram tables on the sections, choose a set-theoretic lift for
each variable and use these lifts by position on its row vertices.
This preserves all saturated laws, including with repeated
variables. A solution upstairs projects to one downstairs.

Both subgroup lower bounds are immediate. When a Sylow $`q`$-subgroup
$`Q`$ is noncyclic it has a quotient $`\mathbb F_q^2`$.
Indeed every maximal proper subgroup is normal of index $`q`$.
To see normality, act by that subgroup on its left cosets.
The number of fixed cosets is positive and divisible by $`q`$,
so its normalizer is larger than itself. The quotient then has
order $`q`$ by maximality. Thus every such subgroup contains
$`[Q,Q]Q^q`$, and if the elementary abelian quotient by this last
subgroup were cyclic, a lift of a generator would lie in no
maximal proper subgroup, contradicting noncyclicity.
Consequently the [abelian result](binary-levels.md) gives infinite level if a noncyclic
Sylow subgroup has its prime invertible in $`R`$.

For $`p\in\mathcal M(q)`$ we have a section $`W\rtimes\mathbb F_q`$
on a nontrivial simple $`\mathbb F_p[\mathbb F_q]`$-module $`W`$.
Indeed the action image on $`A_p`$ acts faithfully on $`A_p[p]`$.
An element $`g`$ fixing that subgroup fixes each $`A_p[p^j]`$
by induction. For $`x`$ killed by $`p^j`$, the difference $`gx-x`$
is killed by $`p^{j-1}`$ and hence fixed by $`g`$. The order of $`g`$
is coprime to $`p`$, so iteration forces $`gx-x=0`$.

Choose an element $`x\in H_q`$ acting nontrivially there. The
operator splits by the irreducible factors of the separable
polynomial $`X^{|x|}-1`$. Pick a nontrivial constituent of effective order $`q^a`$.
Restrict to $`y=x^{q^{a-1}}`$, take a simple constituent $`W`$ of its
action of effective order $`q`$, and factor out $`\langle y^q\rangle`$
in $`W\rtimes\langle y\rangle`$. For $`p\in\mathcal J(q)`$ the same
argument gives $`(W\oplus W)\rtimes\mathbb F_q`$. Use the repeated
eigenvalue to start with two copies of the same constituent.
Write $`\alpha`$ for the action of one on $`W`$. Its nonidentity
powers have no nonzero fixed point.

The following two-graph obstruction adapts [Gkantzounis, Appendix O,
Theorem O.1](../references.md#gk) to binary rows.
For $`p\in\mathcal J(q)`$ use a complete bipartite graph,
with both sides large compared to a proposed level $`L`$. On each
incidence put a variable $`((s,x),b)`$ in this section.
All quotient values are constrained equal by binary projections.
Within any binary comparison of sums or edge labels also impose
equal quotient values as part of that very row.
At each vertex use $`s`$ to denote the partial sum in $`W`$ preceding
the next edge value $`x`$ in a fixed order. Impose zero for the first
$`s`$, equality of consecutive $`s+x`$ and $`s`$, and the prescribed
charge for the final $`s+x`$. Require the values $`x`$ at the two ends
of every edge to agree. All charges are zero except at one vertex,
where the charge is

```math
(\alpha^c-\alpha^b)v
```

for a fixed nonzero $`v\in W`$. These are cosets. Each linear map
on the displayed copies of $`W`$ used here commutes with $`\alpha`$,
and $`v-\alpha^bv`$ satisfies the cocycle identity for the action.
Adding the remaining constant is a rotation translation. A solution
forces $`b=c`$ by comparing the two charge totals.

For two distinct primes in $`\mathcal J(q)`$ use both graphs sharing
the quotient value and choose $`c=0,1`$ respectively. If $`H_q`$ is
noncyclic and $`\mathcal J(q)`$ is nonempty, couple the first graph,
with $`c=0`$, to the ordinary $`\mathbb F_q^2`$ graph
with pairs $`(s,x)`$ and no quotient variable of its own. The exceptional charge is
$`1-b`$, implemented by equality of the final sum with that expression
read at a designated first-graph variable.

At each $`b=0,1`$ only one graph has a nonzero charge, in some
characteristic $`l`$. Use zeros on the other graph and uniform
tables on legal observations of at most $`2L`$ entire stars of the
inconsistent graph, requiring agreement on shared edges. They are nonempty
affine spaces and restrict surjectively by correcting at a fresh
neighbor when adding a star. Hence their tables are compatible
over $`\mathbb Z[1/l]`$. Each variable and row reads at most two
stars and the indicated observations ensure that all joint
readings commute with the arrows. Thus we have level $`L`$ tables
at the two quotient values over localizations at distinct primes.
Clear denominators and combine by Bézout to obtain integer
mass-one tables, hence tables over every $`R`$. This proves the
necessity of the second condition.

### Failure of level one

For the first extra term, each $`p\in\mathcal M(q)`$ gives a
section $`W\rtimes\mathbb F_q`$ as above. Use the map

```math
(a,b)\mapsto(a+(\alpha^c-\alpha^b)v,b)
```

for a nonzero $`v\in W`$. Its graph is a coset since this is left
translation by $`(\alpha^c v,0)`$ followed by right translation by
$`(-v,0)`$. Couple this graph with equality using a copy.
It forces $`b=c`$, with orbits of length $`p`$ over other quotient
values. A second prime $`p'`$ in $`\mathcal M(q)`$ gives the other
such map. Alternatively $`|H_q|>q`$ with $`H_q`$ cyclic gives the
section $`\mathbb Z/q^2`$ and its affine bijection
$`x\mapsto x+q(1-x)`$ forcing $`x=1\bmod q`$, with orbits of length
$`q`$ over zero. For noncyclic $`H_q`$ use instead its section
$`\mathbb F_q^2`$ with $`(x,y)\mapsto(x,y+1-x)`$, forcing $`x=1`$ with $`q`$-orbits over
$`x=0`$. Couple the quotients by equality and force opposite
values zero and one. Choose integer masses at zero and one summing
to one with each divisible by the orbit length at the variable
where that value is forbidden, possible by coprimality. Put that
mass uniformly on an orbit there and at a point on the opposite
side. This gives the graph, equality and quotient coupling tables
at level one over the integers, hence every ring.

## Cyclic projections

Assume the two finiteness conditions. For every $`p\mid |A|`$ write
$`\pi_p:H\to P_p`$ for the action with its image. We claim $`P_p`$
is cyclic.
Suppose the image $`V`$ of some $`H_q`$ is noncyclic. Then $`H_q`$
is noncyclic. If $`V`$ is nonabelian, take a central element $`z`$
of order $`q`$ in its commutator subgroup. Such an element exists
by counting conjugacy orbits on the nontrivial commutator subgroup.
Over the algebraic closure, some eigenspace of $`z`$ on $`A_p[p]`$
has eigenvalue different from one. This eigenspace is $`V`$-invariant
and has dimension at least two, since a one-dimensional character
kills the commutator subgroup. Thus a lift of $`z`$ gives $`p\in\mathcal J(q)`$.
If $`V`$ is abelian, restrict to a subgroup $`\mathbb F_q^2`$ of $`V`$.
Simultaneously diagonalize over the algebraic closure. There must
be two independent characters among the eigencharacters, by
faithfulness. Some element takes the same nonidentity value under
both characters, again giving $`p\in\mathcal J(q)`$. Both conclusions contradict
condition 2. Every primary image is therefore cyclic, and their
product $`P_p`$ is cyclic.

For any instance it suffices to solve the projection to $`H`$ and
those to $`A_p\rtimes P_p`$, making the respective $`P_p`$ values
agree with the images of the chosen $`H`$ labels.

For a row with a fixed allowed tuple of $`H`$-values, its $`A`$-fiber is a coset of the part
of the left stabilizer with trivial $`H`$-values. This subgroup splits
by primes. The projection of this fiber to $`A_p`$ depends only on
the tuple of $`P_p`$-values. Indeed a left stabilizer element carrying
one allowed tuple of $`H`$-values to another with the same $`P_p`$
values acts on $`A_p`$ by translation. Powering by $`\exp H`$ places
the resulting element in the fiber subgroup and multiplies this
translation by a number prime to $`p`$. Thus the original translation
already belongs to the projected fiber subgroup. This proves the
claim.

## A chain lemma

Suppose each variable group $`T_i`$ is abelian with a fixed chain
of subgroups from $`T_i`$ to zero. For a binary coset row let the
projections be $`o_i+H_i,o_j+H_j`$, and let $`K_i\le H_i`$ consist
of the elements paired with zero in the subgroup part of the row,
and similarly for $`K_j`$. The row identifies the two translates of
$`H_i/K_i,H_j/K_j`$ by an affine isomorphism. Suppose the projections'
subgroups and kernels belong to the assigned chains, and the
isomorphism identifies the induced chains from those subgroups
to their kernels. Allow any unary rows. Then level two with any
common nonzero mass suffices for a solution. Moreover we can
choose labels lying in cosets of nonzero mass at every step.

For each variable $`i`$ and each subset $`S`$ of its labels form the
vector of pair weights on the events

```math
X_i\in S,\quad X_j=x ,
```

indexed by every variable $`j`$ and each of its possible labels $`x`$.
Choose once a total order on the finite collection of all these
vectors. Select a label by descending the chain of
subgroups from $`T_i`$ to zero. Within the currently selected coset
choose a coset of the next subgroup with nonzero total mass whose
vector is least. Such a child exists by marginalization. The
choice is unique by duplication at $`j=i`$, since disjoint cosets
of nonzero mass have different vectors. This selects a label of
nonzero unary weight, in particular satisfying the unary rows.

All weights at either variable outside its projection vanish,
including the pair weights against any one other observation,
by the arrows. Above the projections the choice is therefore
forced. From the projections down to the kernels the two chains
correspond by hypothesis.
Corresponding cosets have identical total masses and pair vectors,
again by the row arrows. Thus the selected values correspond at
the kernels, which suffices for membership in the row. This
also applies to repeated variables.

## Decompose the rotation coordinates twice

Fix a prime $`p\mid |A|`$. In the projection to $`A_p\rtimes P_p`$
call the $`A_p`$ entry the rotation. Use additive notation for
the cyclic quotient $`P=P_p`$.
The letter $`b`$ denotes a label in $`P`$, obtained by $`\pi_p`$ from
the $`H`$-value of a variable. We decompose $`A_p`$ and its row
subgroups into direct sums.

For an abelian group $`V`$ of order prime to $`p`$, the ring
$`\mathbb F_p[V]`$ is a product of fields by factoring
the separable cyclic polynomials one at a time. Lift the field
idempotents to $`(\mathbb Z/p^t)[V]`$, where $`p^t=\exp A_p`$, by
iterating $`x\mapsto3x^2-2x^3`$ to square the idempotence error.
Their pairwise products and the complement of their sum vanish
since idempotents in $`(p)`$ are zero. In each field factor the
image of $`V`$ is a cyclic group of units. The lifted action has
the same kernel since the units congruent to one modulo $`p`$
form a $`p`$-group.

Use first $`V=P`$. Write

```math
A_p=\bigoplus_g T_g
```

for the nonzero summands given by its lifted field idempotents.
Each has an associated cyclic quotient $`C_g`$ of $`P`$, with map
$`c_g:P\to C_g`$, by taking the action image in that field.
On $`T_g`$ every nonidentity element of $`C_g`$ acts without a
nonzero fixed point. This holds on the $`p`$-torsion by the field
description and hence on the whole summand. Call a pair $`(i,g)`$
of a variable and a summand a coordinate. Its quotient reading
is $`c_g(b_i)`$.

Next project one row $`r`$ to $`A_p\rtimes P`$. Its quotient tuples
form a coset $`b^0+V`$ in a product of copies of $`P`$. Its rotation
fibers are cosets of a common subgroup $`N`$ invariant under $`V`$,
by conjugation in the left stabilizer. Apply the field decomposition
for $`V`$ to this product of rotations and to $`N`$. Each occurrence
of a whole $`T_g`$ at a position $`j`$ belongs to just **one** factor
$`f`$ of this second decomposition. Indeed the map from
$`\mathbb F_p[V]`$ to the field for $`g`$ via position $`j`$ sends
precisely one field idempotent to one and the others to zero,
and the same is true after lifting. Thus the second decomposition
just groups the occurrences of the $`T_g`$ at the positions.
We keep each resulting nonempty group of occurrences as one row
factor. A repeated variable can have separate occurrences.

Here are the two properties of a row factor $`f`$ that we use.

* The tuple of quotient readings of its participating coordinates,
  as $`b`$ ranges over $`b^0+V`$, forms a coset $`B_f`$ projecting
  **injectively to every participating reading**. Indeed for
  each occurrence at position $`j`$ of type $`g`$ the map
  $`v\mapsto c_g(v_j)`$ on $`V`$ has kernel exactly that of $`V`$ in
  the field $`f`$, since the field $`f`$ embeds into the field for
  $`g`$ on that occurrence. Thus the quotient readings in this row
  factor determine one another by partial affine bijections.
* Its projected rotation coset, with subgroup $`N_f=e_fN`$,
  depends only on that tuple of readings. In fact a change by a
  quotient increment in the common kernel acts on this factor
  by translation, hence by a member of $`N_f`$, by taking the
  $`(\exp P)`$-th power as in the cyclic projection argument.
  More explicitly the row on the participating
  $`(T_g,C_g)`$ pairs is the image of the original coset under the
  maps to $`T_g\rtimes C_g`$. These maps are homomorphisms, and
  the preceding observation identifies its fibers.

Thus satisfying the factor conditions at a fixed allowed quotient
tuple suffices for the row, since the full fiber subgroup is the
product of its $`N_f`$ parts.

## Components of the rotation problem

Connect all coordinates appearing together in each row factor,
including ones at the same position. Consider a connected component
$`D`$ of this graph. Ignore isolated coordinates unused by any row.
A state of $`D`$ is a choice of one quotient reading per coordinate
satisfying the $`B_f`$ of all its row factors. Its set of states
$`\mathcal S_D`$ is a coset when nonempty, and each state is
determined by its value at any one coordinate, called a root.
A solution of the $`H`$ projection will always supply such states.

For each variable $`i`$, partition its coordinates in $`D`$ by the
equivalence relation generated by occurrence together **at the
same argument position** of a row factor. For each class $`U`$
create an abelian variable in

```math
T_U=\bigoplus_{(i,g)\in U}T_g .
```

All these groups embed in $`A_p`$. For a chosen state $`s`$ of $`D`$
use one row per factor $`f`$, at its indicated quotient readings.
At each participating position this row uses only one class $`U`$
and is imposed by projecting $`T_U`$ onto the indicated summands.
Thus the resulting system $`\mathcal I_D(s)`$ is a unary and binary
abelian coset instance, with repeated positions allowed.

The states $`s`$ for which $`\mathcal I_D(s)`$ is solvable form a
coset $`\mathcal F_D`$ if nonempty. Indeed before fixing the state
use one label in $`T_g\rtimes C_g`$ per coordinate $`(i,g)`$ and
the factor cosets described above. The solution set is a coset
if nonempty, being the intersection of inverse images under group
homomorphisms to products of positions. Projecting to the quotient
coordinates gives exactly $`\mathcal F_D`$. In particular at a root
the feasible readings form a coset in a cyclic group and split
as a product over the primes.

## Transport of signed tables

At each coordinate take the distribution of its quotient reading
from the original variable table. These distributions transport
along every row factor by its partial bijections, by projecting
through the row arrows. The same holds with labels in any other
at most $`L-1`$ slots fixed, for a given saturated level $`L`$.
Within a single equivalence class $`U`$ as above there is also a
pointwise property. At every nonzero entry of any table containing
the variable $`i`$, its label has all the quotient readings related
by their prescribed same-position maps. Indeed for each such map
the label lies in the projection of the corresponding original
row by its arrow. This property for entries is stronger than the
transport of the reading distributions.

For a state $`s`$ let $`m_s`$ be the mass of its reading at a root.
The same mass holds at every corresponding reading in the component.
The system $`\mathcal I_D(s)`$ has saturated tables of mass $`m_s`$
at the **same** level $`L`$. To construct them use one original
slot per new slot, with these rules.

* Read a variable of class $`U`$ at its original variable, restricting
  to its state reading at one representative of $`U`$ and projecting
  the rotations to $`T_U`$. Any representative gives the same tables
  by the pointwise property.
* Read a row factor at its original row, restricting to the indicated
  reading at any participating occurrence. This selects precisely
  its tuple in $`B_f`$. At each participating position read the
  rotation coordinates of the whole corresponding $`T_U`$.

Duplication and permutation hold by construction. An arrow out
of a restricted row can use the reading at its own argument position
for the restriction. Thus its projection is the variable table
using that representative, which is the required one. This makes
no assertion that the original row labels outside another incident
row's projection themselves have zero weight. For deletion of a
slot with at least one other fixed, start at a duplicate of a
fixed slot. Its reading distribution is concentrated at the
selected value with coefficient the entry on the fixed slots.
Transport this distribution to the slot being deleted, holding
all other labels fixed. The transported total at the selected
value is the required marginal, including when that entry was
zero. Deletion to the empty list uses the common mass $`m_s`$.

For $`L\ge2`$ every nonzero root reading mass determines a state.
Indeed fix a label of nonzero weight there and use the other slot
of the pair tables. Its one-slot tables have that nonzero mass
and the root reading is a point mass. Transport along the partial
bijections therefore gives defined consistent readings on the
whole component. This also works when first fixing a nonzero
entry of a list of length at most $`L-1`$ displaying that coordinate.
In this case the remaining slots give saturated tables at the
corresponding state with that entry as mass, by the same
restriction proof. In particular the state set is nonempty and
$`\sum_{s\in\mathcal S_D}m_s=1`$
at levels at least two.

## Solving the rotation systems at level at least two

Take $`L\ge2`$ equal to the proposed upper bound, using (2) in
the general nilpotent case. Thus $`L\ge\lambda_R(A)`$. For each
nonunit $`p`$ dividing $`|A|`$ choose a single additive map on the
group generated by all entries and one, carrying one to one in

```math
R_p=\mathbb Z/p^{\min(t,h)},\qquad
             h=\min\{a:p^aR=p^{a+1}R\},\qquad p^t=\exp A_p ,
```

as in the [abelian proof](binary-levels.md#reductions).
Allow $`h=\infty`$.
The binary abelian theorem gives the same sufficient level for
$`A_p`$ with this target coefficient ring as with $`R`$.

If $`\mathcal S_D`$ is a singleton, its state has mass one and
the binary abelian theorem on $`A_p`$ solves $`\mathcal I_D(s)`$.
All the groups $`T_U`$ in that instance are subgroups of $`A_p`$,
and unary membership can use the variable reading itself.
For the other components distinguish two cases.

* Suppose $`p\in\mathcal J(q)`$ for every prime $`q`$ dividing
  $`|\mathcal S_D|`$. Then $`A_p`$ is noncyclic, so $`p`$ is a nonunit.
  Every state with $`m_s`$ mapping to a unit in $`R_p`$ belongs to
  $`\mathcal F_D`$. Indeed use the restriction proof, send the
  weights to $`R_p`$, normalize by that unit, and apply the
  binary abelian theorem at $`L`$.

* Otherwise choose $`q\mid|\mathcal S_D|`$ with $`p\notin\mathcal J(q)`$.
  We claim that at each row factor $`f`$ of $`D`$ there is at most
  one participating summand at each argument position. Moreover
  in each such summand the $`p`$-torsion is simple for the action
  of $`V`$ there.

  Indeed $`q`$ divides $`|B_f|`$, since restriction to a tuple in
  $`B_f`$ is injective on $`\mathcal S_D`$. Some $`q`$-element of $`V`$
  has nonidentity image in the field $`f`$. On the $`p`$-torsion
  at a participating position it acts by this nonidentity scalar
  over $`f`$. If there were two summands at one position or the
  combined dimension there over $`f`$ were at least two, this
  would give a repeated nonidentity eigenvalue of a $`q`$-element
  of $`P`$, which lifts to $`H_q`$. This is impossible.

  Thus each class $`U`$ is just one coordinate. At each of its
  occurrences the invariant subgroups of $`T_g`$ are exactly
  $`T_g[p^j]`$ for the successive $`j`$. To see this, an invariant
  subgroup of exponent $`p^a>1`$ has image the entire $`p`$-torsion
  under multiplication by $`p^{a-1}`$ by simplicity. Subtract
  elements of that subgroup from any element killed by $`p^a`$
  to reduce to exponent $`p^{a-1}`$, then induct on the intersection
  of the subgroup with $`T_g[p^{a-1}]`$, of exponent $`p^{a-1}`$. This describes the same chain at all occurrences.
  The subgroup of a binary factor is invariant under the tuple
  action of $`V`$, so its subquotient isomorphism at the two ends
  identifies the chains between the projections and kernels.
  Indeed the linear part intertwines the two $`V`$ actions, and the
  intermediate invariant subgroups correspond to the invariant
  subgroups of the quotients. This is the chain lemma hypothesis.

  Consequently every state with $`m_s\ne0`$ belongs to $`\mathcal F_D`$.

In all cases $`\mathcal F_D`$ is nonempty, by total mass one.
The second case also gives a conditional assertion. Fix any list
of $`L-2`$ or fewer slots and specified labels there. Then the
distribution of the whole root reading at one more slot is
supported on readings from feasible states. Indeed we have two
slots left, possibly with total mass zero. Any root reading of
nonzero mass still determines a state by the same transport
argument. Restriction to the state preserves those two slots,
now with this nonzero mass, enough for the chain lemma.

## Choosing the solution on H

The rows on $`H`$ split by primes. We choose the solution in each
$`H_q`$ so that for every component $`D`$ with $`q\mid|\mathcal S_D|`$,
the $`q`$-part of a chosen root reading belongs to the corresponding
projection of $`\mathcal F_D`$. This suffices. Indeed a solution
on $`H`$ gives a state on each component. The other primary parts
are constant on all states, and the feasible root readings form
a nonempty coset, hence split over the primes. Thus the resulting
states are feasible, since the root reading determines the state.
Take their rotation solutions, recombine at each variable, and
apply the row splittings.

### Cyclic Sylow subgroups

For every cyclic $`H_q`$ apply the chain lemma to its projected
rows, using the chain of all subgroups. If
$`\mathcal J(q)=\{p\}`$ use the entries sent to $`R_p`$ and then
reduced modulo $`p`$. If $`\mathcal J(q)`$ is empty use the original
coefficients. In either case this selects a solution in which
the coset containing a selected label at **every subgroup** of
$`H_q`$ has nonzero mass for these coefficients, hence also over
$`R`$.

Fix a component $`D`$ and root $`(i,g)`$ as above. The fiber over
the selected $`q`$-part of the reading is a coset in $`H_q`$, by the homomorphism
$`c_g\pi_p`$ restricted to $`H_q`$. Its mass for the coefficients
of the chain lemma is nonzero. This mass is the sum of $`m_s`$
in those coefficients over the states with that $`q`$-part.
Thus some such state has nonzero mass over $`R`$. In the first
case of the rotation argument we necessarily used reduction
to $`\mathbb F_p`$ at this $`q`$, so some such $`m_s`$ maps to a unit
in $`R_p`$. Both cases therefore give feasibility on the $`q`$-part.

### Noncyclic Sylow subgroups

Now $`\mathcal J(q)=\varnothing`$, so for each such component $`D`$
only the second case of the rotation proof applies. At its chosen
root $`(i,g)`$ let $`z:H_q\to C`$ be the $`q`$-part of the map $`c_g\pi_p`$
with its cyclic image $`C`$, and let $`E\subseteq C`$ be the coset
of feasible $`q`$-parts. We wish to impose $`z(y_i)\in E`$ on the
$`H_q`$ label $`y_i`$. In the presence of up to $`L-2`$ other fixed
slots the distribution of $`z(y_i)`$ is supported on $`E`$, by the
conditional assertion. This persists after projecting the other
slots to $`H_q`$.

For general nilpotent $`H`$, put $`K=\lambda_R(H_q)`$. Since $`L\ge K+1`$,
we have the support assertion against $`K-1`$ other slots.
To impose each prescription add an auxiliary variable in a cyclic
subgroup of $`H_q`$ identified with $`C`$. Such a subgroup exists by
taking a subgroup in the cyclic group generated by any lift of a
generator of $`C`$. Add the graph of $`z`$ and a unary
constraint on this auxiliary variable with coset $`E`$. To obtain
tables through $`K`$, read the auxiliary variable and the graph
deterministically from $`y_i`$. Read the unary constraint just by
the scalar $`z(y_i)`$, discarding the forbidden labels, which already
have zero weight by the preceding property against $`K-1`$ fixed
slots. This holds also if other slots read the same variable,
as follows before projecting any of the other slots. Thus these
are the pushforward tables on the enlarged diagram with all arrow
and coordinate laws intact. The definition of $`K`$ now gives the
required solution at $`H_q`$.

For the sharper abelian bound, write $`D_q=q^{s-\min(s,h)}`$ as
in (1) and $`q^t=\exp H_q`$. Each prescription is a [weak
equation](binary-levels.md#additional-unary-equations) to a cyclic
group of order at most $`q^{e_q}`$, by taking the quotient of $`C`$
by the subgroup underlying $`E`$. At $`L\ge D_q+1`$ we can impose them
simultaneously by the first case there. Otherwise $`L=D_q\ge2`$
because $`L\ge\lambda_R(H_q)\ge D_q`$. Now $`t\le s+1`$ by the
abelian level formula, and $`e_q<s`$ since (1) is inapplicable.
The second case for weak equations therefore suffices. This
finishes the upper bounds at levels at least two.

## The remaining level-one case for cyclic H

Suppose $`H`$ is abelian and the claimed answer is one.
After removal of inactive Sylow subgroups, $`H`$ is cyclic since
every active Sylow subgroup has prime order. Thus all
the abelian levels are one. Each active $`H_q`$ acts on just one $`A_p`$. In particular
$`P_p`$ is squarefree at every $`p`$, and all primes dividing $`|A|`$
or $`|H|`$ are nonunits. Use the coefficient maps to $`R_p`$ as above.

### Selecting quotient labels

Choose a solution in $`H`$ prime by prime. At a prime with trivial
action just use the abelian theorem. At an acting $`q`$, let $`p`$
be the unique prime it acts on. The $`H_q=\mathbb F_q`$ rows
are unary pins, binary partial pins, full relations or graphs
of affine bijections. A solution exists by the abelian theorem.
We can choose one using the following additional rule.

* If the distribution of a variable in $`H_q`$, after sending
  coefficients to $`R_p`$ and reducing modulo $`p`$, is concentrated
  at one value, then the solution must use that value there.

Indeed such point distributions propagate along every graph of
a bijection and satisfy all pins by the row laws. Set the values
throughout each such connected component accordingly and keep
a solution elsewhere.

We prove feasibility of the states induced by this chosen solution.
Fix $`p`$ and a component $`D`$. The root readings are in a
squarefree cyclic group. Identify each primary part of every
$`C_g`$ with its corresponding $`H_q`$ by the common quotient map.
Denote the state induced by the chosen solution by $`c`$.

### Transport on the primes common to all row factors

Let $`T`$ consist of the primes dividing $`|B_f|`$ for **every**
row factor of $`D`$. For every $`q\in T`$ each coordinate in $`D`$
reads the $`H_q`$ value of its variable. Across each row factor
these values transport by affine bijections of the whole
$`\mathbb F_q`$. This follows by the primary splitting of $`B_f`$
and its injectivity at every participating reading. For a prime
$`q\notin T`$ all $`q`$-parts of readings, wherever present, are
forced to the values of $`c`$ in every state and at every nonzero
mass of a quotient reading. To see this, a row factor with
$`q\nmid |B_f|`$ prescribes the $`q`$-part at every participating
coordinate that has one. From there go along a path. A factor
in which $`q`$ varies transports the forced value by a bijection,
and one in which it does not vary again prescribes its own
value. This also proves the assertion for reading distributions
by the one-slot arrow laws.

Consequently at each coordinate we can index all readings of
nonzero mass by tuples $`b\in\prod_{q\in T}\mathbb F_q`$, filling
the other parts as in $`c`$. We consider only masses mapping to
units in $`R_p`$. There is at least one such tuple at every
coordinate. On a class $`U`$ all its coordinates have the same
tuple of active readings $`b`$, since these are precisely the
quotient values of the same variable at the primes in $`T`$.
Their indexed distributions therefore agree. Across a row
factor the unit-mass tuples transport bijectively, preserving
their masses. The state $`c`$ gives one compatible tuple $`c_U`$
at each class, whose mass need not be a unit.

Start with a unit-mass tuple at a root. Transport around closed
walks gives a finite orbit. Its transports to any class $`U`$ give
a set $`O_U`$ of the same size, independent of path, and every row
factor gives bijections between the corresponding sets. Within
a class the maps on the active tuples are identity. All the
masses on this orbit are equal.

If all these orbits at the root are singletons, every unit-mass
root tuple gives a state. The restriction proof works at level
one for a given state. Normalize the corresponding weights in
$`R_p`$ and apply $`\lambda_{R_p}(A_p)=1`$. Thus the feasible root
readings form a nonempty coset containing all unit-mass tuples.
For a prime $`q\in T`$, if at least two $`q`$-values occur among
those tuples, every $`q`$-value is feasible by projection of
the coset. If only one occurs, the root variable's distribution
on $`H_q`$ modulo $`p`$ is concentrated there, so that value was
chosen by the additional rule. The other prime components are
forced as above. Therefore $`c`$ is feasible.

### Interpolation on a nontrivial orbit

Suppose instead that some orbit has size at least two. Use it
to give variables $`x_{U,b}\in T_U`$ for $`b\in O_U`$. For each
row factor impose its abelian rotation row at every corresponding
tuple of orbit readings, using the variables indexed by those
tuples. These readings include the prescribed parts outside $`T`$.
An occurrence of one class at two positions may use different
indices. This is a binary abelian instance with level-one tables
over $`R_p`$. Indeed restrict at one representative of each class
for a variable and at one participating occurrence for a row,
exactly as in the transport proof. At one slot there is no need
for the transported tuple to be path independent, only that
the chosen indices agree along that row. The pointwise property
within a class ensures the correct variable marginal. Normalize
by the common unit. By the binary abelian theorem we have a
solution $`x_{U,b}`$ of this lifted instance.

For $`b\in O_U`$ let $`D_U(b)`$ be the automorphism of $`T_U`$ given
by the action of the increment $`b-c_U`$ in the factors in $`T`$,
with all other increments zero. These automorphisms commute
and their pairwise differences are invertible. In fact on each
summand of $`T_U`$ a difference of indices has nonzero value in
at least one of the active prime factors of its quotient $`C_g`$.
Its action therefore has no nonzero fixed point.

Define

```math
x_U=\sum_{b\in O_U}
       \left(\prod_{\substack{b'\in O_U\\b'\ne b}}
         (1-D_U(b'))(D_U(b)-D_U(b'))^{-1}\right)x_{U,b}.        \tag{3}
```

We claim that these values solve the original rotation problem
at the state $`c`$.

Fix a row factor $`f`$, and work on its participating summands,
projecting each $`T_U`$ to just the summands used at that position.
For each transported orbit tuple on the row the corresponding
$`D_U(b)`$ restrict to a block diagonal automorphism $`D_b`$ there,
where $`b`$ now indexes the orbit by any participating position.
These are exactly the actions of the increments from $`c`$ in
$`B_f`$. Indeed the nonactive parts of the orbit readings equal
those of $`c`$, and on every participating summand only its
quotient reading matters. The $`D_b`$ preserve $`N_f`$ by invariance.
Their pairwise differences restrict to automorphisms of $`N_f`$,
since they send it into itself and are injective on the ambient
finite group. Consequently (3) restricted to these positions
uses the Lagrange coefficient operators at the identity for
the nodes $`D_b`$, and these operators preserve $`N_f`$.

Modulo $`N_f`$ the rotation fibers of this row have the form

```math
U_0+D_b V_0
```

on the orbit, with $`U_0+V_0`$ at the state $`c`$. To see this,
the left stabilizer of the factor coset acts on rotations
modulo $`N_f`$ by affine maps. This action factors through
$`B_f-B_f`$, since zero increments act by translations from $`N_f`$.
The resulting affine action has a fixed point $`U_0`$. Average
the translates of zero over the group, whose order is prime
to $`p`$. Take $`V_0`$ to be the rotation value at $`c`$ modulo $`N_f`$
minus this fixed point. Applying the increments gives the
asserted formula.

Ordinary interpolation for a constant and a linear polynomial
over the commutative ring of the operators and their inverse
differences gives that the Lagrange coefficients sum to one
and their sum weighted by the respective $`D_b`$ is one. This
uses at least two nodes, all with pairwise differences units.
Thus (3) gives exactly $`U_0+V_0`$ modulo $`N_f`$. It solves the
row at $`c`$. Applying this to every row proves feasibility on
the component. Combining all components at the chosen solution
in $`H`$ proves the remaining upper bound.

## A sharp increase

We prove necessity of (1) with $`H`$ abelian. Its $`D=1`$ case follows
from failure of level one above. Assume $`D\ge2`$ and $`e_q\ge s`$, so
$`h<s`$. Write $`C_j=\mathbb Z/q^j\mathbb Z`$. Choose a summand $`T_g`$
where $`H_q`$ acts through a quotient $`C_{e_q}`$ of this order, with
quotient map $`\pi`$. Such a summand exists since the exponent of
the action image is the maximum of these prime power orders.
The image acts freely on the nonzero vectors of $`T_g[p]`$.
Use the graph of conjugation by a fixed
nonzero $`v_0\in T_g[p]`$ on $`T_g\rtimes H_q`$, together with equality
to force a fixed point. In coordinates the conjugation sends

```math
(v,y)\mapsto (v+(1-\alpha^{\pi(y)})v_0,y),
```

where $`\alpha`$ is the action of one. Thus $`\pi(y)=0`$ in every
solution. Over $`C_h`$ at level one any $`y`$ can be prescribed instead,
by using the uniform measure on an orbit of translations in the
first coordinate, of size one or $`p`$, a unit modulo $`q^h`$.
At $`y=0`$ choose the point with $`v=0`$.

Use endpoints $`x,x'\in C_s`$ and enforce

```math
x'-x=\pi(y)\pmod {q^s}.
```

A variable in $`C_s^2\le H_q`$ reads $`(x,x')`$, coupled to each
endpoint by a projection and to $`(v,y)`$ by this homomorphism
equality. Use separate copies joined by equality where desired.
All are binary coset rows of subgroups of $`G`$. In genuine solutions
$`x=x'`$, with canonical point systems $`P(x)`$ at equal endpoints
using $`y=0`$. For arbitrary endpoints, lift $`x'-x`$ to an appropriate
$`y`$ and use the preceding orbit measure and the deterministic
endpoint and pair values. This gives level-one tables over $`C_h`$
at those endpoint point masses. Write $`U(z)`$ for the tables so
obtained at $`(0,z)`$ minus $`P(0)`$, and put

```math
Q(x,x')=P(x)+U(x')-U(x).
```

They have mass one, endpoint point weights at $`x,x'`$, and exact
arrow laws. Each entry is a sum of functions of the two endpoints
separately, and $`Q(x,x)=P(x)`$.

Use this in the [star construction](binary-levels.md#lower-data-on-stars)
with prime $`q`$. The ordinary $`C_h`$-tables
through $`D`$ stars suffice. Pair the products of the slot entries
with those tables, expanding each slot as a sum of one-star
functions. This yields the arrow laws pointwise before pairing,
and duplication uses that an observed vertex repeated twice leaves
room to observe both endpoint stars, where literal agreement holds
and the gadget has point tables. Over $`\mathbb Z[1/q]`$ take the
uniform star construction with canonical points, then use the
[coefficient combination](abelian-width.md#transfer-to-the-given-template).
A genuine solution would have all the
inconsistent edge equalities. Thus $`\lambda_R(G)\ge D+1`$.

For instance take $`H=C_s^2`$ at $`q`$, $`A=\mathbb F_p`$ at any prime
$`p\equiv1\bmod q^s`$, with the first $`H`$ coordinate acting faithfully
and the second trivially. Such a prime is obtained from any prime
divisor of

```math
(q^{q^s}-1)/(q^{q^{s-1}}-1),
```

since it is different from $`q`$ and $`q`$ then has multiplicative
order exactly $`q^s`$ modulo that prime. Over $`\mathbb F_q`$ with $`s\ge2`$
this gives $`\lambda_R(G)=q^{s-1}+1`$ and $`\lambda_R(H)=q^{s-1}`$,
so the additional level in (2) is attained. For $`q=2,s=2,p=5`$
this gives a group of order 80 at level three over $`\mathbb F_2`$
and level two over the integers.

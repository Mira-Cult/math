# The converse for signed moments

Together with the [upper bound](moments.md#statement), the following
gives a characterization for finite singleton-expanded templates. For
each field, or each fixed modulus greater than one, bounded moment width
on true projections is equivalent to having a Taylor polymorphism. It
already suffices to ask for the property through unary marginals.

**Proposition.** Let $`T`$ be a finite relational template of finite
signature containing all singleton relations, with no Taylor
polymorphism. For each $`k\ge1`$ there is a satisfiable $`T`$-instance
with $`O_T(k^2)`$ variables and constraints and compatible **integer**
tables of mass one through width $`k`$ on projections of the solution
set. In every nonzero unital coefficient ring, after applying the
canonical map from the integers, no table on solutions realizes even
the given unary marginals.

## A ternary language

First use a fixed auxiliary language. Its domain consists of two Boolean
values and, disjointly, the tagged field elements $`(q,a)`$ with
$`q\in\{2,3\}`$ and $`a\in\mathbb F_q`$. For a width $`w\ge1`$ take a complete
graph with $`2w+1`$ source vertices and one sink. Orient each edge once.
Introduce a Boolean variable $`x_i`$ for each source $`i`$ and forbid two
ones by a binary relation on every pair.

Use one tagged field variable per edge. Require that incident edges
have the same tag and that the divergence at each vertex, outgoing
minus incoming, equal

```math
x_i\text{ at a source }i,\qquad -1\text{ at the sink}.
```

Use private running sums at each vertex. The initial tagged value has
field entry $`0`$. Each transition is a ternary relation requiring a
common tag and adding or subtracting the edge value with the indicated
sign. The last sum has field entry $`-1`$ at the sink. At a source its
entry must be the image of $`x_i`$ in the tagged field, a binary relation.
Include the unary type restrictions. This uses only a fixed finite
list of relations. The number of variables and constraints is $`O(w^2)`$.

Connectivity forces one tag $`q`$ throughout a solution. Summing
divergences gives $`\sum_i x_i=1`$ in the field, and at most one source
is marked. Thus exactly one is marked, in either characteristic.
Conversely, for each marked source and tag there is a solution sending
a unit to the sink. With the source and tag fixed the edge assignments
form a nonempty affine space over $`\mathbb F_q`$. The running sums are
determined. The number of solutions $`M_q`$ is a power of $`q`$, independent
of the marked source.

For a context $`U`$ of at most $`w`$ variables call a source touched if
$`U`$ includes its bit, a running sum there, or an incident edge variable.
At most $`2w`$ sources are touched. Choose an untouched source $`s`$ and
project the counting measure on all solutions with tag $`q`$ and marked
source $`s`$ onto $`U`$, obtaining $`\mu_{q,U}`$. It is independent of the
choice. To change to another untouched source $`t`$, add a unit flow
from $`t`$ to $`s`$ on their common edge, with the appropriate sign, change
the two bits and recompute the two private lists of sums. This bijection
preserves all observations.

For a smaller context the same untouched source can be used, proving
compatibility. Take integers $`c_2,c_3`$ with $`c_2M_2+c_3M_3=1`$, possible
by coprimality. The tables

```math
\lambda_U=c_2\mu_{2,U}+c_3\mu_{3,U}
```

have mass one and are supported on true projections. Every $`x_i`$ has
unary table $`\delta_0`$. A global realizing measure must have mass one
by any such marginal, but the events $`x_i=1`$ partition the solutions
and each would have mass zero. This contradiction holds in every
nonzero unital ring.

## Preserving a unary observation

Let $`A`$ be the algebra of all positive-arity polymorphisms of $`T`$.
They are idempotent by the singleton relations. The variety determined
by the identities of $`A`$ has no Taylor term. Such a term would be a
Taylor polymorphism of $`T`$. By [Taylor, Corollaries 5.2 and 5.3](../references.md#taylor77)
the variety contains a nontrivial algebra whose operations are projections.
Restrict to two elements, giving such an algebra $`P`$ on $`\{0,1\}`$.

There is a subalgebra of $`A`$ itself admitting a surjective homomorphism
onto $`P`$. First take the binary term operations as elements of $`A^{A^2}`$.
They form a subalgebra and map onto $`P`$ by evaluating their terms at
$`(0,1)`$ in $`P`$. This is well defined since equality of term operations
is an identity of $`A`$. Both projections occur. Now given a surjection
$`g:C\to P`$ with $`C\le A\times A^\ell`$, if $`g`$ is constant on each
fiber of the first coordinate it factors through that projection.
Otherwise a fiber maps onto both values. Dropping its first coordinate
gives a subalgebra of $`A^\ell`$ by idempotence, still mapping onto $`P`$.
Induction gives $`\pi:B\to P`$ with $`B\le A`$.

For each nonempty Boolean relation, its inverse image $`L`$ under $`\pi`$
in a power of $`B`$ is preserved by all polymorphisms of $`T`$, since each
induces a projection on $`P`$. Such an $`L`$ has a primitive-positive
definition over $`T`$ with equality. Indeed list its $`b`$ tuples as rows,
introduce a variable for each vector in $`A^b`$, and impose all basic
facts of the direct power $`T^b`$. Solutions are precisely the $`b`$-ary
polymorphisms. Read out the variables indexed by the columns of the
list, allowing identifications. Their possible outputs are in $`L`$ by
preservation and every row is obtained by a projection.

Encode each Boolean variable by one variable in $`B`$ and each tagged
field variable by a fixed binary code with one $`B`$-variable per bit.
Use the definitions above for the legal codes, membership in $`B`$ and
each relation on encoded variables. Use fresh internal variables at
each occurrence and identify variables joined by equality. Each new
solution decodes to an old one. For the reverse direction choose one
representative per bit under $`\pi`$ and fixed witnesses to each definition
for each legal tuple of these representatives. This lifts every old
solution to a new solution. All equality identifications are respected.

Each new variable in this lift is a function of at most three old
variables on old solutions. Use its own old variable for a code bit
and the old scope of its defining occurrence for an internal variable.
In case of identifications choose one description per new variable.
All descriptions agree on old solutions.

Take $`w=3k`$. For a new context $`W`$ of at most $`k`$ variables push forward
the old table on the union of their chosen scopes. That union has size
at most $`w`$. The images lie on true projections since each old tuple
extends to a solution and hence lifts. Compatibility follows from the
inclusion of scope unions on restrictions. The unary tables for the
variables representing $`x_i`$ still decode to $`\delta_0`$, so a realizing
global measure would give the same contradiction by decoding. All
definitions have fixed size depending only on $`T`$. $`\square`$

## Omitting singleton symbols

If the property is required for every target arity $`d`$, the same
characterization holds for arbitrary finite signatures, with Taylor
still meaning an idempotent Taylor polymorphism. Indeed when none exists
the singleton expansion also lacks one. Use the construction there at
width at least $`|T|+1`$, then replace singleton constraints by identifying
their arguments with shared anchor variables $`c_a`$, one per named value
$`a`$. There are no conflicting identifications since the instance is
satisfiable. Lift every old solution by assigning $`c_a=a`$ and push the
tables along this lift. The new variables read at most one old variable
each and the anchors are constant, so compatibility and true support
persist. From a realizing measure through $`d=|T|+1`$, keep only solutions
with all anchors fixed correctly. Reading any one original variable along
with the anchors recovers the forbidden unary realization. The positive
direction follows directly from the [moment theorem](moments.md#statement),
which needs no singleton symbols.
